"""Symbolic-N actor-labelled forward simulation, version-token line to rank model."""
import argparse,json
from pathlib import Path
import parameterized_progress as P
import parameterized_line as L
from parameterized_progress import A,O,neg,eq,imp,ite,sel,valid,all_i,any_on,NONE,ZERO,z3_eval


def project(nxt=False):
    s='_n' if nxt else ''
    def f(k): return k+s
    def mask(body): return f'(lambda ((z Int)) {A(valid("z"),body)})'
    q=mask(O(sel(f('rqR'),'z'),sel(f('rqW'),'z')))
    g=O(any_on(f('grS')),any_on(f('grM')))
    ph=ite(eq(f('tx'),NONE),'0',ite(eq(f('phase'),'0'),'1',ite(g,'2',ite(neg(eq(f('hold'),NONE)),'3','4'))))
    return {'q':q,'iv':mask(sel(f('inv'),'z')),'ak':mask(sel(f('ack'),'z')),'rec':ite(any_on(f('recall')),f('owner'),NONE),'wb':ite(any_on(f('wb')),f('owner'),NONE),'tx':f('tx'),'rr':f('rr'),'ph':ph,'busy':mask(sel(f('busy'),'z'))}


def run(out,timeout):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    I=L.invariant(); pre=project(); post=project(True)
    mapping=dict(pre);mapping.update({k+'_n':v for k,v in post.items()});mapping.update(victims=post['iv'],victim_owner=post['rec'])
    absrules={n:(g,p) for n,_,g,p in P.rules(P.S)}
    def absrel(name):
        g,p=absrules[name]
        rel=A(g,*(eq(k+'_n',p.get(k,k)) for k in P.FIELDS))
        return L.repl(rel,mapping)
    def project_guard(name): return L.repl(absrules[name][0],mapping)
    rules={n:(g,p) for n,g,p in L.rules()}
    directory=[n for n in rules if n.startswith(('start_','grant_','accept_wb_')) or n in ('bulk_ack','accept_gack')]
    network=[n for n in rules if n.startswith(('recall_','deliver_')) or n=='invalidate']
    cpu=[n for n in rules if n.startswith(('ask_','complete_')) or n=='issue']
    bulk_guard=rules['bulk_ack'][0]
    def dir_guard(n): return rules[n][0] if n=='bulk_ack' else A(neg(bulk_guard),rules[n][0])
    def union(names): return O(*(rules[n][0] for n in names))
    def any_core(guard): return f'(exists ((x Int)) {A(valid("x"),L.repl(guard,{"u":"x"}))})'
    def trans(p): return A(*(eq(k+'_n',p.get(k,k)) for k in L.F))
    ctx=A(I,valid('u'))
    line_init=A('(> N 0)',*(eq(k,ZERO) for k in L.BOOL),*(eq(k,'((as const (Array Int Int)) 0)') for k in L.INT),*(eq(k,NONE) for k in ('owner','tx','hold')),*(eq(k,'0') for k in ('phase','kind','mem','latest','rr')))
    abstract_init=A(*(eq(k,ZERO) for k in ('q','iv','ak','busy')),*(eq(k,NONE) for k in ('rec','wb','tx')),eq('ph','0'),eq('rr','0'))
    in_flight=O(any_on('inv'),any_on('recall')); ack=any_on('ack'); wb=any_on('wb'); grant=O(any_on('grS'),any_on('grM'))
    concrete_stage=ite(eq('tx',NONE),'0',ite(eq('phase','0'),ite(in_flight,'7',ite(A(ack,wb),'6',ite(O(ack,wb),'5','4'))),ite(grant,'3',ite(neg(eq('hold',NONE)),'2','1'))))
    queued=O(sel('rqR','u'),sel('rqW','u')); credit=f'(* 8 (+ {P.dist("rr","u")} 1))'
    concrete_rank=f'(+ {ite(queued,credit,"0")} {concrete_stage})'
    dir_need=O(*(eq(concrete_stage,str(v)) for v in (0,1,4,5,6)))
    net_need=O(A(eq(concrete_stage,'7'),O(sel('inv','u'),sel('recall','u'))),A(eq(concrete_stage,'3'),O(sel('grS','u'),sel('grM','u'))))
    cpu_need=A(eq(concrete_stage,'2'),eq('hold','u'))
    queries=[('projection_initial',A(line_init,neg(L.repl(abstract_init,mapping)))),
             ('projection_invariant',A(ctx,neg(L.repl(P.inv(P.S),mapping)))),
             ('projection_pending',A(ctx,neg(eq(sel('pending','u'),L.repl(P.pending(P.S,'u'),mapping))))),
             ('projection_stage',A(ctx,neg(eq(concrete_stage,L.repl(P.stage(P.S),mapping))))),
             ('projection_rank',A(ctx,neg(eq(concrete_rank,L.repl(P.rank(P.S,'u'),mapping)))))]
    for kind,need in (('0',dir_need),('1',net_need),('2',cpu_need)):
        queries.append(('projection_need_'+kind,A(ctx,neg(eq(need,L.repl(P.need(P.S,kind,'u'),mapping))))))
    for name in directory+network+cpu:
        guard,p=rules[name]
        if name in directory: guard=dir_guard(name)
        if name.startswith('start_'): target='start'
        elif name.startswith('grant_'): target='grant'
        elif name.startswith('accept_wb_'): target='response'
        elif name=='accept_gack': target='release'
        elif name=='bulk_ack': target='bulk_ack'
        elif name=='invalidate': target='deliver_inv'
        elif name.startswith('recall_'): target='deliver_recall'
        elif name.startswith('deliver_'): target='deliver_grant'
        elif name.startswith('ask_'): target='ask'
        elif name=='issue': target='issue'
        else: target=None
        expected=absrel(target) if target else ite(eq('hold','u'),absrel('held_complete'),absrel('hit_complete'))
        if name.startswith('start_'):
            expected=A(expected,O(eq(post['rec'],NONE),valid(post['rec'])),imp(valid(post['rec']),neg(sel(post['iv'],post['rec']))))
        queries.append((name,A(ctx,guard,trans(p),neg(expected))))
    # No enabled concrete lane opcode => legal abstract lane idle.
    queries.append(('net_idle',A(ctx,neg(union(network)),trans({}),neg(absrel('net_idle')))))
    # A same-core tick for unrelated work may idle this projection only when
    # local CPU managed guards are absent. Source scheduler gives priority.
    managed=[n for n in cpu if n!='issue']
    queries.append(('cpu_other_or_idle',A(ctx,neg(eq('hold','u')),neg(union(managed)),trans({}),neg(absrel('cpu_other_or_idle')))))
    # For a pending queue at idle, the finite nonempty set has a minimum
    # RR distance. Use its existence as a mathematical theorem, not a solver
    # claim that Z3 can establish finite-set well-ordering from quantifiers.
    has_start=any_core(O(*(rules[n][0] for n in directory if n.startswith('start_'))))
    finite_min=imp(A(eq('tx',NONE),O(any_on('rqR'),any_on('rqW'))),has_start)
    queries.append(('dir_idle',A(ctx,finite_min,neg(any_core(O(*(dir_guard(n) for n in directory)))),trans({}),neg(absrel('dir_idle')))))
    queries.append(('other_line',A(ctx,trans({}),neg(absrel('other_line')))))
    checks=[]
    for name,g in queries:
        script=f'(set-option :timeout {timeout})\n'+L.declarations()+f'\n(assert {g})\n(check-sat)\n';(out/(name+'.smt2')).write_text(script);status,ver=z3_eval(script);(out/(name+'.stdout')).write_text(status+'\n');checks.append(dict(name=name,status=status,passed=status=='unsat'));print(name,status,flush=True)
    report=dict(passed=all(x['passed'] for x in checks),checks=checks,solver=ver);(out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');return report
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=5000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
