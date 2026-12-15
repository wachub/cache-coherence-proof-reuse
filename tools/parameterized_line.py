"""Symbolic-N per-line version-token backend and held-ack induction.
Manual schema translation of ExtendedProtocol + architectural CPU projection.
Payload arrays/speculation are erased; source refinement is a separate audit.
"""
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,all_i,empty,NONE,ZERO,z3_eval,dist
from parameterized_bridge import inv as bridge, BOOL,INT,is_
import argparse,json,re
from pathlib import Path
F={**{k:'(Array Int Bool)' for k in BOOL},**{k:'(Array Int Int)' for k in INT},**{k:'Int' for k in ('owner','tx','hold','phase','kind','latest','mem','rr')}}
def p(x,i='u'): return sel(x,i)
def ismode(i,*ms): return is_(p('mode',i),*ms)
def owned(i): return O(ismode(i,2,3),A('moesi',ismode(i,4)))
def repl(x,m): return re.sub(r'(?<![\w])(?:'+'|'.join(sorted(m,key=len,reverse=True))+r')(?![\w])',lambda z:m[z[0]],x)
def nxt(x): return repl(x,{k:k+'_n' for k in F})
def pt(k,v,i='u'): return store(k,i,v)
def arr(body): return f'(lambda ((j Int)) {body})'
def invariant():
    i='i'; mo=p('mode',i); owner=eq('owner',i); tx=eq('tx',i); idle=eq('tx',NONE); noowner=eq('owner',NONE); phase0=eq('phase','0'); phase1=eq('phase','1'); r=ismode(i,1); m=ismode(i,2); e=ismode(i,3); ow=A('moesi',ismode(i,4)); v=p('val',i); share=p('share',i); w=p('wait',i); wb=p('wb',i); gS=p('grS',i); gM=p('grM',i); gack=p('gack',i); latest='latest'
    owned_any=f'(exists ((j Int)) {A(valid("j"),eq("owner","j"),O(A("moesi",ismode("j",4)),p("wb","j")))})'
    upgrade=A(owner,tx,eq('kind','2'),phase1); clean=A(wb,eq('kind','1'),owner,r)
    clauses=[bridge(),valid('rr'),'(<= 0 mem)','(<= mem latest)',imp(noowner,eq('mem',latest)),imp(A(neg(noowner),neg('moesi')),empty('share')),
        imp(A(idle,neg(noowner)),owned('owner')),
        all_i(A(f'(<= 0 {v})',f'(<= 0 {p("grv",i)})',f'(<= 0 {p("wbv",i)})',
            imp(owner,O(owned(i),wb,A(tx,phase1,eq('kind','2'),gM),A(tx,phase1,eq('kind','3'),gS))),
            imp(m,A(owner,eq(v,latest),empty('share'))),imp(e,A(owner,eq(v,latest),eq('mem',latest),empty('share'))),imp(ow,A(owner,eq(v,latest))),
            imp(share,O(r,p('ack',i),A(gS,eq('kind','1')))),imp(r,A(eq(v,latest),O(share,upgrade,clean),O(noowner,owner,A('moesi',owned_any)))),
            imp(wb,A(eq(p('wbv',i),latest),imp(r,neg(share)),imp(A('moesi',ismode(i,0)),eq('kind','2')))),imp(A(wb,r),eq('mem',latest)),
            imp(gS,A(eq(p('grv',i),latest),O(A(eq('kind','1'),share),A(eq('kind','3'),owner,neg(share))))),
            imp(gM,A(owner,eq(p('grv',i),latest),empty('share'))),
            imp(gack,eq(v,latest)),imp(A(gack,eq('kind','2')),A(m,owner)),imp(A(gack,eq('kind','1')),A(r,share)),imp(A(gack,eq('kind','3')),A(O(e,m),owner)),
            imp(A(phase0,neg(idle),eq('kind','2'),share,neg(tx)),w),
            imp(A(owner,neg(eq('mem',latest))),O(A(O(m,ow),eq(v,latest)),A(wb,eq(p('wbv',i),latest))))))]
    return A(*clauses)
def rules():
    u='u'; mode=p('mode'); pnd=p('pending'); tx=eq('tx',u); ph0=eq('phase','0'); ph1=eq('phase','1'); kind1=eq('kind','1'); kind2=eq('kind','2'); noowner=eq('owner',NONE); hold=eq('hold',u); validmode=O(ismode(u,1,2,3),A('moesi',ismode(u,4))); writemode=ismode(u,2,3); missmode=O(ismode(u,0,1),A('moesi',ismode(u,4))); busy=p('busy'); op=p('op'); base=A(busy,neg(pnd))
    yield 'issue',A(neg(busy),is_('newop',1,2,3)),{'busy':pt('busy','true'),'op':pt('op','newop')}
    for read in (True,False):
        key='rqR' if read else 'rqW'; opguard=eq(op,'1') if read else is_(op,2,3)
        yield 'ask_'+key,A(base,opguard,ismode(u,0) if read else missmode,neg(hold)),{'pending':pt('pending','true'),key:pt(key,'true')}
        write='false' if read else 'true'; rec=A(eq('owner','j'),neg(A('moesi',write,eq('j',u),ismode('j',4)))); invalid=A(p('share','j'),write,neg(eq('j',u)))
        rrsel=all_i(imp(O(p('rqR','i'),p('rqW','i')),f'(<= {dist("rr",u)} {dist("rr","i")})'))
        yield 'start_'+key,A(eq('tx',NONE),p(key),rrsel),{'rr':ite(eq(u,'(- N 1)'),'0','(+ u 1)'),'tx':u,'kind':'1' if read else '2','phase':'0',key:pt(key,'false'),'wait':arr(O(rec,invalid)),'recall':arr(O(p('recall','j'),rec)),'inv':arr(O(p('inv','j'),invalid))}
    b=A(tx,ph0,empty('wait')); exclusive=A(noowner,empty('share'))
    yield 'grant_E',A(b,kind1,exclusive),{'phase':'1','kind':'3','grS':pt('grS','true'),'grv':pt('grv','latest'),'owner':u}
    yield 'grant_S',A(b,kind1,neg(exclusive),O(neg('moesi'),noowner,eq(p('grv'),'latest'))),{'phase':'1','grS':pt('grS','true'),'grv':pt('grv',ite(A('moesi',noowner),'mem',ite('moesi',p('grv'),'latest'))),'share':pt('share','true')}
    yield 'grant_M',A(b,kind2),{'phase':'1','grM':pt('grM','true'),'grv':pt('grv','latest'),'owner':u,'share':ZERO}
    yield 'invalidate',A(p('inv'),ismode(u,1)),{'inv':pt('inv','false'),'mode':pt('mode','0'),'ack':pt('ack','true')}
    for name,guard,newmode in [('recall_dirty_read',A('moesi',kind1,ismode(u,2,4)),'4'),('recall_E_read',A(kind1,ismode(u,3)),'1'),('recall_M_read_MESI',A(neg('moesi'),kind1,ismode(u,2)),'0'),('recall_write',A(kind2,owned(u)),'0')]:
        yield name,A(p('recall'),guard),{'recall':pt('recall','false'),'mode':pt('mode',newmode),'wb':pt('wb','true'),'wbv':pt('wbv',p('val'))}
    yield 'accept_ack',A(p('ack'),p('wait')),{k:pt(k,'false') for k in ('ack','wait','share')}
    ready=A(p('ack','j'),p('wait','j'))
    yield 'bulk_ack',f'(exists ((j Int)) {A(valid("j"),ready)})',{k:arr(ite(A(valid('j'),ready),'false',p(k,'j'))) for k in ('ack','wait','share')}
    wb=A(p('wb'),p('wait')); clean={'wb':pt('wb','false'),'wait':pt('wait','false')}
    yield 'accept_wb_E',A(wb,ismode(u,1),kind1),dict(clean,share=pt('share','true'),owner=NONE)
    yield 'accept_wb_O',A(wb,'moesi',ismode(u,4),kind1),dict(clean,grv=pt('grv',p('wbv'),'tx'))
    yield 'accept_wb_drop',A(wb,ismode(u,0)),dict(clean,owner=NONE,mem=p('wbv'))
    for kind,mode1 in [('grS',ite(eq('kind','3'),'3','1')),('grM','2')]:
        yield 'deliver_'+kind,p(kind),{kind:pt(kind,'false'),'mode':pt('mode',mode1),'val':pt('val',p('grv')),'pending':pt('pending','false'),'gack':pt('gack','true'),'hold':ite(pnd,u,'hold')}
    yield 'accept_gack',A(p('gack'),tx,ph1,eq('hold',NONE)),{'gack':pt('gack','false'),'tx':NONE,'kind':'0','phase':'0'}
    finish={'busy':pt('busy','false'),'op':pt('op','0'),'hold':ite(hold,NONE,'hold')}
    yield 'complete_read',A(base,eq(op,'1'),validmode),finish
    yield 'complete_cas_fail',A(base,eq(op,'3'),writemode),finish
    yield 'complete_write',A(base,is_(op,2,3),writemode),dict(finish,latest='(+ latest 1)',val=pt('val','(+ latest 1)'),mode=pt('mode','2'))
    yield 'other_stutter','true',{}

def declarations(): return '\n'.join(['(declare-const N Int)','(declare-const u Int)','(declare-const newop Int)','(declare-const moesi Bool)']+[f'(declare-const {k}{suf} {ty})' for k,ty in F.items() for suf in ('','_n')])
def run(out,timeout):
    out=Path(out);out.mkdir(parents=True,exist_ok=True);I=invariant();IN=nxt(I);checks=[]
    # Source initialization has arbitrary payload but zero version tokens.
    init=A(' (> N 0)',*(eq(k,ZERO) for k in BOOL),*(eq(k,'((as const (Array Int Int)) 0)') for k in INT),*(eq(k,NONE) for k in ('owner','tx','hold')),*(eq(k,'0') for k in ('phase','kind','mem','latest','rr')))
    queries=[('initial',A(init,neg(I)))]
    for name,guard,patch in rules():
        T=A(guard,*(eq(k+'_n',patch.get(k,k)) for k in F));queries.append((name,A(I,valid('u'),T,neg(IN))))
    for name,g in queries:
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {g})\n(check-sat)\n';(out/(name+'.smt2')).write_text(script);status,ver=z3_eval(script);(out/(name+'.stdout')).write_text(status+'\n');checks.append(dict(name=name,status=status,passed=status=='unsat'));print(name,status,flush=True)
    report=dict(passed=all(x['passed'] for x in checks),checks=checks,solver=ver);(out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');return report
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output-dir',required=True);parser.add_argument('--timeout-ms',type=int,default=5000);args=parser.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
