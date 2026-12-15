"""Symbolic-size guard and projection bridge for the existing line schema.

This checks consequences of the concrete invariant clauses, not their induction.
The concrete invariant is transcribed from ExtendedProtocol/System/StarvationSpec
and LocalArbitration; full arbitrary-size preservation remains a separate gate.
"""
from parameterized_progress import A,O,neg,eq,imp,ite,sel,valid,all_i,any_on,empty,NONE,z3_eval
import argparse,json
from pathlib import Path

def is_(x,*vs): return O(*(eq(x,str(v)) for v in vs))
BOOL=('rqR','rqW','pending','share','wait','inv','recall','ack','wb','grS','grM','gack','busy')
INT=('mode','val','grv','wbv','op')
def f(x,i): return sel(x,i)
def b(x): return any_on(x)
def inv():
    i='i'; mode=f('mode',i); owner_i=eq('owner',i); tx_i=eq('tx',i); phase0=eq('phase','0'); phase1=eq('phase','1'); idle=eq('tx',NONE); no_owner=eq('owner',NONE); w=f('wait',i); p=f('pending',i); q=O(f('rqR',i),f('rqW',i)); grant=O(f('grS',i),f('grM',i)); msgs=O(*(f(x,i) for x in ('inv','recall','ack','wb'))); op=f('op',i); busy=f('busy',i)
    # The ownership/mode facts used in the actual transition guards.
    owner_mode=O(is_(mode,2,3),A('moesi',eq(mode,'4')))
    readable=O(is_(mode,1,2,3),A('moesi',eq(mode,'4')))
    miss_w=O(is_(mode,0,1),A('moesi',eq(mode,'4')))
    rec_or_wb=O(f('recall',i),f('wb',i))
    held=eq('hold',i)
    terms=[f'(>= N 1)',O(no_owner,valid('owner')),O(idle,valid('tx')),O(eq('hold',NONE),valid('hold')),is_('phase',0,1),is_('kind',0,1,2,3),imp(neg(idle),is_('kind',1,2,3)),imp(A(neg(idle),phase0),is_('kind',1,2)),imp(phase1,neg(idle)),imp(idle,A(phase0,eq('kind','0'))),imp(neg(eq('hold',NONE)),eq('hold','tx'))]
    pt=[O(is_(mode,0,1,2,3),A('moesi',eq(mode,'4'))),imp(busy,is_(op,1,2,3)),imp(neg(busy),eq(op,'0')),
        imp(idle,A(*(neg(f(x,i)) for x in ('wait','inv','recall','ack','wb','grS','grM','gack')))),imp(phase1,neg(w)),
        imp(p,A(busy,O(q,tx_i))),imp(f('rqR',i),A(p,eq(mode,'0'),eq(op,'1'))),imp(f('rqW',i),A(p,miss_w,is_(op,2,3))),neg(A(f('rqR',i),f('rqW',i))),
        imp(A(tx_i,phase0),A(p,neg(q),miss_w)),imp(A(tx_i,phase0,eq('kind','1')),eq(mode,'0')),
        imp(f('inv',i),A(eq(mode,'1'),f('share',i),w,neg(idle),phase0,eq('kind','2'))),
        imp(f('recall',i),A(owner_mode,owner_i,w,neg(idle),phase0)),
        imp(f('ack',i),A(eq(mode,'0'),f('share',i),w,neg(idle),phase0,eq('kind','2'))),
        imp(f('wb',i),A(O(is_(mode,0,1),A('moesi',eq(mode,'4'))),owner_i,w,eq(f('wbv',i),'latest'),neg(idle),phase0,imp(eq(mode,'1'),eq('kind','1')),imp(A('moesi',eq(mode,'4')),eq('kind','1')))),
        imp(msgs,w),imp(w,A(neg(idle),phase0,msgs)),
        *(neg(A(f(x,i),f(y,i))) for x,y in [('inv','recall'),('inv','ack'),('inv','wb'),('recall','ack'),('recall','wb'),('ack','wb')]),
        imp(f('grS',i),A(eq(mode,'0'),tx_i,phase1,is_('kind',1,3),p,neg(q))),
        imp(f('grM',i),A(miss_w,tx_i,phase1,eq('kind','2'),p,neg(q))),
        imp(f('gack',i),A(tx_i,phase1,is_(mode,1,2,3))),imp(A(f('gack',i),p),q),
        imp(A(tx_i,phase1),O(grant,f('gack',i))),
        # StarvationSpec: compatibility of active grant and current CPU op.
        imp(A(p,tx_i,neg(q)),O(A(is_('kind',1,3),eq(op,'1')),A(eq('kind','2'),is_(op,2,3)))),
        # LocalArbitration held state includes the effective completion guard.
        imp(held,A(busy,tx_i,f('gack',i),phase1,neg(p),O(A(eq(op,'1'),readable),A(is_(op,2,3),is_(mode,2,3))))),
        # Owner consistency / MOESI forwarding version condition from protocol invariant.
        imp(A(phase0,neg(no_owner),owner_i),O(owner_mode,f('wb',i))),
        imp(A(phase0,neg(idle),owner_i,neg(O(A(eq('kind','1'),eq(mode,'4')),A(tx_i,eq(mode,'4'))))),w),
        imp(A('moesi',eq('kind','1'),phase0,tx_i,neg(no_owner),eq(f('mode','owner'),'4'),empty('wait')),eq(f('grv',i),'latest'))]
    terms.append(all_i(A(*pt)))
    return A(*terms)

def declarations():
    return '\n'.join(['(declare-const N Int)','(declare-const c Int)','(declare-const j Int)','(declare-const owner Int)','(declare-const tx Int)','(declare-const hold Int)','(declare-const phase Int)','(declare-const kind Int)','(declare-const latest Int)','(declare-const moesi Bool)']+[f'(declare-const {x} (Array Int Bool))' for x in BOOL]+[f'(declare-const {x} (Array Int Int))' for x in INT])

def goals():
    I=inv(); i='c'; mode=f('mode',i); tx_i=eq('tx',i); p=f('pending',i); q=O(f('rqR',i),f('rqW',i)); g=O(f('grS',i),f('grM',i)); phase0=eq('phase','0'); phase1=eq('phase','1'); idle=eq('tx',NONE); held=eq('hold',i); op=f('op',i)
    ctx=A(I,valid(i),valid('j'))
    # Projection of concrete pending to queued or active pre-delivery.
    abstract_p=O(q,A(tx_i,O(phase0,g)))
    net=O(A(f('inv',i),eq(mode,'1')),A(f('recall',i),O(A(eq('kind','1'),O(is_(mode,2,3),A('moesi',eq(mode,'4')))),A(eq('kind','2'),O(is_(mode,2,3),A('moesi',eq(mode,'4')))))),g)
    wb_accept=A(f('wb',i),f('wait',i),O(eq(mode,'0'),A(eq(mode,'1'),eq('kind','1')),A('moesi',eq(mode,'4'),eq('kind','1'))))
    exclusive=A(eq('owner',NONE),empty('share'))
    read_grant=A(tx_i,phase0,eq('kind','1'),empty('wait'),O(exclusive,A(neg(exclusive),O(neg('moesi'),eq('owner',NONE),eq(f('grv',i),'latest')))))
    write_grant=A(tx_i,phase0,eq('kind','2'),empty('wait'))
    read_hit=A(eq(op,'1'),O(is_(mode,1,2,3),A('moesi',eq(mode,'4')))); write_hit=A(is_(op,2,3),is_(mode,2,3)); ask_read=A(eq(op,'1'),eq(mode,'0')); ask_write=A(is_(op,2,3),O(is_(mode,0,1),A('moesi',eq(mode,'4'))))
    return {
        'pending_projection':A(ctx,neg(eq(p,abstract_p))),
        'no_queued_while_held':A(ctx,held,q),
        'unique_recall':A(ctx,f('recall',i),f('recall','j'),neg(eq(i,'j'))),
        'unique_owner_response':A(ctx,f('wb',i),f('wb','j'),neg(eq(i,'j'))),
        'recall_and_response_cannot_coexist':A(ctx,f('recall',i),f('wb','j')),
        'grant_and_gack_cannot_coexist':A(ctx,g,f('gack','j')),
        'network_opcode_available':A(ctx,O(f('inv',i),f('recall',i),g),neg(net)),
        'owner_response_opcode_available':A(ctx,f('wb',i),neg(wb_accept)),
        'no_outstanding_messages_implies_no_wait':A(ctx,empty('inv'),empty('recall'),empty('ack'),empty('wb'),neg(empty('wait'))),
        'grant_opcode_available':A(ctx,tx_i,phase0,empty('inv'),empty('recall'),empty('ack'),empty('wb'),neg(O(read_grant,write_grant))),
        'core_nonpending_ask_or_complete':A(ctx,f('busy',i),neg(p),neg(O(read_hit,write_hit,ask_read,ask_write))),
        'held_completion_available':A(ctx,held,neg(A(f('busy',i),neg(p),O(read_hit,write_hit)))),
        'grant_operation_compatible':A(ctx,g,neg(O(A(f('grS',i),eq(op,'1')),A(f('grM',i),is_(op,2,3))))),
    }

def run(out,timeout):
    out=Path(out);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,g in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {g})\n(check-sat)\n';(out/(name+'.smt2')).write_text(script);status,version=z3_eval(script);(out/(name+'.stdout')).write_text(status+'\n');results.append(dict(name=name,status=status,passed=status=='unsat'));print(name,status)
    report=dict(passed=all(r['passed'] for r in results),solver=version,scope='Symbolic N guard implications conditional on transcribed invariant',checks=results);(out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=5000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
