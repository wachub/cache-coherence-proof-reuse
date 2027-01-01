"""SMT certificates for finite shared-cache extension. All dimensions symbolic
except explicit initialized controls. Source cases are checked on unchanged
C26-C29 relation and transported using the explicit projection/witness.
"""
import argparse,concurrent.futures,hashlib,json,re
from pathlib import Path
from collections import Counter
import finite_shared_cache as F
import verify_integrated_induction as V
from verify_integrated_induction import C
import verify_integrated_totality as T
from finite_shared_cache import A,O,neg,eq,imp,sel,ite,store,M,W,H
DECL=F.declarations(True)
def oldram(a,n=False):return sel('g_mem_n' if n else 'g_mem',a)
def hist(a,v,n=False):return sel(sel(W.w('payload',n),a),v)

def source_goals():
    # Reused C26 induction gives pre/post coherence/payload invariants for
    # every legal old trace. These queries do NOT assume the new invariant
    # or new transition relation to prove old-source frame/guard properties.
    static=F.static()
    canonical=eq('hv',F.hierarchy('g_mem'))
    yield 'source/initial_projection',A(static,C.full_initial(),neg(canonical)),'unsat'
    for label,t in T.CAT.items():
        # x is valid for every case, even flush. Frame is over *all* integer
        # line indices; hierarchy equality includes levels outside 0..D.
        yield 'source/'+label+'/frame_domain',A(static,t,
            neg(A(M.line('x'),imp(neg(eq('ell','x')),eq(oldram('ell',True),oldram('ell')))))),'unsat'
        yield 'source/'+label+'/hierarchy_pointwise',A(static,canonical,t,
            neg(eq(sel(sel('hv_n','ell'),'sc_obs'),
                   ite(H.level('sc_obs'),oldram('ell',True),'0')))),'unsat'
        # If backing version changes, it is the *new latest* version, so
        # coherent interface data w_ref_n is precisely the writeback value.
        ctx=A(static,t,M.line('x'),V.LINE['coherence']('x'))
        yield 'source/'+label+'/write_authority',A(ctx,neg(eq(oldram('x',True),oldram('x'))),
                                neg(eq(oldram('x',True),sel('g_latest_n','x')))),'unsat'
        # Old payload history at an unchanged backing version is never
        # overwritten (all fresh publications increment latest).
        ctx=A(static,t,M.line('ell'),V.LINE['coherence']('ell'))
        yield 'source/'+label+'/unchanged_payload',A(ctx,eq(oldram('ell',True),oldram('ell')),
                 neg(eq(hist('ell',oldram('ell',True),True),hist('ell',oldram('ell'))))),'unsat'
        if label in F.GRANTS:
            read=F.read_case(label)
            # Both preludes cannot change the backing while a grant is active;
            # ownerless grants consume actual backing data, not an owner recall.
            yield 'source/'+label+'/backing_grant',A(static,t,V.LINE['coherence']('x'),read,
                neg(A(eq(sel(sel('g_grv_n','x'),'u'),oldram('x')),eq('g_mem_n','g_mem')))),'unsat'
    # What the all-case construction guarantees after source lemmas:
    # physical RAM reconstructs the exact projected version map. Use array
    # extensionality only after proving the per-line frame above.
    raw='sc_raw_ram_v'; old='sc_ram_v'
    frame=M.forall('sc_addr',neg(eq('sc_addr','x')),eq(sel(raw,'sc_addr'),sel(old,'sc_addr')))
    wr=neg(eq(sel(raw,'x'),sel(old,'x')))
    terms=F.macro_terms('false',wr,'x',sel(raw,'x'),'sc_wd')
    yield 'bridge/ram_map_exact',A(frame,eq('sc_ram_v_n',terms['sc_ram_v_n']),neg(eq('sc_ram_v_n',raw))),'unsat'
    # Source post C26 payload invariant implies the chosen new write data.
    yield 'bridge/new_write_data',A(eq(oldram('x',True),sel('g_latest_n','x')),
        W.meminv('x',True),neg(eq(sel('w_ref_n','x'),hist('x',oldram('x',True),True)))),'unsat'
    # Build the actual grant output from the physical reply, with the
    # proven old expected token. It equals the source raw result exactly.
    raw='sc_raw_grv'
    sent=store(raw,'x',store(sel(raw,'x'),'u','sc_reply_v'))
    yield 'bridge/grant_map_exact',A(eq('sc_reply_v',sel(sel(raw,'x'),'u')),neg(eq(sent,raw))),'unsat'
    yield 'bridge/backing_reply_payload',A(F.ram_inv('x'),eq('sc_reply_v',F.ram('v')),eq('sc_reply_d',F.ram('d')),
                     neg(eq('sc_reply_d',hist('x','sc_reply_v')))),'unsat'
    # Macro guard exclusivity: every read is on a grant, which frames RAM
    # under the previous source grant lemma. Thus a concrete successor
    # is constructible for every old successor, not merely a forward sim.
    yield 'bridge/read_write_disjoint',A(eq('sc_raw_ram_v','sc_ram_v'),neg(eq(sel('sc_raw_ram_v','x'),F.ram('v')))),'unsat'

def comp_goals():
    p=A(F.small_static(),M.line('x'))
    pre=F.cache_inv()
    local=A(p,F.lookup_choice(),F.cache_inv('sc_hit',F.slot('sc_hit','x')),
             eq('sc_reply_v',F.reply('v')),eq('sc_reply_d',F.reply('d')))
    yield 'component/init_invariant',A(F.small_static(),F.initial_cache(),neg(pre)),'unsat'
    yield 'component/init_ram',A(F.small_static(),F.initial_cache(),neg(A(eq(F.ram('v'),'0'),eq(F.ram('d'),'0')))),'unsat'
    yield 'component/hit_correct',A(local,neg(A(eq('sc_reply_v',F.ram('v')),eq('sc_reply_d',F.ram('d'))))),'unsat'
    # Constructive bounded first-hit scan. For a prefix k, min==k denotes
    # no hit yet; extend the prefix without any assumption on cache hits.
    def prefix(k,m):
        return A(f'(<= 0 {m})',f'(<= {m} {k})',
            O(eq(m,k),F.hit(m)),
            M.forall('sc_scan',A(F.lv('sc_scan'),f'(< sc_scan {m})'),neg(F.hit('sc_scan'))))
    yield 'component/min_base',A(p,neg(prefix('0','0'))),'unsat'
    k='sc_prefix'; m='sc_min'; k1=f'(+ {k} 1)'
    nextm=ite(eq(m,k),ite(F.hit(k),k,k1),m)
    yield 'component/min_extend',A(p,f'(<= 0 {k})',f'(< {k} D)',prefix(k,m),neg(prefix(k1,nextm))),'unsat'
    yield 'component/min_finish',A(p,prefix('D','sc_hit'),neg(F.lookup_choice())),'unsat'
    # Each macro creates only finite slots. Verify preservation at an
    # arbitrary observed level/slot, exact hit/read fill and clean eviction.
    for name,read,write in [('read','true','false'),('write','false','true'),('idle','false','false')]:
        t=F.macro(read,write)
        ctx=A(p,pre,t,F.cache_inv('sc_hit',F.slot('sc_hit','x')))
        # Read correctness is established above; include only its checked
        # consequence to avoid replaying a quantified min search per goal.
        if name=='read':ctx=A(ctx,eq('sc_reply_v',F.ram('v')),eq('sc_reply_d',F.ram('d')))
        yield 'component/'+name+'/induction',A(ctx,neg(F.cache_inv(n=True))),'unsat'
        yield 'component/'+name+'/other_line_ram',A(ctx,neg(eq('ell','x')),
                neg(A(*(eq(F.ram(k,'ell',True),F.ram(k,'ell')) for k in ('v','d'))))),'unsat'
        if name=='read':
            h='sc_obs';j=F.slot(h,'x')
            yield 'component/read/fill_above_hit',A(ctx,F.lv(h),f'(< {h} sc_hit)',
                neg(A(F.hit(h,'x',True),eq(F.cell('sc_version',h,j,True),'sc_reply_v'),
                          eq(F.cell('sc_data',h,j,True),'sc_reply_d')))),'unsat'
            yield 'component/read/at_or_below_hit_frames',A(ctx,F.lv(h),f'(>= {h} sc_hit)',
                neg(A(*(eq(sel(k,h),sel(k+'_n',h)) for k in F.SLOTS)))),'unsat'
            # If the resident victim maps to this slot, a distinct tag
            # cannot remain resident after the fill (actual physical eviction).
            a=F.cell('sc_tag',h,j)
            yield 'component/read/clean_conflict_evicts',A(ctx,F.lv(h),f'(< {h} sc_hit)',
                  F.hit(h,a),eq(F.slot(h,a),j),neg(eq(a,'x')),F.hit(h,a,True)),'unsat'
        elif name=='write':
            h='sc_obs';j=F.slot(h,'x')
            yield 'component/write/updates_resident',A(ctx,F.hit(h),
                neg(A(F.hit(h,'x',True),eq(F.cell('sc_version',h,j,True),'sc_wv'),
                    eq(F.cell('sc_data',h,j,True),'sc_wd')))),'unsat'
            yield 'component/write/no_allocate',A(ctx,F.lv(h),neg(F.hit(h)),F.hit(h,'x',True)),'unsat'
            yield 'component/write/ram_exact',A(ctx,neg(A(eq(F.ram('v','x',True),'sc_wv'),eq(F.ram('d','x',True),'sc_wd')))),'unsat'
        else:yield 'component/idle/frames',A(ctx,neg(A(*(eq(k,k+'_n') for k in F.STATE)))),'unsat'
    # Same-level capacity: only tags mapping to their one slot can be valid.
    a='x';b='ell';h='sc_obs'
    yield 'component/direct_mapped_exclusion',A(p,M.line(b),F.hit(h,a),F.hit(h,b),
         eq(F.slot(h,a),F.slot(h,b)),neg(eq(a,b))),'unsat'

# Initialized SMT traces of the exact macro constructor. Distinct capacity
# 1/2 yields L2 conflict while L3 still has the victim. RAM values are
# introduced only through macro writes.
CONTROL_STEPS=[
 ('read0_cold','0',True,False,'0','0',2,0),
 ('read0_L2','0',True,False,'0','0',0,0),
 ('read1_cold','1',True,False,'0','0',2,0),
 ('read0_L3','0',True,False,'0','0',1,0),
 ('read2_conflict','2',True,False,'0','0',2,0),
 ('read0_evicted','0',True,False,'0','0',2,0),
 ('write0','0',False,True,'1','42',2,0),
 ('read0_updated','0',True,False,'0','0',0,42),
 ('write3_noalloc','3',False,True,'1','77',2,0),
 ('read3_memory','3',True,False,'0','0',2,77),
 ('read3_L2','3',True,False,'0','0',0,77)]
def control_assign(slots,rv,rd,suffix=''):
    def arr(t,v,entries):
        z=M.const(t,v)
        for i,val in sorted(entries.items()):z=store(z,str(i),str(val).lower() if isinstance(val,bool) else str(val))
        return z
    eqs=[]
    for k in F.SLOTS:
        bt='(Array Int Bool)' if k=='sc_valid' else F.AI
        default='false' if k=='sc_valid' else '0'
        levels={}
        for h,row in enumerate(slots):
            entries={}
            for j,(address,version,data) in row.items():
                entries[j]={'sc_valid':True,'sc_tag':address,'sc_version':version,'sc_data':data}[k]
            levels[h]=arr(bt,default,entries)
        eqs.append(eq(k+suffix,arr(F.SLOTS[k],M.const(bt,default),levels)))
    eqs.extend((eq('sc_ram_v'+suffix,arr(F.AI,'0',rv)),eq('sc_ram_d'+suffix,arr(F.AI,'0',rd))))
    return A(*eqs)

def controls():
    static=A(F.small_static(),eq('D','2'),eq('L','4'),eq(F.CAP,store(M.const(F.AI,'2'),'0','1')))
    slots=[{},{}];rv={};rd={};caps=[1,2]
    yield 'controls/initialized_state_exists',DECL,A(static,control_assign(slots,rv,rd),F.initial_cache()),'sat'
    for i,(label,a,read,write,wv,wd,h,v) in enumerate(CONTROL_STEPS):
        a=int(a);wv=int(wv);wd=int(wd)
        before=control_assign(slots,rv,rd)
        old_slots=[dict(s) for s in slots]
        actual_hit=next((lev for lev,row in enumerate(slots) if row.get(a%caps[lev],(-1,0,0))[0]==a),2) if read else 2
        reply=(slots[actual_hit][a%caps[actual_hit]][1:] if actual_hit<2 else (rv.get(a,0),rd.get(a,0))) if read else (0,0)
        assert (actual_hit,reply[1])==(h,v),(label,actual_hit,reply)
        if read:
            for lev in range(actual_hit):slots[lev][a%caps[lev]]=(a,*reply)
        elif write:
            rv[a]=wv;rd[a]=wd
            for lev in range(2):
                j=a%caps[lev]
                if slots[lev].get(j,(-1,0,0))[0]==a:slots[lev][j]=(a,wv,wd)
        after=control_assign(slots,rv,rd,'_n')
        reply_eq=A(eq('sc_hit',str(h)),eq('sc_reply_v',str(reply[0])),eq('sc_reply_d',str(v)))
        witness=A(static,before,after,reply_eq)
        macro=F.macro(str(read).lower(),str(write).lower(),str(a),str(wv),str(wd))
        # Exact constructive path: every chosen concrete initialized successor
        # satisfies the real macro; no expensive existential model search.
        yield 'controls/trace/'+label,DECL,A(witness,neg(macro)),'unsat'
        if label=='write0':
            # Explicit stale data mutant: all other concrete fields correct.
            atoms=list(T.flat(T.parse(after)))
            bad=A(*(eq('sc_data_n','sc_data') if isinstance(atom,list) and atom[:2]==['=','sc_data_n'] else T.fmt(atom) for atom in atoms))
            yield 'controls/mutant_stale_write',DECL,A(static,before,bad,reply_eq,neg(F.cache_inv('0','0',True))),'sat'
        if label=='read1_cold':
            atoms=list(T.flat(T.parse(after)))
            bad=A(*(eq('sc_tag_n','sc_tag') if isinstance(atom,list) and atom[:2]==['=','sc_tag_n'] else T.fmt(atom) for atom in atoms))
            yield 'controls/mutant_lost_fill',DECL,A(static,before,bad,reply_eq,neg(F.hit('0','1',True))),'sat'

def actual_goals():
    # The explicit local bridge obligations above justify these equality
    # premises. Check the generated outer relation (not a copied sketch)
    # maps to the actual source disjunct with the same state/actor/event.
    # Direct attempt returned UNKNOWN for four directory cases due to
    # array/lambda reasoning. Exact equality substitution is sufficient:
    # extract the actual raw source conjunct; replacing its two outputs by
    # the equal physical outputs yields the exact projected old disjunct.
    normalize={'backend_accept_wb_E','backend_accept_wb_O','backend_accept_wb_drop','backend_dir_idle'}
    for label,actual in F.catalogue():
        raw=T.parse(actual)[1]
        if label in F.GRANTS:raw=raw[1]
        normalized=T.inst(T.fmt(raw),{'sc_raw_ram_v':'sc_ram_v_n','sc_raw_grv':'g_grv_n'})
        target=F.project(T.CAT[label])
        assert T.parse(normalized)==T.parse(target),(label,'raw-source congruence')
        if label in normalize:
            yield 'actual/'+label+'/projection_congruence',A(normalized,neg(target)),'unsat'
            continue
        equalities=[eq('sc_ram_v_n','sc_raw_ram_v')]
        if label in F.GRANTS:equalities.append(eq('g_grv_n','sc_raw_grv'))
        yield 'actual/'+label+'/projection',A(actual,*equalities,neg(F.project(T.CAT[label]))),'unsat'
    # Nonvacuity including the concrete shared arrays and actual initialization.
    small=A(F.initial(),*(eq(k,'1') for k in ('N','L','D','Q','R','C','P','G')),eq('K','0'),
            eq(F.CAP,M.const(F.AI,'1')),eq('trap_vector',M.const(F.AI,'0')))
    yield 'actual/initialized_nonvacuity',small,'sat'

def goals():
    for n,g,e in source_goals():yield n,DECL,g,e
    for n,g,e in comp_goals():yield n,DECL,g,e
    yield from controls()
    for n,g,e in actual_goals():yield n,DECL,g,e

def main():
    p=argparse.ArgumentParser();p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);p.add_argument('--jobs',type=int,default=5);p.add_argument('--filter',default='');a=p.parse_args()
    tasks=[(n,g,e,d,str(a.output_dir),a.timeout_ms) for n,d,g,e in goals() if re.search(a.filter,n)]
    a.output_dir.mkdir(parents=True,exist_ok=True);results=[]
    print('cases',len(T.CAT),'queries',len(tasks),flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for r in pool.map(V.run_one,tasks,chunksize=1):
            results.append(r)
            if not r['passed'] or len(results)%40==0:print(len(results),r['name'],r['status'],r['seconds'],flush=True)
    out=dict(passed=not a.filter and all(r['passed'] for r in results),complete=not a.filter,
        queries=len(results),status_counts=dict(Counter(r['status'] for r in results)),results=results,cases=list(T.CAT))
    (a.output_dir/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:out[k] for k in ('passed','queries','status_counts')},flush=True)
    return 0 if all(r['passed'] for r in results) else 1
if __name__=='__main__':raise SystemExit(main())
