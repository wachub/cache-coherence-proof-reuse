"""Finite non-inclusive write-through shared hierarchy extension of C26-C29.

Actual state has per-level finite direct-mapped slots and one RAM map.
The original g_mem/hv fields are removed from the concrete declarations;
the all-WT resident hierarchy is a *projection*. Directory/CPU/network
rules are inherited with an explicit backing reply on ownerless grants.
A shared traversal is an atomic macro in the original actor tick.
"""
import verify_integrated_totality as T
from verify_integrated_induction import C,M,W,H,E,B,A,O,neg,eq,imp,sel
from parameterized_progress import ite,store,NONE

AI=W.AI; AA=W.AA; AB2='(Array Int (Array Int Bool))'
CAP='sc_capacity'
SLOTS={'sc_valid':AB2,'sc_tag':AA,'sc_version':AA,'sc_data':AA}
RAM={'sc_ram_v':AI,'sc_ram_d':AI}
STATE={**SLOTS,**RAM}
EVENT={'sc_hit':'Int','sc_reply_v':'Int','sc_reply_d':'Int',
       'sc_raw_ram_v':AI,'sc_raw_grv':M.F['g_grv']}
GRANTS={'backend_grant_E','backend_grant_S','backend_grant_M'}
assert GRANTS<=T.CAT.keys()

def lv(h): return H.link(h)
def slot(h,a):return f'(mod {a} {sel(CAP,h)})'
def fld(k,n=False):return k+('_n' if n else '')
def cell(k,h,j,n=False):return sel(sel(fld(k,n),h),j)
def vld(h,j,n=False):return cell('sc_valid',h,j,n)
def hit(h,a='x',n=False):
    j=slot(h,a)
    return A(lv(h),vld(h,j,n),eq(cell('sc_tag',h,j,n),a))
def ram(k,a='x',n=False):return sel(fld('sc_ram_'+k,n),a)
def static():return A(T.static(),M.forall('sc_h',lv('sc_h'),f'(>= {sel(CAP,"sc_h")} 1)'),
                       M.forall('sc_h',lv('sc_h'),sel('wt','sc_h')))
def small_static():return A('(>= L 1)','(>= D 1)',M.forall('sc_h',lv('sc_h'),f'(>= {sel(CAP,"sc_h")} 1)'))
def domain(h,j):return A(lv(h),f'(<= 0 {j})',f'(< {j} {sel(CAP,h)})')
def cache_inv(h='sc_obs',j='sc_j',n=False):
    a=cell('sc_tag',h,j,n)
    return imp(A(domain(h,j),vld(h,j,n)),A(M.line(a),eq(j,slot(h,a)),
               eq(cell('sc_version',h,j,n),ram('v',a,n)),
               eq(cell('sc_data',h,j,n),ram('d',a,n))))
def ram_inv(a='ell',n=False):
    # The inherited version-token payload map is the reference interpretation,
    # never a backing-cache lookup source. Inbound write data is the existing
    # coherence controller's authoritative payload at its backing interface.
    return eq(ram('d',a,n),sel(sel(W.w('payload',n),a),ram('v',a,n)))
def initial_cache():
    return A(*(eq(k,M.const(t,M.const('(Array Int Bool)' if k=='sc_valid' else AI,
                        'false' if k=='sc_valid' else '0'))) for k,t in SLOTS.items()),
             *(eq(k,M.const(t,'0')) for k,t in RAM.items()))
def hierarchy(v):
    # Reconstruct the old all-WT per-line version chain, without retaining
    # any of its resident level arrays in the physical state.
    return M.lam('sc_pl',M.lam('sc_ph',ite(H.level('sc_ph'),sel(v,'sc_pl'),'0')))
def projection(n=False,raw=False):
    suf='_n' if n else ''
    v='sc_raw_ram_v' if raw else fld('sc_ram_v',n)
    return {'g_mem'+suf:v,'hv'+suf:hierarchy(v)}
def project(form,post_raw=False):
    return T.inst(form,{**projection(),**projection(True,post_raw)})
def initial():return A(static(),project(C.full_initial()),initial_cache())

def lookup_choice(a='x',h='sc_hit'):
    return A(f'(<= 0 {h})',f'(<= {h} D)',O(eq(h,'D'),hit(h,a)),
        M.forall('sc_k',A(lv('sc_k'),f'(< sc_k {h})'),neg(hit('sc_k',a))))
def reply(k,a='x',h='sc_hit'):
    return ite(eq(h,'D'),ram(k,a),cell('sc_version' if k=='v' else 'sc_data',h,slot(h,a)))
def macro_terms(read,write,a,wv,wd):
    """One hierarchy macro; pure assignment except finite first-hit witness.
    Read fills *only* the missed levels above the first hit/RAM. Write
    updates matching resident copies and RAM; no allocation, no dirty victim.
    """
    h='sc_update_h'; j=slot(h,a)
    fill=A(read,lv(h),f'(< {h} sc_hit)')
    update=A(write,hit(h,a))
    out={}
    for k in SLOTS:
        before=sel(k,h)
        val={'sc_valid':'true','sc_tag':a,'sc_version':'sc_reply_v','sc_data':'sc_reply_d'}[k]
        nxt=ite(fill,store(before,j,val),before)
        if k in ('sc_version','sc_data'):nxt=ite(update,store(before,j,wv if k=='sc_version' else wd),nxt)
        out[k+'_n']=M.lam(h,nxt)
    out['sc_ram_v_n']=ite(write,store('sc_ram_v',a,wv),'sc_ram_v')
    out['sc_ram_d_n']=ite(write,store('sc_ram_d',a,wd),'sc_ram_d')
    out['sc_reply_v']=ite(read,reply('v',a),'0')
    out['sc_reply_d']=ite(read,reply('d',a),'0')
    return out
def macro(read,write,a='x',wv='sc_wv',wd='sc_wd'):
    return A(M.line(a),neg(A(read,write)),ite(read,lookup_choice(a),eq('sc_hit','D')),
              *(eq(k,v) for k,v in macro_terms(read,write,a,wv,wd).items()))
def read_case(label):
    # Both eviction preludes are inactive on any grant (active directory
    # transaction). An ownerless grant is the existing backing-read interface.
    return eq(sel('e_mid_owner','x'),NONE) if label in GRANTS else 'false'
def actual_case(label):
    old=project(T.CAT[label],post_raw=True)
    read=read_case(label)
    if label in GRANTS:
        # The old proposed token is combinational, not the transmitted token.
        # Supply the actual cache/RAM lookup version to the grant instead.
        old=T.inst(old,{'g_grv_n':'sc_raw_grv'})
        g=ite(read,store('sc_raw_grv','x',store(sel('sc_raw_grv','x'),'u','sc_reply_v')),'sc_raw_grv')
        old=A(old,eq('g_grv_n',g))
    write=neg(eq(sel('sc_raw_ram_v','x'),ram('v')))
    # The old coherent backend supplies the authoritative data for a
    # backing-version update (accept writeback, eviction, or L1 WT publish).
    # No backing hit/miss data is fetched from w_payload or w_ref.
    return A(old,macro(read,write,'x',sel('sc_raw_ram_v','x'),sel('w_ref_n','x')))
def catalogue():
    return ((label,actual_case(label)) for label in T.CAT)
def transition():return O(*(t for _,t in catalogue()))
def declarations(proof=False):
    # Source g_mem/hv only exist in proof comparisons, not physical state.
    base=T.DECL if proof else '\n'.join(l for l in T.DECL.splitlines()
           if not any(l.startswith('(declare-const '+k+' ') for k in ('g_mem','g_mem_n','hv','hv_n')))
    extra={CAP:AI,**{k+s:t for k,t in STATE.items() for s in ('','_n')},**EVENT,
           'sc_obs':'Int','sc_j':'Int','sc_wv':'Int','sc_wd':'Int','sc_read':'Bool','sc_write':'Bool',
           'sc_prefix':'Int','sc_min':'Int'}
    return base+'\n'+'\n'.join(f'(declare-const {k} {v})' for k,v in extra.items())
