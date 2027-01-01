"""Independent operational TSO/PSO mini-ISA specification.

Only abstract memory, architectural registers/control, and sequences of
committed-but-unpublished stores. No cache/ROB/directory/scheduler state,
controller imports, implementation results, or implementation guards.
All formula names use this module's abstract state vocabulary; the proof
adapter substitutes a projection only after constructing the spec.

A step is one architectural instruction, one buffer publication, or a
stutter. A publication and a NON-memory instruction may be combined as
a macro: the publication happens first, then that instruction. The two
updates have disjoint footprints and the instruction never reads memory
or the store queue. No claim of completeness of implementation behaviors.
"""
def A(*f): return '(and '+' '.join(f)+')' if f else 'true'
def O(*f): return '(or '+' '.join(f)+')' if f else 'false'
def E(a,b): return f'(= {a} {b})'
def N(a): return f'(not {a})'
def I(a,b): return f'(=> {a} {b})'
def J(a,b,c): return f'(ite {a} {b} {c})'
def at(a,i): return f'(select {a} {i})'
def put(a,i,v): return f'(store {a} {i} {v})'
def add(a,b): return f'(+ {a} {b})'
def sub(a,b): return f'(- {a} {b})'
def domain(i,limit): return A(f'(<= 0 {i})',f'(< {i} {limit})')
def all_(i,body): return f'(forall (({i} Int)) {body})'
def one_of(x,*ns): return O(*(E(x,str(k)) for k in ns))
def const(t,v): return f'((as const {t}) {v})'
INTS='(Array Int Int)'
BOOLS='(Array Int Bool)'
ROWS='(Array Int (Array Int Int))'
ARCH={'pc':INTS,'regs':ROWS,'flag':BOOLS,'epc':INTS,'cause':INTS,
      'intrap':BOOLS,'halted':BOOLS,'retired':INTS,'traps':INTS}
FIELDS={**ARCH,'size':INTS,'addresses':ROWS,'values':ROWS,'memory':INTS}
PROGRAM=('opcode','ra','rb','rc','rd','imm')
LOCAL=('alu','branch','halt','eret','trap')
INSTRUCTIONS=('stutter','load_buffer','load_memory','store','cas','fence',*LOCAL)

def state_name(k,n=False):return 'am_'+k+('_n' if n else '')
def row(k,c='u',n=False):return at(state_name(k,n),c)
def cell(k,j,c='u',n=False):return at(row(k,c,n),j)
def mem(a,n=False):return at(state_name('memory',n),a)
def dec(k,c='u'):return at(at('prog_'+k,c),row('pc',c))
def reg(i,c='u'):return at(row('regs',c),f'(mod {i} G)')
def operands(c='u'):
    op=dec('opcode',c)
    return dict(op=op,address=add(reg(dec('ra',c),c),dec('imm',c)),
        data=reg(dec('rb',c),c),replacement=reg(dec('rc',c),c),
        rd=f'(mod {dec("rd",c)} G)',imm=dec('imm',c))
def legal(c='u'):
    o=operands(c)
    return A(domain(row('pc',c),'P'),one_of(o['op'],*range(1,10)),
        I(one_of(o['op'],1,2,3),domain(o['address'],'L')),
        I(E(o['op'],'9'),row('intrap',c)))
def fault_code(c='u'):
    o=operands(c); pcok=domain(row('pc',c),'P')
    return J(A(pcok,E(o['op'],'7')),'3',
        J(A(pcok,one_of(o['op'],1,2,3),N(domain(o['address'],'L'))),'2','1'))
def live(j,c='u',n=False):return domain(j,row('size',c,n))
def no_match(a,c='u'):
    return all_('ref_j',I(live('ref_j',c),N(E(cell('addresses','ref_j',c),a))))
def youngest(j,a,c='u'):
    return A(live(j,c),E(cell('addresses',j,c),a),
        all_('ref_j',I(A(live('ref_j',c),f'(> ref_j {j})'),N(E(cell('addresses','ref_j',c),a)))))
def publication_guard(j,c='u'):
    # Standard PSO permits arbitrary bypass across addresses, preserving
    # order at the same address. TSO always drains the queue head.
    return A(live(j,c),O('pso',E(j,'0')),
        all_('ref_j',I(A(live('ref_j',c),f'(< ref_j {j})'),
            N(E(cell('addresses','ref_j',c),cell('addresses',j,c))))))
def wellformed(c='c'):
    return A(f'(<= 0 {row("size",c)})',f'(<= {row("size",c)} Q)',
        all_('ref_j',I(live('ref_j',c),domain(cell('addresses','ref_j',c),'L'))))
def initial(c='c',l='ell'):
    fields={k:const(INTS,'0') if k=='regs' else 'false' if t==BOOLS else '0' for k,t in ARCH.items()}
    return A(*(E(row(k,c),v) for k,v in fields.items()),E(row('size',c),'0'),E(mem(l),'0'))

def step(instruction='stutter',publish=False,pub_slot='ref_pub_slot',load_slot='ref_load_slot',
         actor='u',observed='c',line='ell',position='ref_pos'):
    """Pointwise reference guard/effects and architectural event operands.

    Quantify observed core, line, and live post-buffer position universally.
    Outside valid domains and outside the live queue prefix is irrelevant.
    Guard has no observational index; all effects together specify the
    map/sequence update. The caller chooses a publication/forwarding slot.
    """
    assert instruction in INSTRUCTIONS
    assert not publish or instruction in ('stutter',*LOCAL)
    o=operands(actor); a=o['address']; op=o['op']; oldsize=row('size',actor)
    guards=[]; update={}; events={}; append=False; write=None
    if publish:
        guards.extend((domain(actor,'N'),publication_guard(pub_slot,actor)))
        paddr=cell('addresses',pub_slot,actor); pval=cell('values',pub_slot,actor)
        write=(paddr,pval); update['size']=sub(oldsize,'1')
        events.update(pub_addr=paddr,pub_value=pval)
    if instruction!='stutter':
        guards.extend((domain(actor,'N'),N(row('halted',actor))))
        if instruction=='trap':
            guards.append(O(N(legal(actor)),E(op,'7')))
            update.update(pc=at('trap_vector',actor),epc=row('pc',actor),
                cause=fault_code(actor),intrap='true',traps=add(row('traps',actor),'1'))
        else:
            code={'load_buffer':1,'load_memory':1,'store':2,'cas':3,'fence':4,
                  'alu':5,'branch':6,'halt':8,'eret':9}[instruction]
            guards.extend((legal(actor),E(op,str(code))))
            update.update(pc=add(row('pc',actor),'1'),retired=add(row('retired',actor),'1'))
            if instruction in ('load_buffer','load_memory'):
                guards.append(youngest(load_slot,a,actor) if instruction=='load_buffer' else no_match(a,actor))
                value=cell('values',load_slot,actor) if instruction=='load_buffer' else mem(a)
                update['regs']=put(row('regs',actor),o['rd'],value)
                events.update(address=a,result=value)
            elif instruction=='store':
                guards.append(f'(< {oldsize} Q)')
                append=True; update['size']=add(oldsize,'1')
                events.update(address=a,data=o['data'])
            elif instruction=='cas':
                guards.append(E(oldsize,'0'))
                result=mem(a); success=E(result,o['data'])
                update.update(regs=put(row('regs',actor),o['rd'],result),flag=success)
                # A failed CAS leaves memory unchanged. An equal-value
                # successful CAS is still an observable atomic event.
                write=(a,J(success,o['replacement'],result))
                events.update(address=a,expected=o['data'],replacement=o['replacement'],
                    result=result,success=success)
            elif instruction=='fence':guards.append(E(oldsize,'0'))
            elif instruction=='alu':
                value=add(add(reg(dec('ra',actor),actor),reg(dec('rb',actor),actor)),o['imm'])
                update['regs']=put(row('regs',actor),o['rd'],value)
            elif instruction=='branch':
                update['pc']=J(E(reg(dec('ra',actor),actor),'0'),o['imm'],add(row('pc',actor),'1'))
            elif instruction=='halt':update['halted']='true'
            elif instruction=='eret':
                update.update(pc=add(row('epc',actor),'1'),intrap='false')
    def effect(k):
        before=row(k,observed)
        return E(row(k,observed,True),J(E(observed,actor),update[k],before) if k in update else before)
    def entry(k,value):
        before=cell(k,position,observed); after=before
        if publish:
            after=J(A(E(observed,actor),f'(>= {position} {pub_slot})'),
                    cell(k,add(position,'1'),observed),before)
        elif append:after=J(A(E(observed,actor),E(position,oldsize)),value,before)
        return I(live(position,observed,True),E(cell(k,position,observed,True),after))
    memnext=mem(line) if write is None else J(E(line,write[0]),write[1],mem(line))
    obligations={'guard':A(*guards),'architectural_state':A(*(effect(k) for k in ARCH)),
        'size':effect('size'),'address_sequence':entry('addresses',a),
        'value_sequence':entry('values',o['data']),'memory':E(mem(line,True),memnext)}
    return obligations,events

def declarations(suffix=''):
    return '\n'.join(f'(declare-const {state_name(k)+suffix} {t})' for k,t in FIELDS.items())
