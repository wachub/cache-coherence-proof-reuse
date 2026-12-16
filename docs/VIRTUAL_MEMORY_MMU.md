# Virtual memory, MMU, TLB and protection — first executable layer

## Verified status (2026-12-16)

The full regression passed in [CI 49738873868](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49738873868), tested commit `786058fb3f12d99e80ef616715ea86348744c8c6`, VM source blob `961552972e0ca79ef4ec0bd6881eaddf21b983b0`, Z3 4.13.3.0. All 210 new expected SMT results passed, including the initialized walk/hit-denial and supervisor-page denial traces. The combined CI contains 3,031 solver checks (2,821 prior + 210 new) and 27 previously derived TBE induction conclusions. [Exact query/output archive](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49738873868/artifacts/16970553971).

The first CI attempt (49738489865) failed due to CLI parser shadowing the VPN helper. The subsequent attempt (49738687571) failed during trace parsing because textual substitution replaced a bound backend lambda index. The fixes were 96cc20f17bdf and 786058fb3f12 respectively; the final run executed all queries. The latter is another concrete example of why capture-avoiding term generation is needed. These failures were verifier errors, not established protocol counterexamples. The final result does not certify dynamic mappings, shootdown, full scheduled choice coverage/temporal lifting or integration with the ROB/capacity and multi-TBE targets.

## Scope and architectural choices

This layer answers virtual Read, Write, CAS and instruction-fetch (execute-permission read) requests. It is an executable symbolic wrapper over the actual physical MESI/MOESI and TSO/PSO hierarchy in tools/parameterized_weak_memory.py, not a separate idealized memory oracle. It is currently a separate frontend target: the previous mini-ISA/ROB/speculation/capacity target and independent multi-TBE target remain unchanged.

The geometry is deliberately simple and not a particular ISA: address units are abstract cache lines, four units per virtual/physical page, four entries per leaf table. Parameters N,L,D,Q,K retain their original meanings. AS is number of address spaces, VP virtual page count/address space, TL positive TLB entries/core, PT size of protected physical page-table prefix (0..PT-1). Data addresses lie in PT..L-1. Page-table roots and image are immutable input arrays. This version does not yet support OS modification of PTEs, accessed/dirty bits, TLB shootdown, byte addressing, full privilege ISA, speculative translation or concurrent page walks per core.

## Address translation and protection

For a virtual address a, vpn=floor(a/4), offset=a mod 4. Bounds require 0<=vpn<VP and a>=0. Per-ASID root base is vm_root[asid]; root PTE address is root+floor(vpn/4). The first real physical read returns the leaf-table base; a valid pointer is nonnegative with its four entries within the protected prefix. Second real read at pointer+(vpn mod 4) returns the leaf entry. A negative leaf is unmapped. Otherwise its integer encoding is 16*frame+flags, low four bits R=1,W=2,X=4,U=8. Physical frame starts at PT+4*frame; all four units must fit in physical memory. Physical address is frame base+offset.

The virtual request is captured with persistent ticket, opcode, VA, data and CAS expected value. Authorization is checked with the current ASID and privilege. User mode (0) requires U; supervisor (1) can access either class in this deliberately simplified model, still subject to R/W/X. Reads require R, writes W, CAS both, instruction fetch X (returns an abstract physical value; no instruction decode). Even supervisor virtual data accesses cannot access the reserved table prefix. Internal page walks are read-only privileged operations.

The finite direct-mapped TLB uses vpn mod TL, with explicit valid bit, ASID, VPN and leaf value. Entries can survive ASID switches because mappings are immutable; tags prevent using another address space's entry. Every hit rechecks permissions using the current privilege and opcode. Miss fills only after a valid authorized leaf read. Capacity and replacement are actual bounded indices, not an unbounded memo table.

## Actual execution state machine

| Stage | Meaning | Next |
|---:|---|---|
| 0 | No current virtual request | Capture, trusted switch/return, drain or idle |
| 1 | TLB lookup and address validation | Hit, miss or fault |
| 2 | Root PTE issue | Physical read through existing controller |
| 3 | Root PTE pending | Actual backend ask/grant/read completion; invalid pointer faults |
| 4 | Leaf PTE issue | Physical read through existing controller |
| 5 | Leaf PTE pending | Actual read completion, authorize/fill or fault |
| 6 | Authorized physical operation ready | Physical load/CAS issue or store-buffer enqueue |
| 7 | Physical load/CAS pending | Actual backend completion |
| 8 | Stable response | Acknowledge after draining any store buffer |

Directory, receiver and hierarchy actions are inherited unchanged. The actual physical CPU operation for each case is from W.CASES. Page tables are initialized as physical memory payload rows (constant across versions) and are never writable by virtual requests. Walks use W.load_issue and W.load_complete, so a miss can take ordinary coherence transactions; the returned value is not a separate oracle. The invariant connects that actual returned value to the immutable page-table image. TLB lookup and trap are local CPU steps, not memory publications.

For tractability, capture waits for a drained physical frontend, and one virtual request is handled at a time. Stores return a response when buffered; acknowledgement/new capture waits for drain. This is a conservative subset of the original ordering interface; it does not establish full weak-memory virtual trace equivalence. The existing physical backend is not replaced.

## Privilege, traps and trusted controls

The interface starts in supervisor mode, ASID 0. An external trusted control may switch ASID and privilege only when idle and drained. This is an environment authority assumption, not an unprivileged instruction that can change mode. A user request cannot supply its own privilege. Faults are latched responses with code 1 (bad virtual address/unmapped/invalid root or leaf) or 2 (permission denial); the operation has not been dispatched to data memory. Fault entry sets supervisor and saves the previous mode on first entry; nested faults retain the original saved mode. Trusted return at idle restores it. No actual instruction PC, kernel stack, interrupt model or OS implementation yet; this is precise at the virtual request interface, not a claim of full ISA exception precision. Acknowledging a fault does not itself change privilege.

## Proof goals and reproduction

Run:

    python3 tools/parameterized_virtual_memory.py --output-dir /tmp/virtual-memory --timeout-ms 10000

The verifier checks symbolic initialization, geometry, permission requirements, physical table preservation, core and TLB invariant induction for each actual wrapper variant, PTE read equality, physical access authorization, fault framing and request identity. It also emits initialized actual-coherence witnesses for a user read through both page-table levels followed by TLB-hit denied write, and for a user denied a supervisor-only page. These are concrete positive traces, not a claim of all possible executions. The separate hierarchy-weak-memory workflow checks the old architecture, independent TBE target and this extension. Consult the actual CI result and summary before reporting any checks as passed.

## Next proof and architecture work

1. Audit full scheduled choice coverage and temporal lifting, including capture/ack environmental contracts, and derive quantitative translation response bounds from actual physical reads. The existing progress theorem is not automatically a proof of the entire wrapper.
2. Dynamic page tables and address-space management: privileged page-table writes through the actual coherent data path, generation-tagged TLB, outstanding walker invalidation, ordering of PTE publication and shootdown acknowledgements, safe physical page reuse.
3. Integrate virtual addresses and protection into the existing mini-ISA and ROB, including fetch, fault PC, speculative translation and precise squash. Integrate with finite cache and multi-TBE resources via explicit applicability gates. A physical page walk must not depend on a resource held by the operation it is translating without a proved escape mechanism.
4. Parameterize byte/line/page geometry and real multi-level PTE encoding. Introduce architecture-specific privilege and memory-protection details only against an independently specified ISA.

## Research observation

The useful separation is translation authority (ASID, VPN, permissions), coherence authority (physical address and version), and architectural request identity. Two virtual aliases that map to the same physical line share the same coherence state; a TLB hit can eliminate walker traffic without changing the required authorization predicate. This suggests a reusable translation-to-physical refinement contract. Immutable mappings are only the first case; dynamic revocation and in-flight walk handling will require new progress and safety obligations. No claim of originality is made for standard address translation or TLBs.
