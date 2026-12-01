import Lean

/- Ordinary single-inflight CPU interface. Concrete SMT simulation obligations
   instantiate this reference machine; SMT validity is not replayed here. -/
namespace CacheSC

inductive Command (Addr : Type) where
  | read (address : Addr)
  | store (address : Addr) (value : Int)
  | cas (address : Addr) (expected desired : Int)
deriving DecidableEq

structure State (Core Addr : Type) where
  memory : Addr → Int
  pending : Core → Option (Command Addr)

inductive Event (Core Addr : Type) where
  | silent
  | call (core : Core) (command : Command Addr)
  | complete (core : Core) (command : Command Addr) (observed : Int) (success : Bool)

def update {Key Value : Type} [DecidableEq Key] (f : Key → Value) (k : Key) (v : Value) : Key → Value :=
  fun j => if j = k then v else f j

def MemoryOp {Addr : Type} [DecidableEq Addr]
    (before after : Addr → Int) (command : Command Addr) (observed : Int) (success : Bool) : Prop :=
  match command with
  | .read address => observed = before address ∧ after = before
  | .store address value => after = update before address value
  | .cas address expected desired =>
      observed = before address ∧ success = decide (before address = expected) ∧
      after = (if before address = expected then update before address desired else before)

def Step {Core Addr : Type} [DecidableEq Core] [DecidableEq Addr]
    (before after : State Core Addr) (event : Event Core Addr) : Prop :=
  match event with
  | .silent => after = before
  | .call c cmd => before.pending c = none ∧ after.memory = before.memory ∧
      after.pending = update before.pending c (some cmd)
  | .complete c cmd observed success => before.pending c = some cmd ∧
      after.pending = update before.pending c none ∧
      MemoryOp before.memory after.memory cmd observed success

inductive Run {Core Addr : Type} [DecidableEq Core] [DecidableEq Addr] :
    State Core Addr → List (Event Core Addr) → State Core Addr → Prop where
  | nil (state) : Run state [] state
  | cons {a b c event events} : Step a b event → Run b events c → Run a (event :: events) c

-- Calls/internal steps erase; completions retain their single global order.
inductive MemoryHistory {Core Addr : Type} [DecidableEq Addr] :
    (Addr → Int) → List (Event Core Addr) → (Addr → Int) → Prop where
  | nil (memory) : MemoryHistory memory [] memory
  | cons {a b c core command observed success events} :
      MemoryOp a b command observed success → MemoryHistory b events c →
      MemoryHistory a (.complete core command observed success :: events) c

def completions {Core Addr : Type} (events : List (Event Core Addr)) : List (Event Core Addr) :=
  events.filter fun event => match event with | .complete .. => true | _ => false

theorem run_has_sequential_memory_history {Core Addr : Type} [DecidableEq Core] [DecidableEq Addr]
    {a b : State Core Addr} {events : List (Event Core Addr)} (run : Run a events b) :
    MemoryHistory a.memory (completions events) b.memory := by
  induction run with
  | nil state => exact .nil _
  | @cons a b c event events step tail ih =>
    cases event with
    | silent =>
      have same : b = a := step
      subst b
      simpa [completions] using ih
    | call core command =>
      have same := step.2.1
      simpa [completions, same] using ih
    | complete core command observed success =>
      simpa [completions] using MemoryHistory.cons step.2.2 ih

-- Exact outstanding-call tracking at each core is checked separately from
-- sequential values. The payload is the command, including address/CAS inputs.
def pendingAfter {Core Addr : Type} [DecidableEq Core]
    (pending : Core → Option (Command Addr)) (event : Event Core Addr) :=
  match event with
  | .silent => pending
  | .call core command => update pending core (some command)
  | .complete core _ _ _ => update pending core none

def WellBracketed {Core Addr : Type} [DecidableEq Core]
    (pending : Core → Option (Command Addr)) (events : List (Event Core Addr)) : Prop :=
  match events with
  | [] => True
  | event :: rest =>
      (match event with
       | .silent => True
       | .call core _ => pending core = none
       | .complete core command _ _ => pending core = some command) ∧
      WellBracketed (pendingAfter pending event) rest

theorem run_preserves_call_order {Core Addr : Type} [DecidableEq Core] [DecidableEq Addr]
    {a b : State Core Addr} {events : List (Event Core Addr)} (run : Run a events b) :
    WellBracketed a.pending events := by
  induction run with
  | nil state => trivial
  | @cons a b c event events step tail ih =>
    cases event with
    | silent =>
      have same : b = a := step
      subst b
      exact ⟨True.intro, ih⟩
    | call core command =>
      exact ⟨step.1, by simpa [pendingAfter, step.2.2] using ih⟩
    | complete core command observed success =>
      exact ⟨step.1, by simpa [pendingAfter, step.2.1] using ih⟩

-- Generic lifting from an invariant-preserving concrete transition relation.
theorem finite_trace_refinement {Concrete Core Addr : Type} [DecidableEq Core] [DecidableEq Addr]
    (inv : Concrete → Prop) (transition : Concrete → Event Core Addr → Concrete → Prop)
    (project : Concrete → State Core Addr)
    (preserved : ∀ s event s', inv s → transition s event s' → inv s')
    (simulation : ∀ s event s', inv s → transition s event s' → Step (project s) (project s') event)
    (trace : Nat → Concrete) (events : Nat → Event Core Addr)
    (initial : inv (trace 0)) (moves : ∀ t, transition (trace t) (events t) (trace (t+1))) :
    ∀ n, Run (project (trace 0)) (List.ofFn (fun i : Fin n => events i)) (project (trace n)) := by
  have invariant : ∀ n, inv (trace n) := by
    intro n
    induction n with
    | zero => exact initial
    | succ n ih => exact preserved _ _ _ ih (moves n)
  have suffix : ∀ n t, Run (project (trace t))
      (List.ofFn (fun i : Fin n => events (t+i))) (project (trace (t+n))) := by
    intro n
    induction n with
    | zero => intro t; simpa using Run.nil (project (trace t))
    | succ n ih =>
      intro t
      have head := simulation _ _ _ (invariant t) (moves t)
      have tail := ih (t+1)
      have result := Run.cons head tail
      simpa [List.ofFn_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using result
  intro n
  simpa using suffix n 0

theorem concrete_trace_has_sc_history {Concrete Core Addr : Type} [DecidableEq Core] [DecidableEq Addr]
    (inv : Concrete → Prop) (transition : Concrete → Event Core Addr → Concrete → Prop)
    (project : Concrete → State Core Addr)
    (preserved : ∀ s event s', inv s → transition s event s' → inv s')
    (simulation : ∀ s event s', inv s → transition s event s' → Step (project s) (project s') event)
    (trace : Nat → Concrete) (events : Nat → Event Core Addr)
    (initial : inv (trace 0)) (noPending : (project (trace 0)).pending = fun _ => none)
    (moves : ∀ t, transition (trace t) (events t) (trace (t+1))) :
    ∀ n, let segment := List.ofFn (fun i : Fin n => events i)
      MemoryHistory (project (trace 0)).memory (completions segment) (project (trace n)).memory ∧
      WellBracketed (fun _ => none) segment := by
  intro n
  have run := finite_trace_refinement inv transition project preserved simulation trace events initial moves n
  exact ⟨run_has_sequential_memory_history run, by simpa [noPending] using run_preserves_call_order run⟩

theorem wrong_read_is_not_sequential (after : Nat → Int) :
    ¬ MemoryOp (fun _ : Nat => 0) after (.read 0) 1 false := by
  simp [MemoryOp]

inductive Execution {Concrete Core Addr : Type}
    (transition : Concrete → Event Core Addr → Concrete → Prop) :
    Concrete → List (Event Core Addr) → Concrete → Prop where
  | nil (state) : Execution transition state [] state
  | cons {a b c event events} : transition a event b → Execution transition b events c →
      Execution transition a (event :: events) c

-- This finite-run theorem needs no extension to an infinite execution and no
-- fairness hypothesis. Pending calls at the end are permitted.
theorem simulation_lifts_finite_run {Concrete Core Addr : Type} [DecidableEq Core] [DecidableEq Addr]
    (inv : Concrete → Prop) (transition : Concrete → Event Core Addr → Concrete → Prop)
    (project : Concrete → State Core Addr)
    (preserved : ∀ s event s', inv s → transition s event s' → inv s')
    (simulation : ∀ s event s', inv s → transition s event s' → Step (project s) (project s') event)
    {a b : Concrete} {events : List (Event Core Addr)} (execution : Execution transition a events b)
    (initial : inv a) : Run (project a) events (project b) := by
  induction execution with
  | nil state => exact .nil _
  | @cons a b c event events step tail ih =>
    exact .cons (simulation _ _ _ initial step) (ih (preserved _ _ _ initial step))

theorem every_finite_execution_has_sc_history {Concrete Core Addr : Type} [DecidableEq Core] [DecidableEq Addr]
    (inv : Concrete → Prop) (transition : Concrete → Event Core Addr → Concrete → Prop)
    (project : Concrete → State Core Addr)
    (preserved : ∀ s event s', inv s → transition s event s' → inv s')
    (simulation : ∀ s event s', inv s → transition s event s' → Step (project s) (project s') event)
    {a b : Concrete} {events : List (Event Core Addr)} (execution : Execution transition a events b)
    (initial : inv a) (noPending : (project a).pending = fun _ => none) :
    MemoryHistory (project a).memory (completions events) (project b).memory ∧
    WellBracketed (fun _ => none) events := by
  have run := simulation_lifts_finite_run inv transition project preserved simulation execution initial
  exact ⟨run_has_sequential_memory_history run, by simpa [noPending] using run_preserves_call_order run⟩

#print axioms run_has_sequential_memory_history
#print axioms run_preserves_call_order
#print axioms finite_trace_refinement
#print axioms concrete_trace_has_sc_history
#print axioms wrong_read_is_not_sequential
#print axioms simulation_lifts_finite_run
#print axioms every_finite_execution_has_sc_history
end CacheSC
