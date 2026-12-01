import Starvation

namespace CacheStarvation

/- State-machine adapter. These fields are local obligations, not assumed
   properties of MESI/MOESI. The Python verifier checks their concrete SMT
   instances; importing SMT validity into Lean is still outside this module. -/
structure StarvationContract (State Core Line : Type) where
  init : State → Prop
  step : State → State → Prop
  inv : State → Prop
  initial : ∀ s, init s → inv s
  preserved : ∀ s s', inv s → step s s' → inv s'
  busy : Core → State → Prop
  pending : Core → Line → State → Prop
  rank : Core → Line → State → Int
  internalEnabled : Line → State → Prop
  internalFired : Line → State → State → Prop
  grant : Core → Line → State → State → Prop
  askEnabled : Core → State → Prop
  askFired : Core → State → State → Prop
  completeEnabled : Core → State → Prop
  completeFired : Core → State → State → Prop
  available : ∀ s c l, inv s → pending c l s → internalEnabled l s
  nonnegative : ∀ s c l, inv s → pending c l s → 0 ≤ rank c l s
  nonincrease : ∀ s s' c l, inv s → step s s' → pending c l s →
    pending c l s' → rank c l s' ≤ rank c l s
  decrease : ∀ s s' c l, inv s → step s s' → pending c l s →
    pending c l s' → internalFired l s s' → rank c l s' < rank c l s
  persists : ∀ s s' c l, inv s → step s s' → pending c l s →
    ¬ grant c l s s' → pending c l s'
  grantOpportunity : ∀ s s' c l, inv s → step s s' → pending c l s →
    grant c l s s' → completeEnabled c s'
  frontendAvailable : ∀ s c, inv s → busy c s → ¬ (∃ l, pending c l s) →
    askEnabled c s ∨ completeEnabled c s
  askPending : ∀ s s' c, inv s → step s s' → busy c s → askFired c s s' →
    ∃ l, pending c l s'
  completed : ∀ s s' c, inv s → step s s' → completeFired c s s' → ¬ busy c s'
  busyPersists : ∀ s s' c, inv s → step s s' → busy c s →
    ¬ completeFired c s s' → busy c s'

theorem invariant_on_trace {State : Type} (init inv : State → Prop)
    (step : State → State → Prop)
    (initial : ∀ s, init s → inv s)
    (preserved : ∀ s s', inv s → step s s' → inv s')
    (trace : Nat → State) (starts : init (trace 0))
    (moves : ∀ t, step (trace t) (trace (t+1))) : ∀ t, inv (trace t) := by
  intro t
  induction t with
  | zero => exact initial _ starts
  | succ t ih => exact preserved _ _ ih (moves t)

theorem state_machine_starvation_free {State Core Line : Type}
    (m : StarvationContract State Core Line) (trace : Nat → State)
    (starts : m.init (trace 0)) (moves : ∀ t, m.step (trace t) (trace (t+1)))
    (internalFair : ∀ l, WeakFair (fun t => m.internalEnabled l (trace t))
      (fun t => m.internalFired l (trace t) (trace (t+1))))
    (askFair : ∀ c, WeakFair (fun t => m.askEnabled c (trace t))
      (fun t => m.askFired c (trace t) (trace (t+1))))
    (completeFair : ∀ c, StrongFair (fun t => m.completeEnabled c (trace t))
      (fun t => m.completeFired c (trace t) (trace (t+1)))) :
    ∀ c t, m.busy c (trace t) → ∃ u, t ≤ u ∧ m.completeFired c (trace u) (trace (u+1)) ∧
      ∀ v, t ≤ v → v ≤ u → m.busy c (trace v) := by
  have invariant := invariant_on_trace m.init m.inv m.step m.initial m.preserved trace starts moves
  have eventual := cache_starvation_free
    (fun c t => m.busy c (trace t)) (fun c l t => m.pending c l (trace t))
    (fun c l t => (m.rank c l (trace t)).toNat)
    (fun l t => m.internalEnabled l (trace t))
    (fun l t => m.internalFired l (trace t) (trace (t+1)))
    (fun c l t => m.grant c l (trace t) (trace (t+1)))
    (fun c t => m.askEnabled c (trace t)) (fun c t => m.askFired c (trace t) (trace (t+1)))
    (fun c t => m.completeEnabled c (trace t)) (fun c t => m.completeFired c (trace t) (trace (t+1)))
    (fun c l t => m.available _ c l (invariant t))
    (fun c l t hp hn => Int.toNat_le_toNat (m.nonincrease _ _ c l (invariant t) (moves t) hp hn))
    (by
      intro c l t hp hn hf
      have h := m.decrease _ _ c l (invariant t) (moves t) hp hn hf
      have nonneg := m.nonnegative _ c l (invariant (t+1)) hn
      dsimp
      omega)
    (fun c l t => m.persists _ _ c l (invariant t) (moves t))
    (fun c l t => m.grantOpportunity _ _ c l (invariant t) (moves t))
    (fun c t => m.frontendAvailable _ c (invariant t))
    (fun c t => m.askPending _ _ c (invariant t) (moves t))
    (fun c t => m.completed _ _ c (invariant t) (moves t))
    (fun c t => m.busyPersists _ _ c (invariant t) (moves t))
    internalFair askFair completeFair
  intro c
  exact first_request_completion _ _ (eventual c)
    (fun t => m.busyPersists _ _ c (invariant t) (moves t))

-- The same command survives throughout the busy interval, so the completion
-- above belongs to the request at its start rather than some later request.
theorem command_identity_until_completion {Command : Type}
    (busy : Nat → Prop) (command : Nat → Command) (t u : Nat)
    (active : ∀ v, t ≤ v → v ≤ u → busy v)
    (preserved : ∀ v, busy v → busy (v+1) → command (v+1) = command v) :
    ∀ v, t ≤ v → v ≤ u → command v = command t := by
  intro v htv hvu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htv
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := preserved (t+d) (active _ (by omega) (by omega))
      (active _ (by omega) (by omega))
    have prev := ih (by omega) (by omega)
    simpa [Nat.add_assoc] using h.trans prev

#print axioms state_machine_starvation_free
#print axioms command_identity_until_completion
end CacheStarvation
