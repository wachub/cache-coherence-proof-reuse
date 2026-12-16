import Lean

/- Quantitative progress on arbitrary infinite traces.
   No protocol-specific axiom. Coverage, rank descent and response identity
   are explicit hypotheses. Bounds count transitions, not physical cycles. -/
namespace CacheRigour

def ResponseWithin (response : Nat → Prop) (start budget : Nat) : Prop :=
  ∃ k, k < budget ∧ response (start + k)

-- Preservation of an arbitrary predicate across an interval.
theorem interval_preserved (P : Nat → Prop) (lo hi : Nat)
    (hle : lo ≤ hi) (first : P lo)
    (step : ∀ i, lo ≤ i → i < hi → P i → P (i+1)) : P hi := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have run : ∀ j, j ≤ d → P (lo+j) := by
    intro j
    induction j with
    | zero => intro _; simpa using first
    | succ j ih =>
      intro hj
      have h := step (lo+j) (by omega) (by omega) (ih (by omega))
      simpa [Nat.add_assoc] using h
  exact run d (by omega)

theorem rank_nonincrease_interval (rank : Nat → Nat) (lo hi : Nat)
    (hle : lo ≤ hi)
    (step : ∀ i, lo ≤ i → i < hi → rank (i+1) ≤ rank i) :
    rank hi ≤ rank lo := by
  exact interval_preserved (fun i => rank i ≤ rank lo) lo hi hle
    (Nat.le_refl _) (fun i h1 h2 h => Nat.le_trans (step i h1 h2) h)

-- A complete coverage window cannot preserve rank if a request persists.
-- Does not require finite Actor as a type: finite coverage is an explicit
-- premise, which is impossible for infinitely many distinct required actors.
theorem window_strict_descent {Actor : Type}
    (rank : Nat → Nat) (need : Nat → Actor → Prop) (chosen : Nat → Actor)
    (lo hi : Nat) (hle : lo ≤ hi)
    (nonincrease : ∀ i, lo ≤ i → i < hi → rank (i+1) ≤ rank i)
    (noNew : ∀ i a, lo ≤ i → i < hi → rank (i+1) = rank i →
      need (i+1) a → need i a)
    (discharge : ∀ i, lo ≤ i → i < hi → rank (i+1) = rank i →
      ¬ need (i+1) (chosen i))
    (coverage : ∀ a, ∃ i, lo ≤ i ∧ i < hi ∧ chosen i = a)
    (nonempty : ∃ a, need hi a) : rank hi < rank lo := by
  have le := rank_nonincrease_interval rank lo hi hle nonincrease
  apply Classical.byContradiction
  intro hn
  have equal : rank hi = rank lo := by omega
  have flat : ∀ i, lo ≤ i → i ≤ hi → rank i = rank lo := by
    intro i h1 h2
    have a := rank_nonincrease_interval rank lo i h1
      (fun j hj1 hj2 => nonincrease j hj1 (by omega))
    have b := rank_nonincrease_interval rank i hi h2
      (fun j hj1 hj2 => nonincrease j (by omega) hj2)
    omega
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨i, h1, h2, hchoose⟩ := coverage a
  have eqstep : rank (i+1) = rank i := by
    rw [flat (i+1) (by omega) (by omega), flat i h1 (by omega)]
  have gone : ¬ need (i+1) a := by
    rw [← hchoose]
    exact discharge i h1 h2 eqstep
  have absent := interval_preserved (fun j => ¬ need j a) (i+1) hi
    (by omega) gone (by
      intro j hj hj' hnot hneed
      have heq : rank (j+1) = rank j := by
        rw [flat (j+1) (by omega) (by omega), flat j (by omega) (by omega)]
      exact hnot (noNew j a (by omega) hj' heq hneed))
  exact absent ha

-- Explicit response persistence prevents "proof by dropping a request".
-- Windows are aligned at t + j*w, and require coverage only while no
-- response occurs. A response is a transition event at index t+k.
theorem bounded_response {Actor : Type}
    (pending response : Nat → Prop) (rank : Nat → Nat)
    (need : Nat → Actor → Prop) (chosen : Nat → Actor)
    (t w B : Nat) (positive : 0 < w)
    (start : pending t) (ceiling : rank t ≤ B)
    (persists : ∀ i, pending i → ¬ response i → pending (i+1))
    (nonincrease : ∀ i, pending i → pending (i+1) → rank (i+1) ≤ rank i)
    (noNew : ∀ i a, pending i → pending (i+1) → rank (i+1) = rank i →
      need (i+1) a → need i a)
    (discharge : ∀ i, pending i → pending (i+1) → rank (i+1) = rank i →
      ¬ need (i+1) (chosen i))
    (nonempty : ∀ i, pending i → ∃ a, need i a)
    (coverage : ∀ j a, ∃ i, t+j*w ≤ i ∧ i < t+(j+1)*w ∧ chosen i = a) :
    ResponseWithin response t ((B+1)*w) := by
  classical
  apply Classical.byContradiction
  intro never
  have noEvent : ∀ i, t ≤ i → i < t+(B+1)*w → ¬ response i := by
    intro i h1 h2 hresp
    apply never
    refine ⟨i-t, by omega, ?_⟩
    have e : t+(i-t) = i := by omega
    rw [e]
    exact hresp
  have active : ∀ i, t ≤ i → i ≤ t+(B+1)*w → pending i := by
    intro i h1 h2
    exact interval_preserved pending t i h1 start
      (fun j hj hj' hp => persists j hp (noEvent j hj (by omega)))
  have budget : ∀ j, j ≤ B+1 → rank (t+j*w)+j ≤ B := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using ceiling
    | succ j ih =>
      intro hj
      have hmul : (j+1)*w ≤ (B+1)*w := Nat.mul_le_mul_right w hj
      have advance : (j+1)*w = j*w+w := by rw [Nat.add_mul, Nat.one_mul]
      have order : t+j*w ≤ t+(j+1)*w := by omega
      have endPending := active (t+(j+1)*w) (by omega) (by omega)
      have dec := window_strict_descent rank need chosen (t+j*w) (t+(j+1)*w) order
        (fun i h1 h2 => nonincrease i (active i (by omega) (by omega))
          (active (i+1) (by omega) (by omega)))
        (fun i a h1 h2 heq => noNew i a (active i (by omega) (by omega))
          (active (i+1) (by omega) (by omega)) heq)
        (fun i h1 h2 heq => discharge i (active i (by omega) (by omega))
          (active (i+1) (by omega) (by omega)) heq)
        (coverage j) (nonempty _ endPending)
      have prev := ih (by omega)
      omega
  have impossible := budget (B+1) (by omega)
  omega

-- Sequential response contracts compose with precisely defined endpoints.
-- If handoff is an event on tick k, the second stage begins at k+1.
theorem compose_response (handoff done : Nat → Prop) (t A B : Nat)
    (first : ResponseWithin handoff t A)
    (second : ∀ i, t ≤ i → handoff i → ResponseWithin done (i+1) B) :
    ResponseWithin done t (A+B) := by
  obtain ⟨k, hk, event⟩ := first
  obtain ⟨j, hj, finish⟩ := second (t+k) (by omega) event
  refine ⟨k+1+j, by omega, ?_⟩
  simpa [Nat.add_assoc] using finish

-- Pointwise induction: an actual update projects to a legal local step
-- at its selected index, and all other local projections are framed.
theorem indexed_invariant {Global Local Index : Type}
    (inv : Local → Prop) (project : Global → Index → Local)
    (localStep : Local → Local → Prop)
    (preserved : ∀ s s', inv s → localStep s s' → inv s')
    (before after : Global) (selected : Index)
    (old : ∀ i, inv (project before i))
    (same : localStep (project before selected) (project after selected))
    (frame : ∀ i, i ≠ selected → project after i = project before i) :
    ∀ i, inv (project after i) := by
  classical
  intro i
  by_cases h : i = selected
  · subst i
    exact preserved _ _ (old selected) same
  · rw [frame i h]
    exact old i

-- Forward simulation on the entire infinite trace, including actor
-- identity. Stuttering must be an explicitly permitted abstract step.
theorem projected_trace {Concrete Abstract Actor : Type}
    (trace : Nat → Concrete) (actor : Nat → Actor)
    (ci : Concrete → Prop) (ai : Abstract → Prop)
    (cs : Actor → Concrete → Concrete → Prop)
    (as : Actor → Abstract → Abstract → Prop)
    (pi : Concrete → Abstract)
    (initial : ci (trace 0))
    (bridgeInit : ∀ s, ci s → ai (pi s))
    (moves : ∀ t, cs (actor t) (trace t) (trace (t+1)))
    (bridgeStep : ∀ a s s', cs a s s' → as a (pi s) (pi s')) :
    ai (pi (trace 0)) ∧
      ∀ t, as (actor t) (pi (trace t)) (pi (trace (t+1))) := by
  exact ⟨bridgeInit _ initial, fun t => bridgeStep _ _ _ (moves t)⟩

#print axioms window_strict_descent
#print axioms bounded_response
#print axioms compose_response
#print axioms indexed_invariant
#print axioms projected_trace

-- Interface for an initialized actor-labelled transition system. Each
-- request is fixed by the caller (e.g. core, line and generation/ticket).
-- All fields below must be supplied for the actual transition relation.
structure BoundedContract (State Actor : Type) where
  init : State → Prop
  inv : State → Prop
  step : Actor → State → State → Prop
  pending : State → Prop
  response : Actor → State → State → Prop
  rank : State → Nat
  need : State → Actor → Prop
  initial : ∀ s, init s → inv s
  preserved : ∀ a s s', inv s → step a s s' → inv s'
  persists : ∀ a s s', inv s → step a s s' → pending s →
    ¬ response a s s' → pending s'
  nonincrease : ∀ a s s', inv s → step a s s' → pending s → pending s' →
    rank s' ≤ rank s
  noNew : ∀ a s s' b, inv s → step a s s' → pending s → pending s' →
    rank s' = rank s → need s' b → need s b
  discharge : ∀ a s s', inv s → step a s s' → pending s → pending s' →
    rank s' = rank s → need s a → ¬ need s' a
  nonempty : ∀ s, inv s → pending s → ∃ a, need s a

theorem state_invariant {State Actor : Type}
    (m : BoundedContract State Actor) (trace : Nat → State) (actor : Nat → Actor)
    (starts : m.init (trace 0))
    (moves : ∀ i, m.step (actor i) (trace i) (trace (i+1))) :
    ∀ i, m.inv (trace i) := by
  intro i
  induction i with
  | zero => exact m.initial _ starts
  | succ i ih => exact m.preserved _ _ _ ih (moves i)

theorem state_bounded_response {State Actor : Type}
    (m : BoundedContract State Actor) (trace : Nat → State) (actor : Nat → Actor)
    (starts : m.init (trace 0))
    (moves : ∀ i, m.step (actor i) (trace i) (trace (i+1)))
    (t w B : Nat) (positive : 0 < w)
    (start : m.pending (trace t)) (ceiling : m.rank (trace t) ≤ B)
    (coverage : ∀ j a, ∃ i, t+j*w ≤ i ∧ i < t+(j+1)*w ∧ actor i = a) :
    ResponseWithin (fun i => m.response (actor i) (trace i) (trace (i+1)))
      t ((B+1)*w) := by
  have invariant := state_invariant m trace actor starts moves
  apply bounded_response (fun i => m.pending (trace i)) _
    (fun i => m.rank (trace i)) (fun i a => m.need (trace i) a)
    actor t w B positive start ceiling
  · intro i hp hr
    exact m.persists _ _ _ (invariant i) (moves i) hp hr
  · intro i hp hn
    exact m.nonincrease _ _ _ (invariant i) (moves i) hp hn
  · intro i a hp hn heq hneed
    exact m.noNew _ _ _ _ (invariant i) (moves i) hp hn heq hneed
  · intro i hp hn heq hneed
    have prior := m.noNew _ _ _ _ (invariant i) (moves i) hp hn heq hneed
    exact m.discharge _ _ _ (invariant i) (moves i) hp hn heq prior hneed
  · intro i hp
    exact m.nonempty _ (invariant i) hp
  · exact coverage

-- Transfer of the response theorem along an actual actor-labelled projection.
-- Event soundness is one-way: every abstract response must be a response
-- to the SAME concrete request. Mere projection of state is not sufficient.
theorem projected_bounded_response {Concrete Abstract Actor : Type}
    (m : BoundedContract Abstract Actor)
    (trace : Nat → Concrete) (actor : Nat → Actor)
    (ci : Concrete → Prop) (cs : Actor → Concrete → Concrete → Prop)
    (pi : Concrete → Abstract) (cr : Actor → Concrete → Concrete → Prop)
    (initial : ci (trace 0)) (moves : ∀ i, cs (actor i) (trace i) (trace (i+1)))
    (bridgeInit : ∀ s, ci s → m.init (pi s))
    (bridgeStep : ∀ a s s', cs a s s' → m.step a (pi s) (pi s'))
    (eventSound : ∀ a s s', cs a s s' → m.response a (pi s) (pi s') → cr a s s')
    (t w B : Nat) (positive : 0 < w)
    (start : m.pending (pi (trace t))) (ceiling : m.rank (pi (trace t)) ≤ B)
    (coverage : ∀ j a, ∃ i, t+j*w ≤ i ∧ i < t+(j+1)*w ∧ actor i = a) :
    ResponseWithin (fun i => cr (actor i) (trace i) (trace (i+1))) t ((B+1)*w) := by
  obtain ⟨ai, am⟩ := projected_trace trace actor ci m.init cs m.step pi initial bridgeInit moves bridgeStep
  obtain ⟨k, hk, event⟩ := state_bounded_response m (fun i => pi (trace i))
    actor ai am t w B positive start ceiling coverage
  exact ⟨k, hk, eventSound _ _ _ (moves (t+k)) event⟩

-- At a round boundary, a phase-ranked pending request with ceiling 8*N+7
-- responds within (8*N+8) coverage windows. This corollary is conditional
-- on the actual model satisfying the contract, not an SMT import.
theorem phase_rank_bound {State Actor : Type}
    (m : BoundedContract State Actor) (trace : Nat → State) (actor : Nat → Actor)
    (starts : m.init (trace 0))
    (moves : ∀ i, m.step (actor i) (trace i) (trace (i+1)))
    (N t w : Nat) (positive : 0 < w)
    (start : m.pending (trace t)) (ceiling : m.rank (trace t) ≤ 8*N+7)
    (coverage : ∀ j a, ∃ i, t+j*w ≤ i ∧ i < t+(j+1)*w ∧ actor i = a) :
    ResponseWithin (fun i => m.response (actor i) (trace i) (trace (i+1)))
      t ((8*N+8)*w) := by
  have h := state_bounded_response m trace actor starts moves t w (8*N+7)
    positive start ceiling coverage
  have eqBound : 8*N+7+1 = 8*N+8 := by omega
  rw [eqBound] at h
  exact h

-- A response-free trace with constant rank and persistent need is a
-- counterexample if selected-actor discharge is omitted.
theorem no_discharge_counterexample :
    (∀ i : Nat, (0 : Nat) ≤ 0) ∧
    (∀ i : Nat, ∃ a : Unit, (fun (_ : Nat) (_ : Unit) => True) i a) ∧
    (∀ j : Nat, ∀ a : Unit, ∃ i, j ≤ i ∧ i < j+1 ∧ () = a) ∧
    ¬ ResponseWithin (fun _ => False) 0 1 := by
  refine ⟨fun _ => Nat.le_refl _, fun _ => ⟨(), True.intro⟩, ?_, ?_⟩
  · intro j a
    cases a
    exact ⟨j, by omega, by omega, rfl⟩
  · intro h
    obtain ⟨_, _, impossible⟩ := h
    exact impossible

#print axioms state_bounded_response
#print axioms projected_bounded_response
#print axioms phase_rank_bound
#print axioms no_discharge_counterexample


-- Explicit link between a round's initially empty, accumulating visitation
-- mask and coverage. Use the last pre-reset mark, not the cleared mask.
theorem mark_implies_visited {Actor : Type}
    (mark : Nat → Actor → Prop) (actor : Nat → Actor)
    (lo hi : Nat) (order : lo ≤ hi)
    (empty : ∀ a, ¬ mark lo a)
    (step : ∀ i a, lo ≤ i → i < hi →
      mark (i+1) a → mark i a ∨ actor i = a) :
    ∀ a, mark hi a → ∃ i, lo ≤ i ∧ i < hi ∧ actor i = a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le order
  have claim : ∀ j, j ≤ d → ∀ a, mark (lo+j) a →
      ∃ i, lo ≤ i ∧ i < lo+j ∧ actor i = a := by
    intro j
    induction j with
    | zero =>
      intro _ a h
      exact False.elim (empty a (by simpa using h))
    | succ j ih =>
      intro hj a h
      have hnext : mark (lo+j+1) a := by simpa [Nat.add_assoc] using h
      rcases step (lo+j) a (by omega) (by omega) hnext with prev | chosen
      · obtain ⟨i, h1, h2, h3⟩ := ih (by omega) a prev
        exact ⟨i, h1, by omega, h3⟩
      · exact ⟨lo+j, by omega, by omega, chosen⟩
  exact claim d (by omega)

-- Start anywhere, not necessarily at a round boundary. The next boundary
-- is at b and b-t ≤ w. If no matching response occurred earlier, the same
-- request persists and has rank at most its initial bound at b.
theorem partial_window_response {State Actor : Type}
    (m : BoundedContract State Actor) (trace : Nat → State) (actor : Nat → Actor)
    (starts : m.init (trace 0))
    (moves : ∀ i, m.step (actor i) (trace i) (trace (i+1)))
    (t b w B : Nat) (positive : 0 < w) (boundary : t ≤ b) (delay : b ≤ t+w)
    (start : m.pending (trace t)) (ceiling : m.rank (trace t) ≤ B)
    (coverage : ∀ j a, ∃ i, b+j*w ≤ i ∧ i < b+(j+1)*w ∧ actor i = a) :
    ResponseWithin (fun i => m.response (actor i) (trace i) (trace (i+1)))
      t (w+(B+1)*w) := by
  classical
  let event := fun i => m.response (actor i) (trace i) (trace (i+1))
  by_cases early : ∃ i, t ≤ i ∧ i < b ∧ event i
  · obtain ⟨i, hi, hb, hr⟩ := early
    refine ⟨i-t, by omega, ?_⟩
    have e : t+(i-t) = i := by omega
    rw [e]
    exact hr
  · have invariant := state_invariant m trace actor starts moves
    have active : ∀ i, t ≤ i → i ≤ b → m.pending (trace i) := by
      intro i hti hib
      exact interval_preserved (fun j => m.pending (trace j)) t i hti start
        (fun j hj hj' hp =>
          m.persists _ _ _ (invariant j) (moves j) hp
            (fun hr => early ⟨j, hj, by omega, hr⟩))
    have cap : m.rank (trace b) ≤ B :=
      Nat.le_trans (rank_nonincrease_interval (fun i => m.rank (trace i)) t b boundary
        (fun i h1 h2 => m.nonincrease _ _ _ (invariant i) (moves i)
          (active i h1 (by omega)) (active (i+1) (by omega) (by omega)))) ceiling
    obtain ⟨j, hj, hr⟩ := state_bounded_response m trace actor starts moves
      b w B positive (active b boundary (by omega)) cap coverage
    refine ⟨b-t+j, by omega, ?_⟩
    have e : t+(b-t+j) = b+j := by omega
    rw [e]
    exact hr

#print axioms mark_implies_visited
#print axioms partial_window_response

end CacheRigour
