import Lean

/- General conditional starvation freedom on infinite traces.
   No finite-state abstraction, bounded execution horizon, or protocol axiom.
   Concrete implementations must discharge the explicit premises below. -/
namespace CacheStarvation

def EventuallyFrom (p : Nat → Prop) (t : Nat) : Prop := ∃ u, t ≤ u ∧ p u
def InfOften (p : Nat → Prop) : Prop := ∀ t, EventuallyFrom p t
def WeakFair (enabled fired : Nat → Prop) : Prop :=
  (∃ t, ∀ u, t ≤ u → enabled u) → InfOften fired
def StrongFair (enabled fired : Nat → Prop) : Prop := InfOften enabled → InfOften fired

theorem nonincreasing_between (rank : Nat → Nat) (t u : Nat) (htu : t ≤ u)
    (step : ∀ v, t ≤ v → rank (v + 1) ≤ rank v) : rank u ≤ rank t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.le_trans (step (t + d) (by omega)) (ih (by omega))
    simpa [Nat.add_assoc] using h

theorem ranked_eventually_leaves
    (pending enabled fired : Nat → Prop) (rank : Nat → Nat)
    (available : ∀ t, pending t → enabled t)
    (nonincrease : ∀ t, pending t → pending (t+1) → rank (t+1) ≤ rank t)
    (decrease : ∀ t, pending t → pending (t+1) → fired t → rank (t+1) < rank t)
    (fair : WeakFair enabled fired) :
    ∀ t, pending t → EventuallyFrom (fun u => ¬ pending u) t := by
  classical
  have inductionClaim : ∀ r, ∀ t, rank t = r → pending t →
      EventuallyFrom (fun u => ¬ pending u) t := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro t hrt hp
      apply Classical.byContradiction
      intro never
      have forever : ∀ u, t ≤ u → pending u := by
        intro u hu
        apply Classical.byContradiction
        intro notPending
        exact never ⟨u, hu, notPending⟩
      have enabledForever : ∃ v, ∀ u, v ≤ u → enabled u :=
        ⟨t, fun u hu => available u (forever u hu)⟩
      obtain ⟨u, hu, hf⟩ := fair enabledForever t
      have leRank : rank u ≤ rank t := nonincreasing_between rank t u hu
        (fun v hv => nonincrease v (forever v hv) (forever (v+1) (by omega)))
      have small : rank (u+1) < r := by
        have dec := decrease u (forever u hu) (forever (u+1) (by omega)) hf
        omega
      obtain ⟨v, hv, hn⟩ := ih (rank (u+1)) small (u+1) rfl (forever (u+1) (by omega))
      exact never ⟨v, by omega, hn⟩
  intro t hp
  exact inductionClaim (rank t) t rfl hp

theorem pending_eventually_granted
    (pending enabled fired grant : Nat → Prop) (rank : Nat → Nat)
    (available : ∀ t, pending t → enabled t)
    (nonincrease : ∀ t, pending t → pending (t+1) → rank (t+1) ≤ rank t)
    (decrease : ∀ t, pending t → pending (t+1) → fired t → rank (t+1) < rank t)
    (persists : ∀ t, pending t → ¬ grant t → pending (t+1))
    (fair : WeakFair enabled fired) :
    ∀ t, pending t → EventuallyFrom (fun u => pending u ∧ grant u) t := by
  classical
  intro t hp
  apply Classical.byContradiction
  intro never
  have stays : ∀ d, pending (t+d) := by
    intro d
    induction d with
    | zero => simpa using hp
    | succ d ih =>
      have noGrant : ¬ grant (t+d) := fun hg => never ⟨t+d, by omega, ih, hg⟩
      simpa [Nat.add_assoc] using persists (t+d) ih noGrant
  obtain ⟨u, hu, hn⟩ := ranked_eventually_leaves pending enabled fired rank
    available nonincrease decrease fair t hp
  have h := stays (u-t)
  have heq : t + (u-t) = u := by omega
  exact hn (heq ▸ h)

theorem issued_eventually_completes
    (busy pending askEnabled askFired completeEnabled completeFired : Nat → Prop)
    (opportunity : ∀ t, busy t → pending t → EventuallyFrom completeEnabled t)
    (available : ∀ t, busy t → ¬ pending t → askEnabled t ∨ completeEnabled t)
    (askPending : ∀ t, busy t → askFired t → pending (t+1))
    (completed : ∀ t, completeFired t → ¬ busy (t+1))
    (askFair : WeakFair askEnabled askFired)
    (completeFair : StrongFair completeEnabled completeFired) :
    ∀ t, busy t → EventuallyFrom (fun u => ¬ busy u) t := by
  classical
  intro t _
  apply Classical.byContradiction
  intro never
  have forever : ∀ u, t ≤ u → busy u := by
    intro u hu
    apply Classical.byContradiction
    intro hn
    exact never ⟨u, hu, hn⟩
  have infinitelyEnabled : InfOften completeEnabled := by
    intro cut
    apply Classical.byContradiction
    intro noOpportunity
    let start := max cut t
    have noPending : ∀ u, start ≤ u → ¬ pending u := by
      intro u hu hp
      obtain ⟨v, hv, he⟩ := opportunity u (forever u (by dsimp [start] at hu; omega)) hp
      exact noOpportunity ⟨v, by dsimp [start] at hu; omega, he⟩
    have askForever : ∃ v, ∀ u, v ≤ u → askEnabled u := by
      refine ⟨start, ?_⟩
      intro u hu
      rcases available u (forever u (by dsimp [start] at hu; omega)) (noPending u hu) with ha | hc
      · exact ha
      · exact False.elim (noOpportunity ⟨u, by dsimp [start] at hu; omega, hc⟩)
    obtain ⟨u, hu, hf⟩ := askFair askForever start
    have hp := askPending u (forever u (by dsimp [start] at hu; omega)) hf
    obtain ⟨v, hv, he⟩ := opportunity (u+1) (forever (u+1) (by dsimp [start] at hu; omega)) hp
    exact noOpportunity ⟨v, by dsimp [start] at hu; omega, he⟩
  obtain ⟨u, hu, hf⟩ := completeFair infinitelyEnabled t
  exact never ⟨u+1, by omega, completed u hf⟩

theorem completion_eventually_fires
    (busy completeFired : Nat → Prop)
    (eventuallyLeaves : ∀ t, busy t → EventuallyFrom (fun u => ¬ busy u) t)
    (persists : ∀ t, busy t → ¬ completeFired t → busy (t+1)) :
    ∀ t, busy t → EventuallyFrom (fun u => busy u ∧ completeFired u) t := by
  classical
  intro t hp
  apply Classical.byContradiction
  intro never
  have stays : ∀ d, busy (t+d) := by
    intro d
    induction d with
    | zero => simpa using hp
    | succ d ih =>
      have noCompletion : ¬ completeFired (t+d) := fun hc => never ⟨t+d, by omega, ih, hc⟩
      simpa [Nat.add_assoc] using persists (t+d) ih noCompletion
  obtain ⟨u, hu, hn⟩ := eventuallyLeaves t hp
  have h := stays (u-t)
  have heq : t + (u-t) = u := by omega
  exact hn (heq ▸ h)

theorem cache_starvation_free
    {Core Line : Type}
    (busy : Core → Nat → Prop) (pending : Core → Line → Nat → Prop)
    (rank : Core → Line → Nat → Nat)
    (internalEnabled internalFired : Line → Nat → Prop)
    (grant : Core → Line → Nat → Prop)
    (askEnabled askFired completeEnabled completeFired : Core → Nat → Prop)
    (available : ∀ c l t, pending c l t → internalEnabled l t)
    (nonincrease : ∀ c l t, pending c l t → pending c l (t+1) → rank c l (t+1) ≤ rank c l t)
    (decrease : ∀ c l t, pending c l t → pending c l (t+1) → internalFired l t → rank c l (t+1) < rank c l t)
    (persists : ∀ c l t, pending c l t → ¬ grant c l t → pending c l (t+1))
    (grantOpportunity : ∀ c l t, pending c l t → grant c l t → completeEnabled c (t+1))
    (frontendAvailable : ∀ c t, busy c t → ¬ (∃ l, pending c l t) → askEnabled c t ∨ completeEnabled c t)
    (askPending : ∀ c t, busy c t → askFired c t → ∃ l, pending c l (t+1))
    (completed : ∀ c t, completeFired c t → ¬ busy c (t+1))
    (busyPersists : ∀ c t, busy c t → ¬ completeFired c t → busy c (t+1))
    (internalFair : ∀ l, WeakFair (internalEnabled l) (internalFired l))
    (askFair : ∀ c, WeakFair (askEnabled c) (askFired c))
    (completeFair : ∀ c, StrongFair (completeEnabled c) (completeFired c)) :
    ∀ c t, busy c t → EventuallyFrom (fun u => busy c u ∧ completeFired c u) t := by
  intro c
  apply completion_eventually_fires (busy c) (completeFired c) ?_ (busyPersists c)
  apply issued_eventually_completes (busy c) (fun t => ∃ l, pending c l t)
    (askEnabled c) (askFired c) (completeEnabled c) (completeFired c)
  · intro t _ hp
    obtain ⟨l, hl⟩ := hp
    obtain ⟨u, hu, hp, hg⟩ := pending_eventually_granted (pending c l) (internalEnabled l)
      (internalFired l) (grant c l) (rank c l) (available c l) (nonincrease c l)
      (decrease c l) (persists c l) (internalFair l) t hl
    exact ⟨u+1, by omega, grantOpportunity c l u hp hg⟩
  · exact frontendAvailable c
  · exact askPending c
  · exact completed c
  · exact askFair c
  · exact completeFair c

theorem first_occurrence (event : Nat → Prop) (start : Nat) :
    ∀ n, event (start+n) → ∃ d, d ≤ n ∧ event (start+d) ∧ ∀ j, j < d → ¬ event (start+j) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases earlier : ∃ j, j < n ∧ event (start+j)
    · obtain ⟨j, hj, he⟩ := earlier
      obtain ⟨d, hd, hf, first⟩ := ih j hj he
      exact ⟨d, by omega, hf, first⟩
    · exact ⟨n, by omega, hn, fun j hj he => earlier ⟨j, hj, he⟩⟩

theorem first_request_completion
    (busy completeFired : Nat → Prop)
    (eventual : ∀ t, busy t → EventuallyFrom (fun u => busy u ∧ completeFired u) t)
    (persists : ∀ t, busy t → ¬ completeFired t → busy (t+1)) :
    ∀ t, busy t → ∃ u, t ≤ u ∧ completeFired u ∧ ∀ v, t ≤ v → v ≤ u → busy v := by
  intro t hp
  obtain ⟨u, hu, _, hf⟩ := eventual t hp
  have heq : t + (u-t) = u := by omega
  have hf' : completeFired (t+(u-t)) := heq.symm ▸ hf
  obtain ⟨d, _, fired, first⟩ := first_occurrence completeFired t (u-t) hf'
  have stays : ∀ j, j ≤ d → busy (t+j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hp
    | succ j ih =>
      intro hj
      have h := persists (t+j) (ih (by omega)) (first j (by omega))
      simpa [Nat.add_assoc] using h
  refine ⟨t+d, by omega, fired, ?_⟩
  intro v hv hd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hv
  exact stays j (by omega)

#print axioms cache_starvation_free
#print axioms first_request_completion
end CacheStarvation
