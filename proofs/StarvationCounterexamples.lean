import Starvation

namespace CacheStarvation

theorem never_is_weakly_fair : WeakFair (fun _ => False) (fun _ => False) := by
  intro h
  obtain ⟨t, ht⟩ := h
  exact False.elim (ht t (by omega))

theorem never_is_strongly_fair : StrongFair (fun _ => False) (fun _ => False) := by
  intro h
  obtain ⟨_, _, hf⟩ := h 0
  exact False.elim hf

-- An always-pending request may stutter forever if internal fairness is absent.
theorem absent_internal_fairness_allows_starvation :
    (∀ _t : Nat, (0 : Nat) ≤ 0) ∧
    (¬ WeakFair (fun _ => True) (fun _ => False)) ∧
    (¬ EventuallyFrom (fun _ => ¬ True) 0) := by
  refine ⟨fun _ => by omega, ?_, ?_⟩
  · intro hf
    obtain ⟨_, _, hfalse⟩ := hf ⟨0, fun _ _ => True.intro⟩ 0
    exact hfalse
  · intro h
    obtain ⟨_, _, hn⟩ := h
    exact hn True.intro

-- Permission may be enabled infinitely often but never continuously.
-- Weak completion fairness then holds despite no completion ever occurring.
theorem weak_completion_fairness_is_insufficient :
    InfOften (fun t => t % 2 = 0) ∧
    WeakFair (fun t => t % 2 = 0) (fun _ => False) ∧
    (¬ InfOften (fun _ => False)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact ⟨2*t, by omega, by omega⟩
  · intro h
    obtain ⟨t, ht⟩ := h
    have odd := ht (2*t+1) (by omega)
    omega
  · intro h
    obtain ⟨_, _, hf⟩ := h 0
    exact hf

#print axioms absent_internal_fairness_allows_starvation
#print axioms weak_completion_fairness_is_insufficient
end CacheStarvation
