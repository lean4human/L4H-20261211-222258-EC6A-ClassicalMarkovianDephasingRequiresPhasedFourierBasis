import DephasingHistory

open scoped BigOperators

namespace DephasingHistory

variable {ι : Type} [Fintype ι]

theorem ordered_remove {s t : ℝ} {before after : List ℝ}
    (h : ordered s (before ++ [t] ++ after)) : ordered s (before ++ after) := by
  have hsub := (List.sublist_cons_self t after).append_left before
  simp only [List.append_assoc, List.singleton_append] at h
  exact h.sublist (hsub.cons_cons s)

private theorem continuation_remove (K : ℝ → ℝ → ι → ι → ℝ)
    (hrow : ∀ t s x, ∑ y, K t s x y = 1)
    (hcompose : ∀ r s t x z, ∑ y, K s r x y * K t s y z = K t r x z)
    (before after : List (ℝ × ι)) (time s : ℝ) (x : ι) :
    (∑ y, continuation K s x (before ++ [(time, y)] ++ after)) =
      continuation K s x (before ++ after) := by
  induction before generalizing s x with
  | nil =>
    cases after with
    | nil => simpa [continuation] using hrow time s x
    | cons event tail =>
      obtain ⟨t, z⟩ := event
      simp only [List.nil_append, List.singleton_append, continuation, ← mul_assoc,
        ← Finset.sum_mul, hcompose]
  | cons event tail ih =>
    obtain ⟨t, z⟩ := event
    simp only [List.cons_append, continuation, ← Finset.mul_sum, ih]

/-- Deleting an event from a history has the same effect as summing
over its possible outcomes when the transition law composes. -/
theorem historyChain_remove (p : ι → ℝ) (K : ℝ → ℝ → ι → ι → ℝ)
    (hp : ∑ x, p x = 1)
    (hrow : ∀ t s x, ∑ y, K t s x y = 1)
    (hstationary : ∀ t s y, ∑ x, p x * K t s x y = p y)
    (hcompose : ∀ r s t x z, ∑ y, K s r x y * K t s y z = K t r x z)
    (before after : List (ℝ × ι)) (time : ℝ) :
    (∑ y, historyChain p K (before ++ [(time, y)] ++ after)) =
      historyChain p K (before ++ after) := by
  cases before with
  | nil =>
    cases after with
    | nil => simpa [historyChain, continuation] using hp
    | cons event tail =>
      obtain ⟨t, z⟩ := event
      simp only [List.nil_append, List.singleton_append, historyChain, continuation,
        ← mul_assoc, ← Finset.sum_mul, hstationary]
  | cons event tail =>
    obtain ⟨s, x⟩ := event
    simp only [List.cons_append, historyChain, ← Finset.mul_sum,
      continuation_remove K hrow hcompose]

end DephasingHistory
