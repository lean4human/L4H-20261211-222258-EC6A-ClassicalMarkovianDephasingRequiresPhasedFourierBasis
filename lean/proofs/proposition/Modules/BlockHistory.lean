import BlockMeasurement
import DephasingChainConsistency

open scoped BigOperators Matrix

namespace DephasingBlock

noncomputable def blockTransition (t s : ℝ) : Fin 3 → Fin 3 → ℝ :=
  transition (t - s)

private theorem blockTransition_compose (r s t : ℝ) (x z : Fin 3) :
    ∑ y, blockTransition s r x y * blockTransition t s y z = blockTransition t r x z := by
  change (transition (s - r) * transition (t - s)) x z = transition (t - r) x z
  rw [transition_mul, show (s - r) + (t - s) = t - r by ring]

private theorem continuation_congr_ordered
    (K L : ℝ → ℝ → Fin 3 → Fin 3 → ℝ) (hK : ∀ t s, 0 ≤ s → s ≤ t → K t s = L t s)
    (s : ℝ) (x : Fin 3) (history : List (ℝ × Fin 3)) (hs : 0 ≤ s)
    (h : DephasingHistory.ordered s (history.map Prod.fst)) :
    DephasingHistory.continuation K s x history =
      DephasingHistory.continuation L s x history := by
  induction history generalizing s x with
  | nil => rfl
  | cons event tail ih =>
    obtain ⟨t, y⟩ := event
    obtain ⟨hst, htail⟩ := DephasingHistory.ordered_cons.mp h
    rw [DephasingHistory.continuation, DephasingHistory.continuation, hK t s hs hst, ih t y (hs.trans hst) htail]

variable {Bath : Type} [NormedAddCommGroup Bath] [InnerProductSpace ℂ Bath]
variable (v : Bath) (U : DephasingHistory.Evolution (Fin 3) Bath)

theorem exact_history
    (hv : ‖v‖ = 1) (hm : DephasingHistory.markovian v U 0)
    (hK : ∀ t s, 0 ≤ s → s ≤ t → ∀ j l, DephasingHistory.pairKernel v U t s j l =
      (Real.exp (-((rate j - rate l) ^ 2 * (t - s))) : ℂ))
    (history : List (ℝ × Fin 3)) (h : DephasingHistory.ordered 0 (history.map Prod.fst)) :
    DephasingHistory.probability v U weights measurement 0 history =
      DephasingHistory.historyChain initialLaw blockTransition history := by
  rw [DephasingHistory.probability_eq_chain v U weights measurement 0 history hv weights_sum hm h,
    exact_initialLaw]
  cases history with
  | nil => rfl
  | cons event tail =>
    obtain ⟨t, x⟩ := event
    obtain ⟨ht, htail⟩ := DephasingHistory.ordered_cons.mp h
    simp only [DephasingHistory.historyChain]
    rw [continuation_congr_ordered _ blockTransition
      (fun t s hs hst => exact_transition v U t s (hK t s hs hst)) t x tail ht htail]

theorem exact_classical
    (hv : ‖v‖ = 1) (hm : DephasingHistory.markovian v U 0)
    (hK : ∀ t s, 0 ≤ s → s ≤ t → ∀ j l, DephasingHistory.pairKernel v U t s j l =
      (Real.exp (-((rate j - rate l) ^ 2 * (t - s))) : ℂ))
    (before after : List (ℝ × Fin 3)) (time : ℝ)
    (h : DephasingHistory.ordered 0 (before.map Prod.fst ++ [time] ++ after.map Prod.fst)) :
    (∑ outcome, DephasingHistory.probability v U weights measurement 0
      (before ++ [(time, outcome)] ++ after)) =
        DephasingHistory.probability v U weights measurement 0 (before ++ after) := by
  rw [exact_history v U hv hm hK _ (by
    simpa only [List.map_append] using DephasingHistory.ordered_remove h)]
  have hins (x : Fin 3) := exact_history v U hv hm hK (before ++ [(time, x)] ++ after)
    (by simpa using h)
  simp_rw [hins]
  exact DephasingHistory.historyChain_remove initialLaw blockTransition initialLaw_sum
    (fun t s => transition_row_sum (t - s)) (fun t s => initial_stationary (t - s))
    blockTransition_compose before after time

theorem exact_timeDependent
    (hv : ‖v‖ = 1) (hm : DephasingHistory.markovian v U 0)
    (hK : ∀ t s, 0 ≤ s → s ≤ t → ∀ j l, DephasingHistory.pairKernel v U t s j l =
      (Real.exp (-((rate j - rate l) ^ 2 * (t - s))) : ℂ)) :
    ∃ first second : List (ℝ × Fin 3),
      DephasingHistory.ordered 0 (first.map Prod.fst) ∧
      DephasingHistory.ordered 0 (second.map Prod.fst) ∧
      first.map Prod.snd = second.map Prod.snd ∧
      DephasingHistory.probability v U weights measurement 0 first ≠
        DephasingHistory.probability v U weights measurement 0 second := by
  let first : List (ℝ × Fin 3) := [(0, 0), (0, 0)]
  let second : List (ℝ × Fin 3) := [(0, 0), (1, 0)]
  have hfirst : DephasingHistory.ordered 0 (first.map Prod.fst) := by
    simp [first, DephasingHistory.ordered]
  have hsecond : DephasingHistory.ordered 0 (second.map Prod.fst) := by
    norm_num [second, DephasingHistory.ordered]
  refine ⟨first, second, hfirst, hsecond, rfl, ?_⟩
  rw [exact_history v U hv hm hK _ hfirst, exact_history v U hv hm hK _ hsecond]
  simpa [first, second, DephasingHistory.historyChain, DephasingHistory.continuation,
    blockTransition] using transition_time_dependent

end DephasingBlock
