import Mathlib

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace ClassicalMarkovianDephasing

/-- The real space carrying interval displacements. -/
noncomputable abbrev IntervalSpace := Lp ℝ 2 (volume : Measure ℝ)

/-- The indicator of \((0,t]\), with the empty interval for negative times. -/
noncomputable def timeVector (t : ℝ) : IntervalSpace :=
  indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ)

theorem timeVector_inner (s t : ℝ) :
    ⟪timeVector s, timeVector t⟫_ℝ = max (min s t) 0 := by
  rw [timeVector, timeVector, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
    Ioc_inter_Ioc, max_self, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal']

private theorem timeVector_norm_sub_sq (t s : ℝ) :
    ‖timeVector t - timeVector s‖ ^ 2 =
      max t 0 - 2 * max (min t s) 0 + max s 0 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    timeVector_inner, timeVector_inner, timeVector_inner, min_self, min_self]

theorem continuous_timeVector : Continuous timeVector := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hdist (t : ℝ) :
      dist (timeVector t) (timeVector s) =
        Real.sqrt (max t 0 - 2 * max (min t s) 0 + max s 0) := by
    rw [dist_eq_norm, ← timeVector_norm_sub_sq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hdist]
  have hc : Continuous (fun t : ℝ => Real.sqrt (max t 0 - 2 * max (min t s) 0 + max s 0)) := by
    fun_prop
  have hs : Real.sqrt (max s 0 - 2 * max (min s s) 0 + max s 0) = 0 := by
    rw [min_self, show max s 0 - 2 * max s 0 + max s 0 = 0 by ring, Real.sqrt_zero]
  have hlim := hc.continuousAt (x := s)
  change Tendsto _ (𝓝 s) (𝓝 (Real.sqrt (max s 0 - 2 * max (min s s) 0 + max s 0))) at hlim
  rw [hs] at hlim
  exact hlim

theorem timeVector_increment_norm_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖timeVector t - timeVector s‖ ^ 2 = t - s := by
  rw [timeVector_norm_sub_sq, min_eq_right hst, max_eq_left hs, max_eq_left (hs.trans hst)]
  ring

theorem timeVector_increment_inner_zero {s t u v : ℝ}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    ⟪timeVector t - timeVector s, timeVector v - timeVector u⟫_ℝ = 0 := by
  simp only [inner_sub_left, inner_sub_right, timeVector_inner,
    min_eq_left (htu.trans huv), min_eq_left htu, min_eq_left (hst.trans (htu.trans huv)),
    min_eq_left (hst.trans htu)]
  ring

theorem timeVector_weighted_increment_norm_sq (c : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖c • (timeVector t - timeVector s)‖ ^ 2 = c ^ 2 * (t - s) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, timeVector_increment_norm_sq hs hst]

end ClassicalMarkovianDephasing
