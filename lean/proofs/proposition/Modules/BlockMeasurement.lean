import Mathlib
import DephasingHistory

open scoped BigOperators Matrix
open Matrix

namespace DephasingBlock

noncomputable def halfHadamard : ℝ := Real.sqrt 2 / 2

private theorem halfHadamard_sq : halfHadamard ^ 2 = 1 / 2 := by
  unfold halfHadamard
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem halfHadamard_mul : (halfHadamard : ℂ) * halfHadamard = 1 / 2 := by
  rw [← pow_two]
  have h := congrArg Complex.ofReal halfHadamard_sq
  push_cast at h
  exact h

noncomputable def measurementMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![halfHadamard, halfHadamard, 0;
    halfHadamard, -(halfHadamard : ℂ), 0;
    0, 0, 1]

noncomputable def measurement : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨measurementMatrix, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [measurementMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.ext_iff, halfHadamard_mul] <;> norm_num)⟩

noncomputable def weights : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

theorem weights_nonneg (j : Fin 3) : 0 ≤ weights j := by
  fin_cases j <;> norm_num [weights]

theorem weights_sum : ∑ j, weights j = 1 := by
  norm_num [weights, Fin.sum_univ_three]

noncomputable def initialLaw : Fin 3 → ℝ := ![5 / 12, 5 / 12, 1 / 6]

noncomputable def transition (δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 + Real.exp (-δ)) / 2, (1 - Real.exp (-δ)) / 2, 0;
    (1 - Real.exp (-δ)) / 2, (1 + Real.exp (-δ)) / 2, 0;
    0, 0, 1]

theorem transition_zero : transition 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transition, Matrix.one_apply, Fin.ext_iff]

theorem transition_row_sum (δ : ℝ) (x : Fin 3) : ∑ y, transition δ x y = 1 := by
  fin_cases x <;> simp [transition, Fin.sum_univ_three] <;> ring

theorem transition_mul (r s : ℝ) :
    transition r * transition s = transition (r + s) := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [transition, Matrix.mul_apply, Fin.sum_univ_three, Real.exp_add] <;> ring

theorem initial_stationary (δ : ℝ) (y : Fin 3) :
    ∑ x, initialLaw x * transition δ x y = initialLaw y := by
  fin_cases y <;> simp [transition, initialLaw, Fin.sum_univ_three] <;> ring

theorem initialLaw_sum : ∑ x, initialLaw x = 1 := by
  norm_num [initialLaw, Fin.sum_univ_three]

theorem transition_time_dependent : initialLaw 0 * transition 0 0 0 ≠
    initialLaw 0 * transition 1 0 0 := by
  have he : Real.exp (-1 : ℝ) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
  norm_num [transition, initialLaw]
  intro h
  linarith

theorem measurement_not_phased_fourier :
    ¬ ∃ (rowPhase columnPhase : Fin 3 → ℝ) (relabel : Equiv.Perm (Fin 3)),
      ∀ j x,
        measurement.val j x =
          (1 / (Real.sqrt (3 : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (3 : ℂ)) ^
              (j.val * (relabel x).val) *
            Complex.exp (Complex.I * (rowPhase j : ℂ)) *
            Complex.exp (Complex.I * (columnPhase x : ℂ)) := by
  rintro ⟨rowPhase, columnPhase, relabel, h⟩
  have hzero : measurement.val 0 2 = 0 := rfl
  have hs : (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  refine (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_)
    ((h 0 2).symm.trans hzero)
  · exact div_ne_zero one_ne_zero hs
  · exact pow_ne_zero _ (Complex.exp_ne_zero _)
  · exact Complex.exp_ne_zero _
  · exact Complex.exp_ne_zero _

def rate : Fin 3 → ℝ := ![0, 1, 3]

theorem exact_initialLaw : DephasingHistory.initialLaw weights measurement = initialLaw := by
  funext x
  fin_cases x <;>
    norm_num [DephasingHistory.initialLaw, weights, measurement, measurementMatrix, initialLaw,
      Fin.sum_univ_three, Complex.norm_real, Real.norm_eq_abs, sq_abs, halfHadamard_sq]

theorem exact_transition {Bath : Type} [NormedAddCommGroup Bath] [InnerProductSpace ℂ Bath]
    (bathVector : Bath) (U : DephasingHistory.Evolution (Fin 3) Bath) (t s : ℝ)
    (hK : ∀ j l, DephasingHistory.pairKernel bathVector U t s j l =
      (Real.exp (-((rate j - rate l) ^ 2 * (t - s))) : ℂ)) :
    DephasingHistory.transition bathVector U measurement t s = transition (t - s) := by
  funext x y
  rw [DephasingHistory.transition_eq_sum]
  simp_rw [hK]
  fin_cases x <;> fin_cases y <;>
    norm_num [measurement, measurementMatrix, transition, rate,
      Fin.sum_univ_three, halfHadamard_mul, Complex.mul_re, Complex.exp_re] <;> ring

end DephasingBlock
