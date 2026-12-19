import Mathlib

open Matrix Filter
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace Topology
open scoped Matrix.Norms.Elementwise

namespace ClassicalMarkovianDephasing

private theorem posSemidef_entryPow {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (n : ℕ) : (M.map (· ^ n)).PosSemidef := by
  induction n with
  | zero =>
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ)) using 1
    ext i j
    simp [Matrix.map_apply, Matrix.vecMulVec_apply]
  | succ n ih =>
    convert ih.hadamard hM using 1
    ext i j
    simp [Matrix.map_apply, Matrix.hadamard_apply, pow_succ]

private theorem posSemidef_entryExp {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) : (M.map Real.exp).PosSemidef := by
  let term (n : ℕ) : Matrix ι ι ℝ := ((Nat.factorial n : ℝ)⁻¹) • M.map (· ^ n)
  have hlim : Tendsto (fun N => ∑ n ∈ Finset.range N, term n) atTop
      (𝓝 (M.map Real.exp)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (NormedSpace.expSeries_div_hasSum_exp (M i j)).tendsto_sum_nat
    simpa [term, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Real.exp_eq_exp_ℝ, div_eq_mul_inv, mul_comm] using h
  apply Matrix.posSemidef_is_closed.mem_of_tendsto hlim
  exact Eventually.of_forall fun N => Matrix.posSemidef_sum _ fun n _ =>
    (posSemidef_entryPow hM n).smul (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem real_gaussianMatrix_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) :
    (Matrix.of (fun i j => Real.exp (-‖x i - x j‖ ^ 2))).PosSemidef := by
  let w (i : ι) := Real.exp (-‖x i‖ ^ 2)
  let M : Matrix ι ι ℝ := (2 : ℝ) • Matrix.gram ℝ x
  have hM : M.PosSemidef := (Matrix.posSemidef_gram ℝ x).smul (by norm_num)
  have h := (posSemidef_entryExp hM).conjTranspose_mul_mul_same (Matrix.diagonal w)
  convert h using 1
  have hdiag : (Matrix.diagonal w)ᴴ = Matrix.diagonal w := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
  rw [hdiag]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, M, w, Matrix.smul_apply,
    smul_eq_mul, Matrix.gram_apply, Matrix.of_apply, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real]
  ring

private theorem complex_ofReal_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (Complex.ofRealHom.mapMatrix M).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [hB, map_mul, star_eq_conjTranspose]
  have he : Complex.ofRealHom.mapMatrix Bᴴ = (Complex.ofRealHom.mapMatrix B)ᴴ := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.conjTranspose_apply, Matrix.map_apply]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The operator-valued Gaussian kernel for the complex scalar RKHS. -/
noncomputable def gaussianKernel : Matrix E E (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y =>
    (Real.exp (-‖x - y‖ ^ 2) : ℂ) • ContinuousLinearMap.id ℂ ℂ

omit [InnerProductSpace ℝ E] in
@[simp] theorem gaussianKernel_apply (x y : E) (z : ℂ) :
    gaussianKernel x y z = (Real.exp (-‖x - y‖ ^ 2) : ℂ) * z := rfl

omit [InnerProductSpace ℝ E] in
theorem gaussianKernel_translate (a x y : E) :
    gaussianKernel (x + a) (y + a) = gaussianKernel x y := by
  simp [gaussianKernel, add_sub_add_right_eq_sub]

omit [InnerProductSpace ℝ E] in
theorem continuous_gaussianKernel :
    Continuous (fun p : E × E => gaussianKernel p.1 p.2) := by
  change Continuous (fun p : E × E =>
    (Real.exp (-‖p.1 - p.2‖ ^ 2) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
  fun_prop

theorem gaussianKernel_posSemidef : (gaussianKernel (E := E)).PosSemidef := by
  classical
  apply RKHS.posSemidef_iff_re_sum_kernel'.mpr
  constructor
  · apply Matrix.ext
    intro x y
    simp only [Matrix.conjTranspose_apply, gaussianKernel, Matrix.of_apply, star_smul,
      Complex.star_def, Complex.conj_ofReal, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id]
    rw [norm_sub_rev y x]
  · intro vv
    let s := vv.support
    let G : Matrix s s ℝ := Matrix.of fun i j => Real.exp (-‖(i : E) - (j : E)‖ ^ 2)
    let C : Matrix s s ℂ := Complex.ofRealHom.mapMatrix G
    have hC : C.PosSemidef :=
      complex_ofReal_posSemidef (real_gaussianMatrix_posSemidef (fun i : s => (i : E)))
    have h := (Complex.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg
      (fun i : s => vv i))).1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      C, G, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom,
      Matrix.of_apply] at h
    simp only [Finsupp.sum, ← Finset.sum_attach vv.support, Finset.attach_eq_univ,
      gaussianKernel_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      RCLike.re_to_complex]
    convert h using 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_sub_rev (j : E) (i : E)]
    change vv j * ((Real.exp (-‖(i : E) - (j : E)‖ ^ 2) : ℂ) * star (vv i)) =
      star (vv i) * ((Real.exp (-‖(i : E) - (j : E)‖ ^ 2) : ℂ) * vv j)
    ring

end ClassicalMarkovianDephasing
