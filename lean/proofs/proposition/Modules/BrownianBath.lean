import BrownianBathKernel
import BrownianBathIntervals
import DephasingRKHSTranslation
import DephasingHistory

open scoped InnerProductSpace

namespace ClassicalMarkovianDephasing

noncomputable section

local instance : Fact ((gaussianKernel (E := IntervalSpace)).PosSemidef) :=
  ⟨gaussianKernel_posSemidef⟩

/-- The Gaussian kernel Hilbert space carrying interval translations. -/
abbrev GaussianBath := RKHS.OfKernel (gaussianKernel (E := IntervalSpace))

private def kernelVector (x : IntervalSpace) : GaussianBath :=
  RKHS.kerFun GaussianBath x (1 : ℂ)

private theorem kernelVector_inner (x y : IntervalSpace) :
    ⟪kernelVector x, kernelVector y⟫_ℂ = (Real.exp (-‖x - y‖ ^ 2) : ℂ) := by
  rw [kernelVector, kernelVector, ← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel,
    gaussianKernel_apply, mul_one]
  rw [norm_sub_rev y x]
  simp only [RCLike.inner_apply, one_mul, Complex.conj_ofReal]

/-- The normalized initial vector at zero displacement. -/
def gaussianBathVector : GaussianBath := kernelVector 0

theorem gaussianBathVector_norm : ‖gaussianBathVector‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪kernelVector 0, kernelVector 0⟫_ℂ).re = (1 : ℝ) ^ 2
  rw [kernelVector_inner]
  norm_num

variable {ι : Type}

/-- Evolution by an interval displacement with rate prescribed by the label. -/
def gaussianBathEvolution (a : ι → ℝ) : DephasingHistory.Evolution ι GaussianBath :=
  fun j t s => DephasingRKHS.translation gaussianKernel_translate
    (a j • (timeVector t - timeVector s))

theorem gaussianBathEvolution_continuous (a : ι → ℝ) (j : ι) (v : GaussianBath) :
    Continuous (fun ts : ℝ × ℝ => gaussianBathEvolution a j ts.1 ts.2 v) := by
  have h : Continuous (fun ts : ℝ × ℝ => a j • (timeVector ts.1 - timeVector ts.2)) := by
    exact ((continuous_timeVector.comp continuous_fst).sub
      (continuous_timeVector.comp continuous_snd)).const_smul (a j)
  exact (DephasingRKHS.continuous_translation gaussianKernel_translate
    continuous_gaussianKernel v).comp h

theorem gaussianBathEvolution_identity (a : ι → ℝ) (j : ι) (t : ℝ) (v : GaussianBath) :
    gaussianBathEvolution a j t t v = v := by
  simp [gaussianBathEvolution, DephasingRKHS.translation_zero]

theorem gaussianBathEvolution_cocycle (a : ι → ℝ) (j : ι) (r s t : ℝ) (v : GaussianBath) :
    gaussianBathEvolution a j t r v =
      gaussianBathEvolution a j t s (gaussianBathEvolution a j s r v) := by
  unfold gaussianBathEvolution
  rw [← DephasingRKHS.translation_add, ← smul_add]
  rw [sub_add_sub_cancel]

private theorem gaussianBathEvolution_kernelVector (a : ι → ℝ) (j : ι)
    (s t : ℝ) (x : IntervalSpace) :
    gaussianBathEvolution a j t s (kernelVector x) =
      kernelVector (x + a j • (timeVector t - timeVector s)) :=
  DephasingRKHS.translation_kerFun gaussianKernel_translate _ _ _

theorem gaussianBath_pairKernel (a : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (j l : ι) :
    DephasingHistory.pairKernel gaussianBathVector (gaussianBathEvolution a) t s j l =
      (Real.exp (-((a j - a l) ^ 2 * (t - s))) : ℂ) := by
  unfold DephasingHistory.pairKernel gaussianBathVector
  rw [gaussianBathEvolution_kernelVector, gaussianBathEvolution_kernelVector,
    kernelVector_inner, zero_add, zero_add, ← sub_smul, timeVector_weighted_increment_norm_sq _ hs hst]
  have he : (a l - a j) ^ 2 = (a j - a l) ^ 2 := by ring
  rw [he]

private def historyDisplacement (c : (ℝ × ι × ι) → ℝ) :
    ℝ → List (ℝ × ι × ι) → IntervalSpace
  | _, [] => 0
  | s, e :: es =>
    c e • (timeVector e.1 - timeVector s) + historyDisplacement c e.1 es

private def historyEnergy (c : (ℝ × ι × ι) → ℝ) : ℝ → List (ℝ × ι × ι) → ℝ
  | _, [] => 0
  | s, e :: es => c e ^ 2 * (e.1 - s) + historyEnergy c e.1 es

private theorem historyDisplacement_sub (c d : (ℝ × ι × ι) → ℝ)
    (s : ℝ) (history : List (ℝ × ι × ι)) :
    historyDisplacement c s history - historyDisplacement d s history =
      historyDisplacement (fun e => c e - d e) s history := by
  induction history generalizing s with
  | nil => simp [historyDisplacement]
  | cons e es ih =>
    simp only [historyDisplacement, sub_smul, ← ih]
    abel

private theorem historyDisplacement_orthogonal (c : (ℝ × ι × ι) → ℝ)
    {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t)
    (history : List (ℝ × ι × ι)) (h : DephasingHistory.ordered t (history.map Prod.fst)) :
    ⟪timeVector s - timeVector r, historyDisplacement c t history⟫_ℝ = 0 := by
  induction history generalizing t with
  | nil => simp [historyDisplacement]
  | cons e es ih =>
    obtain ⟨hte, htail⟩ := DephasingHistory.ordered_cons.mp h
    simp only [historyDisplacement, inner_add_right, real_inner_smul_right,
      timeVector_increment_inner_zero hrs hst hte, ih (hst.trans hte) htail, mul_zero, add_zero]

private theorem historyDisplacement_norm_sq (c : (ℝ × ι × ι) → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (history : List (ℝ × ι × ι)) (h : DephasingHistory.ordered s (history.map Prod.fst)) :
    ‖historyDisplacement c s history‖ ^ 2 = historyEnergy c s history := by
  induction history generalizing s with
  | nil => simp [historyDisplacement, historyEnergy]
  | cons e es ih =>
    obtain ⟨hse, htail⟩ := DephasingHistory.ordered_cons.mp h
    simp only [historyDisplacement, historyEnergy, norm_add_sq_real, real_inner_smul_left,
      historyDisplacement_orthogonal c hse le_rfl es htail,
      timeVector_weighted_increment_norm_sq (c e) hs hse,
      ih (hs.trans hse) htail, mul_zero, add_zero]

private theorem bathHistoryFold (a : ι → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (history : List (ℝ × ι × ι)) (h : DephasingHistory.ordered s (history.map Prod.fst))
    (x y : IntervalSpace) (c : ℂ) :
    (history.foldl (DephasingHistory.tensorStep gaussianBathVector (gaussianBathEvolution a))
      (s, kernelVector x, kernelVector y, c)).2 =
      (kernelVector (x + historyDisplacement (fun e => a e.2.1) s history),
       kernelVector (y + historyDisplacement (fun e => a e.2.2) s history),
       c * (Real.exp (-historyEnergy (fun e => a e.2.1 - a e.2.2) s history) : ℂ)) := by
  induction history generalizing s x y c with
  | nil => simp [historyDisplacement, historyEnergy]
  | cons e es ih =>
    obtain ⟨t, j, l⟩ := e
    obtain ⟨hst, htail⟩ := DephasingHistory.ordered_cons.mp h
    simp only [List.foldl_cons, DephasingHistory.tensorStep, gaussianBathEvolution_kernelVector,
      gaussianBath_pairKernel a hs hst, ih (hs.trans hst) htail, historyDisplacement, historyEnergy,
      add_assoc, neg_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]

/-- Ordered histories have exactly the product of their single-interval overlaps. -/
theorem gaussianBath_markovian (a : ι → ℝ) :
    DephasingHistory.markovian gaussianBathVector (gaussianBathEvolution a) 0 := by
  intro history h
  have he := bathHistoryFold a le_rfl history h 0 0 1
  change (history.foldl (DephasingHistory.tensorStep gaussianBathVector (gaussianBathEvolution a))
    (0, gaussianBathVector, gaussianBathVector, 1)).2 = _ at he
  change inner ℂ
    (history.foldl (DephasingHistory.tensorStep gaussianBathVector (gaussianBathEvolution a))
      (0, gaussianBathVector, gaussianBathVector, 1)).2.2.1
    (history.foldl (DephasingHistory.tensorStep gaussianBathVector (gaussianBathEvolution a))
      (0, gaussianBathVector, gaussianBathVector, 1)).2.1 =
    (history.foldl (DephasingHistory.tensorStep gaussianBathVector (gaussianBathEvolution a))
      (0, gaussianBathVector, gaussianBathVector, 1)).2.2.2
  rw [he]
  simp only [zero_add, one_mul, kernelVector_inner]
  rw [norm_sub_rev, historyDisplacement_sub, historyDisplacement_norm_sq _ le_rfl history h]

end

end ClassicalMarkovianDephasing
