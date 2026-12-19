import Mathlib.Analysis.InnerProductSpace.Reproducing

open scoped Topology
open Filter

namespace DephasingRKHS

noncomputable section

section Pullback

variable {X V H : Type*} [AddCommGroup X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [original : RKHS ℂ H X V]

private abbrev translatedEvaluation (a : X) : RKHS ℂ H X V where
  coeCLM := ContinuousLinearMap.pi (fun x => RKHS.eval H (x + a))
  coeCLM_injective f g h := by
    apply RKHS.ext
    intro x
    have he := congrFun h (x - a)
    change (RKHS.eval H (x - a + a)) f = (RKHS.eval H (x - a + a)) g at he
    simpa using he

private theorem translated_kernel (a : X)
    (h : ∀ x y, RKHS.kernel H (x + a) (y + a) = RKHS.kernel H x y) :
    @RKHS.kernel ℂ _ X V _ _ H _ _ original _ _ =
      @RKHS.kernel ℂ _ X V _ _ H _ _ (translatedEvaluation (H := H) a) _ _ := by
  funext x y
  change RKHS.kernel H x y = RKHS.kernel H (x + a) (y + a)
  exact (h x y).symm

private def translateRKHS (a : X)
    (h : ∀ x y, RKHS.kernel H (x + a) (y + a) = RKHS.kernel H x y) : H ≃ₗᵢ[ℂ] H :=
  @RKHS.equiv ℂ _ X V _ _ H _ _ original _ _ H _ _ _
    (translatedEvaluation a) (translated_kernel a h)

private theorem translateRKHS_kerFun (a : X)
    (h : ∀ x y, RKHS.kernel H (x + a) (y + a) = RKHS.kernel H x y)
    (x : X) (v : V) :
    translateRKHS a h (RKHS.kerFun H x v) = RKHS.kerFun H (x + a) v :=
  @RKHS.equiv_kerFun ℂ _ X V _ _ H _ _ original _ _ H _ _ _
    (translatedEvaluation a) (translated_kernel a h) x v

private theorem translateRKHS_evaluate (a : X)
    (h : ∀ x y, RKHS.kernel H (x + a) (y + a) = RKHS.kernel H x y) (f : H) (x : X) :
    (RKHS.eval H (x + a)) (translateRKHS a h f) = (RKHS.eval H x) f :=
  congrFun (@RKHS.coe_equiv ℂ _ X V _ _ H _ _ original _ _ H _ _ _
    (translatedEvaluation a) (translated_kernel a h) f) x

end Pullback

section Kernel

variable {X V : Type*} [AddCommGroup X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {K : Matrix X X (V →L[ℂ] V)} [Fact K.PosSemidef]

/-- The unitary sending each kernel vector at (x) to the corresponding one at (x+a). -/
def translation (hK : ∀ a x y, K (x + a) (y + a) = K x y) (a : X) :
    RKHS.OfKernel K ≃ₗᵢ[ℂ] RKHS.OfKernel K :=
  translateRKHS a (by simpa only [RKHS.OfKernel.kernel_ofKernel] using hK a)

theorem translation_kerFun (hK : ∀ a x y, K (x + a) (y + a) = K x y) (a x : X) (v : V) :
    translation hK a (RKHS.kerFun (RKHS.OfKernel K) x v) =
      RKHS.kerFun (RKHS.OfKernel K) (x + a) v :=
  translateRKHS_kerFun a _ x v

private theorem translation_evaluate (hK : ∀ a x y, K (x + a) (y + a) = K x y)
    (a x : X) (f : RKHS.OfKernel K) :
    (RKHS.eval (RKHS.OfKernel K) (x + a)) (translation hK a f) =
      (RKHS.eval (RKHS.OfKernel K) x) f :=
  translateRKHS_evaluate a _ f x

theorem translation_zero (hK : ∀ a x y, K (x + a) (y + a) = K x y)
    (f : RKHS.OfKernel K) : translation hK 0 f = f := by
  apply RKHS.ext
  intro x
  simpa only [add_zero, RKHS.eval_apply] using translation_evaluate hK (0 : X) x f

theorem translation_add (hK : ∀ a x y, K (x + a) (y + a) = K x y)
    (a b : X) (f : RKHS.OfKernel K) :
    translation hK (a + b) f = translation hK a (translation hK b f) := by
  apply RKHS.ext
  intro x
  let y := x - (a + b)
  have h₁ := translation_evaluate hK (a + b) y f
  have h₂ := translation_evaluate hK a (y + b) (translation hK b f)
  have h₃ := translation_evaluate hK b y f
  have hy : y + (a + b) = x := sub_add_cancel _ _
  have hy' : y + b + a = x := by simpa [add_assoc, add_comm a b] using hy
  rw [hy] at h₁
  rw [hy'] at h₂
  simpa only [RKHS.eval_apply] using h₁.trans ((h₂.trans h₃).symm)

variable [TopologicalSpace X] [ContinuousAdd X]

/-- Continuity of the kernel gives strong continuity of its translation unitaries. -/
theorem continuous_translation (hK : ∀ a x y, K (x + a) (y + a) = K x y)
    (hcontinuous : Continuous (fun p : X × X => K p.1 p.2))
    (f : RKHS.OfKernel K) : Continuous (fun a : X => translation hK a f) := by
  let H := RKHS.OfKernel K
  let generators : Set H := {v | ∃ x w, RKHS.kerFun H x w = v}
  have hcont : Continuous (RKHS.kerFun H) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp
      (by
        change Continuous (fun p : X × X => RKHS.kernel (RKHS.OfKernel K) p.1 p.2)
        simpa only [RKHS.OfKernel.kernel_ofKernel] using hcontinuous)
  have hspan (g : H) (hg : g ∈ Submodule.span ℂ generators) :
      Continuous (fun a : X => translation hK a g) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, w, rfl⟩ := hg
      change Continuous (fun a : X => translation hK a (RKHS.kerFun (RKHS.OfKernel K) x w))
      simp only [translation_kerFun]
      exact Continuous.clm_apply (hcont.comp (continuous_const.add continuous_id)) continuous_const
    | zero => simpa only [map_zero] using (continuous_const : Continuous (fun _ : X => (0 : H)))
    | add g g' _ _ h h' => simpa only [map_add, Pi.add_def] using h.add h'
    | smul c g _ h => simpa only [map_smul, Pi.smul_def] using h.const_smul c
  have hdense : f ∈ closure (Submodule.span ℂ generators : Set H) := by
    have ht := RKHS.kerFun_dense (𝕜 := ℂ) (V := V) H
    change (Submodule.span ℂ generators).topologicalClosure = ⊤ at ht
    change f ∈ (Submodule.span ℂ generators).topologicalClosure
    rw [ht]
    trivial
  apply continuous_iff_continuousAt.mpr
  intro a
  change Tendsto (fun b : X => translation hK b f) (𝓝 a) (𝓝 (translation hK a f))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by positivity)
  have hlocal : ∀ᶠ b : X in 𝓝 a, dist (translation hK b g) (translation hK a g) < ε / 3 :=
    Metric.tendsto_nhds.mp (hspan g hg).continuousAt (ε / 3) (by positivity)
  filter_upwards [hlocal] with b hb
  calc
    dist (translation hK b f) (translation hK a f) ≤
        dist (translation hK b f) (translation hK b g) +
        dist (translation hK b g) (translation hK a g) +
        dist (translation hK a g) (translation hK a f) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [(translation hK b).isometry.dist_eq, (translation hK a).isometry.dist_eq]
      rw [dist_comm g f]
      linarith

end Kernel

end

end DephasingRKHS
