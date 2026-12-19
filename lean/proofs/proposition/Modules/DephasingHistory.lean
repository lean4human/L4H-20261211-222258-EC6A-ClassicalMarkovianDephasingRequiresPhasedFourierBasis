import Mathlib

open scoped BigOperators Matrix ComplexConjugate

namespace DephasingHistory
noncomputable section

variable {ι Bath : Type} [NormedAddCommGroup Bath] [InnerProductSpace ℂ Bath]

abbrev Evolution (ι Bath : Type) [NormedAddCommGroup Bath] [InnerProductSpace ℂ Bath] :=
  ι → ℝ → ℝ → Bath ≃ₗᵢ[ℂ] Bath

def ordered (s : ℝ) (times : List ℝ) : Prop :=
  (s :: times).Pairwise (· ≤ ·)

theorem ordered_cons {s t : ℝ} {times : List ℝ} :
    ordered s (t :: times) ↔ s ≤ t ∧ ordered t times := by
  constructor
  · intro h
    exact ⟨(List.pairwise_cons.mp h).1 _ (List.mem_cons_self ..),
      (List.pairwise_cons.mp h).2⟩
  · rintro ⟨hst, htail⟩
    apply List.pairwise_cons.mpr
    refine ⟨?_, htail⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact h ▸ hst
    · exact hst.trans ((List.pairwise_cons.mp htail).1 _ h)

def pairKernel (v : Bath) (U : Evolution ι Bath) (t s : ℝ) (j l : ι) : ℂ :=
  inner ℂ (U l t s v) (U j t s v)

def tensorStep (v : Bath) (U : Evolution ι Bath)
    (state : ℝ × Bath × Bath × ℂ) (event : ℝ × ι × ι) :
    ℝ × Bath × Bath × ℂ :=
  let (previous, ket, bra, prod) := state
  let (time, j, l) := event
  (time, U j time previous ket, U l time previous bra, prod * pairKernel v U time previous j l)

def markovian (v : Bath) (U : Evolution ι Bath) (s : ℝ) : Prop :=
  ∀ history : List (ℝ × ι × ι), ordered s (history.map Prod.fst) →
    let (_, ket, bra, prod) := history.foldl (tensorStep v U) (s, v, v, 1)
    inner ℂ bra ket = prod

private def pathEvolution (U : Evolution ι Bath) (label : (ℝ × ι × ι) → ι) :
    ℝ → List (ℝ × ι × ι) → Bath ≃ₗᵢ[ℂ] Bath
  | _, [] => LinearIsometryEquiv.refl ℂ Bath
  | s, e :: es => (U (label e) e.1 s).trans (pathEvolution U label e.1 es)

private def pathProduct (v : Bath) (U : Evolution ι Bath) : ℝ →
    List (ℝ × ι × ι) → ℂ
  | _, [] => 1
  | s, (t, j, l) :: es => pairKernel v U t s j l * pathProduct v U t es

private theorem tensorFold_expansion (v : Bath) (U : Evolution ι Bath)
    (history : List (ℝ × ι × ι)) (s : ℝ) (ket bra : Bath) (c : ℂ) :
    (history.foldl (tensorStep v U) (s, ket, bra, c)).2 =
      (pathEvolution U (·.2.1) s history ket, pathEvolution U (·.2.2) s history bra,
        c * pathProduct v U s history) := by
  induction history generalizing s ket bra c with
  | nil => simp [pathEvolution, pathProduct]
  | cons event events ih =>
    obtain ⟨t, j, l⟩ := event
    simp [tensorStep, pathEvolution, pathProduct, ih, mul_assoc]

private def future (v : Bath) (U : Evolution ι Bath) (s : ℝ) (ket bra : Bath) : Prop :=
  ∀ history : List (ℝ × ι × ι), ordered s (history.map Prod.fst) →
    inner ℂ (pathEvolution U (·.2.2) s history bra)
      (pathEvolution U (·.2.1) s history ket) =
      inner ℂ bra ket * pathProduct v U s history

private theorem future_initial {v : Bath} {U : Evolution ι Bath} {s : ℝ}
    (hnorm : ‖v‖ = 1) (h : markovian v U s) : future v U s v v := by
  intro history hh
  have he := tensorFold_expansion v U history s v v 1
  have hmark := h history hh
  change inner ℂ (history.foldl (tensorStep v U) (s, v, v, 1)).2.2.1
    (history.foldl (tensorStep v U) (s, v, v, 1)).2.1 =
    (history.foldl (tensorStep v U) (s, v, v, 1)).2.2.2 at hmark
  simp only [he, one_mul] at hmark
  simpa [inner_self_eq_norm_sq_to_K, hnorm] using hmark

private theorem future_advance {v : Bath} {U : Evolution ι Bath} {s t : ℝ}
    {ket bra : Bath} (h : future v U s ket bra) (hst : s ≤ t) (j l : ι) :
    future v U t (U j t s ket) (U l t s bra) := by
  have hpair := h [(t, j, l)] (ordered_cons.mpr ⟨hst, List.pairwise_singleton _ _⟩)
  simp only [pathEvolution, pathProduct, LinearIsometryEquiv.trans_apply,
    mul_one] at hpair
  intro history hh
  change inner ℂ (U l t s bra) (U j t s ket) = _ at hpair
  have hcons := h ((t, j, l) :: history) (ordered_cons.mpr ⟨hst, hh⟩)
  simpa only [pathEvolution, pathProduct, LinearIsometryEquiv.trans_apply,
    ← mul_assoc, ← hpair] using hcons

private theorem future_smul {v : Bath} {U : Evolution ι Bath} {s : ℝ}
    {ket bra : Bath} (h : future v U s ket bra) (a b : ℂ) :
    future v U s (a • ket) (b • bra) := by
  intro history hh
  simp only [map_smul, inner_smul_left, inner_smul_right, h history hh, mul_assoc]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem future_sum {v : Bath} {U : Evolution ι Bath} {s : ℝ}
    {ket bra : ι → Bath} (h : ∀ j l, future v U s (ket j) (bra l)) :
    future v U s (∑ j, ket j) (∑ l, bra l) := by
  intro history hh
  simp only [map_sum, sum_inner, inner_sum, Finset.sum_mul, (h _ _ history hh)]

def projector (M : Matrix.unitaryGroup ι ℂ) (outcome i j : ι) : ℂ :=
  M.val i outcome * star (M.val j outcome)

def measureStep (U : Evolution ι Bath) (M : Matrix.unitaryGroup ι ℂ)
    (state : ℝ × (ι → Bath)) (event : ℝ × ι) : ℝ × (ι → Bath) :=
  let (previous, components) := state
  let (time, outcome) := event
  (time, fun i => ∑ j, projector M outcome i j • U j time previous (components j))

def basisVector (v : Bath) (q : ι) : ι → Bath :=
  fun j => if j = q then v else 0

noncomputable def probability (v : Bath) (U : Evolution ι Bath) (weights : ι → ℝ)
    (M : Matrix.unitaryGroup ι ℂ) (s : ℝ) (history : List (ℝ × ι)) : ℝ :=
  ∑ q, weights q *
    ∑ j, ‖(history.foldl (measureStep U M) (s, basisVector v q)).2 j‖ ^ 2

noncomputable def initialLaw (weights : ι → ℝ) (M : Matrix.unitaryGroup ι ℂ) (x : ι) : ℝ :=
  ∑ q, weights q * ‖M.val q x‖ ^ 2

def transitionVector (U : Evolution ι Bath) (M : Matrix.unitaryGroup ι ℂ)
    (t s : ℝ) (x y : ι) (v : Bath) : Bath :=
  ∑ j, (star (M.val j y) * M.val j x) • U j t s v

noncomputable def transition (v : Bath) (U : Evolution ι Bath)
    (M : Matrix.unitaryGroup ι ℂ) (t s : ℝ) (x y : ι) : ℝ :=
  ‖transitionVector U M t s x y v‖ ^ 2

def continuation (K : ℝ → ℝ → ι → ι → ℝ) : ℝ → ι → List (ℝ × ι) → ℝ
  | _, _, [] => 1
  | s, x, (t, y) :: tail => K t s x y * continuation K t y tail

def historyChain (p : ι → ℝ) (K : ℝ → ℝ → ι → ι → ℝ) : List (ℝ × ι) → ℝ
  | [] => 1
  | (t, x) :: tail => p x * continuation K t x tail


theorem transition_eq_sum (v : Bath) (U : Evolution ι Bath)
    (M : Matrix.unitaryGroup ι ℂ) (t s : ℝ) (x y : ι) :
    transition v U M t s x y =
      (∑ l, ∑ j,
        star (star (M.val l y) * M.val l x) * (star (M.val j y) * M.val j x) *
          pairKernel v U t s j l).re := by
  rw [transition, norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ _ _).re = _
  rw [transitionVector, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, pairKernel]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (starRingEnd ℂ) _ = star (star (M.val l y) * M.val l x) from rfl]
  ring

private theorem future_transitionVector {v w : Bath} {U : Evolution ι Bath}
    {s t : ℝ} (h : future v U s w w) (hst : s ≤ t)
    (M : Matrix.unitaryGroup ι ℂ) (x y : ι) :
    future v U t (transitionVector U M t s x y w) (transitionVector U M t s x y w) := by
  apply future_sum
  intro j l
  exact future_smul (future_advance h hst j l) _ _

private theorem transitionVector_norm_sq {v w : Bath} {U : Evolution ι Bath}
    {s t : ℝ} (h : future v U s w w) (hst : s ≤ t)
    (M : Matrix.unitaryGroup ι ℂ) (x y : ι) :
    ‖transitionVector U M t s x y w‖ ^ 2 =
      ‖w‖ ^ 2 * transition v U M t s x y := by
  have hpair (j l : ι) :
      inner ℂ (U l t s w) (U j t s w) = (‖w‖ ^ 2 : ℝ) • pairKernel v U t s j l := by
    have hh := h [(t, j, l)] (ordered_cons.mpr ⟨hst, List.pairwise_singleton _ _⟩)
    simp only [pathEvolution, pathProduct, LinearIsometryEquiv.trans_apply, mul_one] at hh
    change inner ℂ (U l t s w) (U j t s w) =
      inner ℂ w w * pairKernel v U t s j l at hh
    rw [show (‖w‖ ^ 2 : ℝ) • pairKernel v U t s j l =
      (‖w‖ : ℂ) ^ 2 * pairKernel v U t s j l by
        rw [Complex.real_smul, Complex.ofReal_pow]]
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] using hh
  rw [transition_eq_sum, norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ _ _).re = _
  rw [transitionVector, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, hpair, Complex.real_smul]
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (starRingEnd ℂ) _ = star (star (M.val l y) * M.val l x) from rfl]
  ring

private theorem column_norm_sq (M : Matrix.unitaryGroup ι ℂ) (x : ι) :
    ∑ j, ‖M.val j x‖ ^ 2 = 1 := by
  have h := congrArg (fun A : Matrix ι ι ℂ => (A x x).re) (Unitary.coe_star_mul_self M)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.one_re, Complex.re_sum, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re] using h

private theorem norm_components (M : Matrix.unitaryGroup ι ℂ) (x : ι) (w : Bath) :
    ∑ j, ‖M.val j x • w‖ ^ 2 = ‖w‖ ^ 2 := by
  simp only [norm_smul, mul_pow, ← Finset.sum_mul, column_norm_sq, one_mul]

private theorem measureStep_column (U : Evolution ι Bath) (M : Matrix.unitaryGroup ι ℂ)
    (s t : ℝ) (x y : ι) (w : Bath) :
    measureStep U M (s, fun j => M.val j x • w) (t, y) =
      (t, fun j => M.val j y • transitionVector U M t s x y w) := by
  simp only [measureStep, Prod.mk.injEq, true_and, transitionVector]
  funext j
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_smul, projector, smul_smul, mul_assoc]

private theorem measureStep_basis (v : Bath) (U : Evolution ι Bath)
    (M : Matrix.unitaryGroup ι ℂ) (s t : ℝ) (x q : ι) :
    measureStep U M (s, basisVector v q) (t, x) =
      (t, fun j => M.val j x • (star (M.val q x) • U q t s v)) := by
  simp only [measureStep, Prod.mk.injEq, true_and]
  funext j
  rw [Finset.sum_eq_single q]
  · simp [basisVector, projector, smul_smul]
  · intro l _ hl
    simp [basisVector, hl]
  · simp

private theorem continuation_norm_sq (v : Bath) (U : Evolution ι Bath)
    (M : Matrix.unitaryGroup ι ℂ) (history : List (ℝ × ι)) (s : ℝ) (x : ι) (w : Bath)
    (h : future v U s w w) (ht : ordered s (history.map Prod.fst)) :
    (∑ j, ‖(history.foldl (measureStep U M) (s, fun l => M.val l x • w)).2 j‖ ^ 2) =
      ‖w‖ ^ 2 * continuation (transition v U M) s x history := by
  induction history generalizing s x w with
  | nil => simpa [continuation] using norm_components M x w
  | cons event history ih =>
    obtain ⟨t, y⟩ := event
    obtain ⟨hst, hh⟩ := ordered_cons.mp ht
    simp only [List.foldl_cons, measureStep_column, continuation]
    rw [ih t y _ (future_transitionVector h hst M x y) hh,
      transitionVector_norm_sq h hst, mul_assoc]

/-- The frozen history norm has the classical chain form for every rank-one
measurement whenever all bath index histories satisfy the tensor factorization. -/
theorem probability_eq_chain (v : Bath) (U : Evolution ι Bath) (weights : ι → ℝ)
    (M : Matrix.unitaryGroup ι ℂ) (s : ℝ) (history : List (ℝ × ι))
    (hnorm : ‖v‖ = 1) (hweights : ∑ q, weights q = 1)
    (hmark : markovian v U s) (ht : ordered s (history.map Prod.fst)) :
    probability v U weights M s history =
      historyChain (initialLaw weights M) (transition v U M) history := by
  cases history with
  | nil =>
    simp only [probability, historyChain, List.foldl_nil, basisVector]
    have hbasis (q : ι) :
        ∑ j, ‖if j = q then v else 0‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single q]
      · simp [hnorm]
      · intro j _ hj
        simp [hj]
      · simp
    simpa only [hbasis, mul_one] using hweights
  | cons event history =>
    obtain ⟨t, x⟩ := event
    obtain ⟨hst, hh⟩ := ordered_cons.mp ht
    have hf := future_initial hnorm hmark
    simp only [probability, historyChain, initialLaw, List.foldl_cons, measureStep_basis]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    have hstep := future_smul (future_advance hf hst q q) (star (M.val q x)) (star (M.val q x))
    rw [continuation_norm_sq v U M history t x _ hstep hh]
    simp [norm_smul, hnorm, mul_assoc]

end

end DephasingHistory
