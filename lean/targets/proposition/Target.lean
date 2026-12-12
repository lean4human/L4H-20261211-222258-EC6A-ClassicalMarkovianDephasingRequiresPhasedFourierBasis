import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 < d →
  ∀ (Bath : Type) [NormedAddCommGroup Bath] [InnerProductSpace ℂ Bath]
    [CompleteSpace Bath]
    (bathVector : Bath)
    (U : Fin d → ℝ → ℝ → LinearIsometryEquiv (RingHom.id ℂ) Bath Bath)
    (weights : Fin d → ℝ) (measurement : Matrix.unitaryGroup (Fin d) ℂ) (t0 : ℝ),
    let ordered : List ℝ → Prop := fun times =>
      (t0 :: times).Pairwise (fun earlier later => earlier ≤ later)
    let starts : ℝ × Bath × Bath × ℂ := (t0, bathVector, bathVector, 1)
    let tensorStep := fun (state : ℝ × Bath × Bath × ℂ) (event : ℝ × Fin d × Fin d) =>
      let (previous, ket, bra, product) := state
      let (time, j, ell) := event
      let forward := U j time previous
      let backward := U ell time previous
      (time, forward ket, backward bra,
        product * inner ℂ (backward bathVector) (forward bathVector))
    let markovian : Prop :=
      ∀ history : List (ℝ × Fin d × Fin d), ordered (history.map Prod.fst) →
        let (_, ket, bra, product) := history.foldl tensorStep starts
        inner ℂ bra ket = product
    let projector : Fin d → Fin d → Fin d → ℂ := fun outcome i j =>
      measurement.val i outcome * star (measurement.val j outcome)
    let measureStep := fun (state : ℝ × (Fin d → Bath)) (event : ℝ × Fin d) =>
      let (previous, components) := state
      let (time, outcome) := event
      (time, fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
        projector outcome i j • U j time previous (components j)))
    let probability : List (ℝ × Fin d) → ℝ := fun history =>
      Finset.univ.sum (fun start : Fin d =>
        let initial : Fin d → Bath := fun j => if j = start then bathVector else 0
        let components := (history.foldl measureStep (t0, initial)).2
        weights start * Finset.univ.sum (fun j : Fin d => ‖components j‖ ^ 2))
    let classical : Prop :=
      ∀ (before after : List (ℝ × Fin d)) (time : ℝ),
        ordered (before.map Prod.fst ++ [time] ++ after.map Prod.fst) →
        Finset.univ.sum (fun outcome : Fin d =>
          probability (before ++ [(time, outcome)] ++ after)) =
          probability (before ++ after)
    let timeDependent : Prop :=
      ∃ first second : List (ℝ × Fin d),
        ordered (first.map Prod.fst) ∧ ordered (second.map Prod.fst) ∧
        first.map Prod.snd = second.map Prod.snd ∧ probability first ≠ probability second
    ‖bathVector‖ = 1 →
    (∀ j, 0 ≤ weights j) → Finset.univ.sum weights = 1 →
    (∀ (j : Fin d) (v : Bath), ContinuousOn (fun ts : ℝ × ℝ => U j ts.1 ts.2 v)
      {ts | t0 ≤ ts.2 ∧ ts.2 ≤ ts.1}) →
    (∀ (j : Fin d) (t : ℝ) (v : Bath), t0 ≤ t → U j t t v = v) →
    (∀ (j : Fin d) (r s t : ℝ) (v : Bath), t0 ≤ r → r ≤ s → s ≤ t →
      U j t r v = U j t s (U j s r v)) →
    markovian → classical → timeDependent →
    ∃ (rowPhase columnPhase : Fin d → ℝ) (relabel : Equiv.Perm (Fin d)),
      ∀ j x,
        measurement.val j x =
          (1 / (Real.sqrt (d : ℝ) : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) ^
              (j.val * (relabel x).val) *
            Complex.exp (Complex.I * (rowPhase j : ℂ)) *
            Complex.exp (Complex.I * (columnPhase x : ℂ))
