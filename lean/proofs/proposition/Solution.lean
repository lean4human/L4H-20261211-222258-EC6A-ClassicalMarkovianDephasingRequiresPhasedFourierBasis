import Target
import BlockHistory
import BrownianBath

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let v := ClassicalMarkovianDephasing.gaussianBathVector
  let U := ClassicalMarkovianDephasing.gaussianBathEvolution DephasingBlock.rate
  have hv : ‖v‖ = 1 := ClassicalMarkovianDephasing.gaussianBathVector_norm
  have hmark : DephasingHistory.markovian v U 0 :=
    ClassicalMarkovianDephasing.gaussianBath_markovian DephasingBlock.rate
  have hK (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (j l : Fin 3) :
      DephasingHistory.pairKernel v U t s j l =
        (Real.exp (-((DephasingBlock.rate j - DephasingBlock.rate l) ^ 2 * (t - s))) : ℂ) :=
    ClassicalMarkovianDephasing.gaussianBath_pairKernel DephasingBlock.rate hs hst j l
  exact DephasingBlock.measurement_not_phased_fourier
    (h 3 (by decide) ClassicalMarkovianDephasing.GaussianBath v U DephasingBlock.weights
      DephasingBlock.measurement 0 hv DephasingBlock.weights_nonneg DephasingBlock.weights_sum
      (fun j w => (ClassicalMarkovianDephasing.gaussianBathEvolution_continuous
        DephasingBlock.rate j w).continuousOn)
      (fun j t w _ => ClassicalMarkovianDephasing.gaussianBathEvolution_identity
        DephasingBlock.rate j t w)
      (fun j r s t w _ _ _ => ClassicalMarkovianDephasing.gaussianBathEvolution_cocycle
        DephasingBlock.rate j r s t w)
      hmark (DephasingBlock.exact_classical v U hv hmark hK)
      (DephasingBlock.exact_timeDependent v U hv hmark hK))
