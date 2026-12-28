module
public import HeatGridTreeLaw
public import QuantitativeFollowup.AnisotropicRecordedNativeMarginal
public import QuantitativeFollowup.StandardSKAnisotropicLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped NNReal

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ}

def terminalRead (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (q : Paper.Overlap)
    (f : Configuration n → ℝ) (z : AnisotropicObservationState n) : ℝ :=
  ∫ σ, f σ ∂anisotropicObservationTerminalSpinKernel D μ q z

theorem terminalRead_measurable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (f : Configuration n → ℝ) : Measurable (terminalRead D μ q f) :=
  (measurable_of_finite f).stronglyMeasurable.integral_kernel.measurable

theorem terminalRead_bound (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) {f : Configuration n → ℝ} {C : ℝ} (hC : ∀ σ, ‖f σ‖ ≤ C)
    (z : AnisotropicObservationState n) : ‖terminalRead D μ q f z‖ ≤ C := by
  simpa only [terminalRead, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := anisotropicObservationTerminalSpinKernel D μ q z) (.of_forall hC)

private theorem conditionalWeightedIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z f : Ω → ℝ} (hZ : Measurable[m] Z) (hf : Integrable f P)
    {C : ℝ} (hb : ∀ ω, ‖Z ω‖ ≤ C) :
    (∫ ω, Z ω * P[f|m] ω ∂P) = ∫ ω, Z ω*f ω ∂P := by
  have he := condExp_stronglyMeasurable_mul_of_bound hm hZ.stronglyMeasurable hf C (.of_forall hb)
  trans ∫ ω, P[Z*f|m] ω ∂P
  · exact integral_congr_ae he.symm
  · exact integral_condExp hm

set_option maxHeartbeats 1000000 in
theorem nativeSpine_weighted_terminal (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) {p q : Paper.Overlap} (hpq : p ≤ q) (f : Configuration n → ℝ)
    {W G : AnisotropicObservationState n → ℝ} (hW : Measurable W) (hG : Measurable G)
    {C B : ℝ} (hWb : ∀ z, ‖W z‖ ≤ C) (hGb : ∀ z, ‖G z‖ ≤ B) :
    (∫ z, W z * (∫ y, G y * terminalRead D μ q f y ∂anisotropicObservationTransition D μ p q z)
      ∂((anisotropicObservationTransition D μ 0 p) ∘ₘ anisotropicObservationInitialLaw D μ a)) =
      ∫ ω, W (anisotropicNativeObservation D μ p ω.1) * G (anisotropicNativeObservation D μ q ω.1) * f ω.2
        ∂anisotropicMeasureSpinPathLaw D μ a := by
  let P := anisotropicMeasureSampleLaw D μ a
  let X := fun r => anisotropicNativeObservation D μ r
  let T := anisotropicObservationTransition D μ p q
  let F := G * terminalRead D μ q f
  let R := fun z => ∫ y, F y ∂T z
  let Z := fun ω => W (X p ω) * G (X q ω)
  let b := ∑ σ : Configuration n, ‖f σ‖
  have hB : 0 ≤ B := (norm_nonneg (G 0)).trans (hGb 0)
  have hfb (σ : Configuration n) : ‖f σ‖ ≤ b :=
    Finset.single_le_sum (fun τ _ => norm_nonneg (f τ)) (Finset.mem_univ σ)
  have htR := terminalRead_measurable D μ q f
  have hF : Measurable F := hG.mul htR
  have hR : Measurable R := hF.stronglyMeasurable.integral_kernel.measurable
  have hFb (z : AnisotropicObservationState n) : ‖F z‖ ≤ B*b := by
    rw [show F z = G z * terminalRead D μ q f z from rfl, norm_mul]
    exact mul_le_mul (hGb z) (terminalRead_bound D μ q hfb z) (norm_nonneg _) hB
  have hXm (r : Paper.Overlap) : Measurable (X r) := measurable_anisotropicNativeObservation D μ r
  have hXad (r : Paper.Overlap) : Measurable[anisotropicBrownianFiltration n (r:ℝ).toNNReal] (X r) :=
    adapted_anisotropicNativeObservation D μ r
  have hWad : Measurable[anisotropicBrownianFiltration n (p:ℝ).toNNReal] (W ∘ X p) :=
    hW.comp (hXad p)
  have hZad : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] Z :=
    (hWad.mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hpq)) le_rfl).mul
      (hG.comp (hXad q))
  have hZm : Measurable Z := (hW.comp (hXm p)).mul (hG.comp (hXm q))
  have hZb (ω : AnisotropicDisorderBrownianSample n) : ‖Z ω‖ ≤ C*B := by
    unfold Z
    rw [norm_mul]
    exact mul_le_mul (hWb _) (hGb _) (norm_nonneg _) ((norm_nonneg (W 0)).trans (hWb 0))
  have hFi : Integrable (F ∘ X q) P := Integrable.of_bound (hF.comp (hXm q)).aestronglyMeasurable
    (B*b) (.of_forall fun ω => hFb (X q ω))
  have hMarkov := anisotropic_native_transition_conditional_mean D μ a p q hpq F hF (B*b) hFb
  have hterm := anisotropic_terminal_continuation_conditional_mean D μ a q f
  change (∫ z, W z * R z ∂((anisotropicObservationTransition D μ 0 p) ∘ₘ
    anisotropicObservationInitialLaw D μ a)) = _
  rw [← anisotropicNativeObservation_law D μ a p]
  change (∫ z, W z * R z ∂P.map (X p)) = ∫ ω, Z ω.1*f ω.2 ∂anisotropicMeasureSpinPathLaw D μ a
  have hWR : Measurable (fun z => W z*R z) := hW.mul hR
  rw [integral_map (hXm p).aemeasurable hWR.aestronglyMeasurable]
  rw [integral_anisotropicMeasureSpinPathLaw_terminal_weight D μ a Z hZm (C*B) hZb f]
  calc
    _ = ∫ ω, W (X p ω) * P[F ∘ X q | anisotropicBrownianFiltration n (p:ℝ).toNNReal] ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hMarkov] with ω hω
      change P[F ∘ X q | anisotropicBrownianFiltration n (p:ℝ).toNNReal] ω = R (X p ω) at hω
      rw [hω]
    _ = ∫ ω, W (X p ω) * F (X q ω) ∂P := conditionalWeightedIntegral
      ((anisotropicBrownianFiltration n).le _) hWad hFi (fun ω => hWb (X p ω))
    _ = ∫ ω, Z ω * P[anisotropicTerminalObservable D μ f | anisotropicBrownianFiltration n (q:ℝ).toNNReal] ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hterm] with ω hω
      change P[anisotropicTerminalObservable D μ f | anisotropicBrownianFiltration n (q:ℝ).toNNReal] ω =
        terminalRead D μ q f (X q ω) at hω
      change W (X p ω) * (G (X q ω) * terminalRead D μ q f (X q ω)) = _
      rw [hω]
      exact (mul_assoc ..).symm
    _ = _ := conditionalWeightedIntegral ((anisotropicBrownianFiltration n).le _) hZad
      (integrable_anisotropicTerminalObservable D μ a f) hZb

theorem terminalRead_coordinate_ae (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) (q : Paper.Overlap) (i : Fin n) :
    ∀ᵐ ω ∂anisotropicMeasureSampleLaw D μ a,
      terminalRead D μ q (fun σ => Paper.spinSign (σ i)) (anisotropicNativeObservation D μ q ω) =
        anisotropicProcessMagnetization D μ q ω i := by
  have ha := anisotropic_terminal_continuation_conditional_mean D μ a q (fun σ => Paper.spinSign (σ i))
  have hb := anisotropicProcessSpinResponse_eq_condExp D μ a q i
  have he : anisotropicTerminalObservable D μ (fun σ => Paper.spinSign (σ i)) =
      anisotropicProcessSpinResponse D μ 1 i := by
    funext sample
    exact (anisotropicProcessSpinResponse_one D μ _ i).symm
  rw [he] at ha
  exact ha.symm.trans hb

theorem nativeWeightedTransition (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) {p q : Paper.Overlap} (hpq : p ≤ q)
    {W : AnisotropicDisorderBrownianSample n → ℝ}
    (hW : Measurable[anisotropicBrownianFiltration n (p:ℝ).toNNReal] W)
    {C : ℝ} (hWb : ∀ z, ‖W z‖ ≤ C) {F : AnisotropicObservationState n → ℝ}
    (hF : Measurable F) {B : ℝ} (hFb : ∀ z, ‖F z‖ ≤ B) :
    (∫ z, W z * (∫ y, F y ∂anisotropicObservationTransition D μ p q (anisotropicNativeObservation D μ p z))
      ∂anisotropicMeasureSampleLaw D μ a) =
      ∫ z, W z * F (anisotropicNativeObservation D μ q z) ∂anisotropicMeasureSampleLaw D μ a := by
  let P := anisotropicMeasureSampleLaw D μ a
  let m := anisotropicBrownianFiltration n (p:ℝ).toNNReal
  let G := fun z => F (anisotropicNativeObservation D μ q z)
  have hi : Integrable G P := Integrable.of_bound
    (hF.comp (measurable_anisotropicNativeObservation D μ q)).aestronglyMeasurable B
    (.of_forall fun z => hFb _)
  let R := fun z => ∫ y, F y ∂anisotropicObservationTransition D μ p q (anisotropicNativeObservation D μ p z)
  change (∫ z, W z * R z ∂P) = ∫ z, W z*G z ∂P
  calc
    _ = ∫ z, W z * P[G|m] z ∂P := by
      apply integral_congr_ae
      filter_upwards [anisotropic_native_transition_conditional_mean D μ a p q hpq F hF B hFb]
        with z hz
      change P[G|m] z = R z at hz
      rw [hz]
    _ = _ := conditionalWeightedIntegral (mΩ := Prod.instMeasurableSpace)
      ((anisotropicBrownianFiltration n).le _) hW hi hWb

theorem nativeWeightedTerminal (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) (q : Paper.Overlap) (f : Configuration n → ℝ)
    {W : AnisotropicDisorderBrownianSample n → ℝ}
    (hW : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] W)
    {C : ℝ} (hWb : ∀ z, ‖W z‖ ≤ C) :
    (∫ z, W z * terminalRead D μ q f (anisotropicNativeObservation D μ q z)
      ∂anisotropicMeasureSampleLaw D μ a) =
      ∫ z, W z.1 * f z.2 ∂anisotropicMeasureSpinPathLaw D μ a := by
  let P := anisotropicMeasureSampleLaw D μ a
  let m := anisotropicBrownianFiltration n (q:ℝ).toNNReal
  rw [integral_anisotropicMeasureSpinPathLaw_terminal_weight D μ a W
    (hW.mono ((anisotropicBrownianFiltration n).le _) le_rfl) C hWb f]
  calc
    _ = ∫ z, W z * P[anisotropicTerminalObservable D μ f|m] z ∂P := by
      apply integral_congr_ae
      filter_upwards [anisotropic_terminal_continuation_conditional_mean D μ a q f] with z hz
      change P[anisotropicTerminalObservable D μ f|m] z =
        terminalRead D μ q f (anisotropicNativeObservation D μ q z) at hz
      rw [hz]
    _ = _ := conditionalWeightedIntegral (mΩ := Prod.instMeasurableSpace)
      ((anisotropicBrownianFiltration n).le _) hW
      (integrable_anisotropicTerminalObservable D μ a f) hWb

set_option maxHeartbeats 1000000 in
theorem nativeSpine_three_terminal (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) {p q u : Paper.Overlap} (hpq : p ≤ q) (hqu : q ≤ u)
    (f : Configuration n → ℝ) {W G H : AnisotropicObservationState n → ℝ}
    (hW : Measurable W) (hG : Measurable G) (hH : Measurable H)
    {C B A : ℝ} (hWb : ∀ z, ‖W z‖ ≤ C) (hGb : ∀ z, ‖G z‖ ≤ B) (hHb : ∀ z, ‖H z‖ ≤ A) :
    (∫ z, W z*(∫ y, G y*(∫ x, H x*terminalRead D μ u f x ∂anisotropicObservationTransition D μ q u y)
      ∂anisotropicObservationTransition D μ p q z)
      ∂((anisotropicObservationTransition D μ 0 p) ∘ₘ anisotropicObservationInitialLaw D μ a)) =
    ∫ ω, W (anisotropicNativeObservation D μ p ω.1)*G (anisotropicNativeObservation D μ q ω.1)*
      H (anisotropicNativeObservation D μ u ω.1)*f ω.2 ∂anisotropicMeasureSpinPathLaw D μ a := by
  let P := anisotropicMeasureSampleLaw D μ a
  let X := fun p => anisotropicNativeObservation D μ p
  let F := fun x => H x*terminalRead D μ u f x
  let K := fun y => ∫ x, F x ∂anisotropicObservationTransition D μ q u y
  let J := fun y => G y*K y
  let Z := fun z => W (X p z)*G (X q z)
  let Y := fun z => Z z*H (X u z)
  let b := ∑ σ : Configuration n, ‖f σ‖
  have hC : 0 ≤ C := (norm_nonneg (W 0)).trans (hWb 0)
  have hB : 0 ≤ B := (norm_nonneg (G 0)).trans (hGb 0)
  have hA : 0 ≤ A := (norm_nonneg (H 0)).trans (hHb 0)
  have hfb (σ : Configuration n) : ‖f σ‖ ≤ b :=
    Finset.single_le_sum (fun τ _ => norm_nonneg (f τ)) (Finset.mem_univ σ)
  have hF : Measurable F := hH.mul (terminalRead_measurable D μ u f)
  have hFb (x : AnisotropicObservationState n) : ‖F x‖ ≤ A*b := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul (hHb x) (terminalRead_bound D μ u hfb x) (norm_nonneg _) hA
  have hK : Measurable K := hF.stronglyMeasurable.integral_kernel.measurable
  have hKb (y : AnisotropicObservationState n) : ‖K y‖ ≤ A*b := by
    simpa only [K, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := anisotropicObservationTransition D μ q u y) (.of_forall hFb)
  have hJ : Measurable J := hG.mul hK
  have hJb (y : AnisotropicObservationState n) : ‖J y‖ ≤ B*(A*b) := by
    unfold J
    rw [norm_mul]
    exact mul_le_mul (hGb y) (hKb y) (norm_nonneg _) hB
  have hT (x : AnisotropicObservationState n) : terminalRead D μ q (fun _ => 1) x = 1 := by
    simp only [terminalRead, integral_const, probReal_univ, one_smul]
  have hsmall := nativeSpine_weighted_terminal D μ a hpq (fun _ => 1) hW hJ hWb hJb
  simp only [hT, mul_one] at hsmall
  change (∫ z, W z * (∫ y, J y ∂anisotropicObservationTransition D μ p q z)
    ∂((anisotropicObservationTransition D μ 0 p) ∘ₘ anisotropicObservationInitialLaw D μ a)) =
    ∫ ω, Y ω.1*f ω.2 ∂anisotropicMeasureSpinPathLaw D μ a
  rw [hsmall]
  have hXm (r : Paper.Overlap) : Measurable (X r) := measurable_anisotropicNativeObservation D μ r
  have hXa (r : Paper.Overlap) : Measurable[anisotropicBrownianFiltration n (r:ℝ).toNNReal] (X r) :=
    adapted_anisotropicNativeObservation D μ r
  have hZa : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] Z :=
    ((hW.comp (hXa p)).mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hpq)) le_rfl).mul
      (hG.comp (hXa q))
  have hZb (z : AnisotropicDisorderBrownianSample n) : ‖Z z‖ ≤ C*B := by
    unfold Z
    rw [norm_mul]
    exact mul_le_mul (hWb _) (hGb _) (norm_nonneg _) hC
  have hYa : Measurable[anisotropicBrownianFiltration n (u:ℝ).toNNReal] Y :=
    (hZa.mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hqu)) le_rfl).mul (hH.comp (hXa u))
  have hYb (z : AnisotropicDisorderBrownianSample n) : ‖Y z‖ ≤ C*B*A := by
    unfold Y
    rw [norm_mul]
    exact mul_le_mul (hZb z) (hHb _) (norm_nonneg _) (mul_nonneg hC hB)
  have hM : Measurable (fun z => W (X p z)*J (X q z)) := (hW.comp (hXm p)).mul (hJ.comp (hXm q))
  rw [integral_anisotropicMeasureSpinPathLaw_sample D μ a _ hM]
  calc
    _ = ∫ z, Z z * K (X q z) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      change W (X p z)*(G (X q z)*K (X q z)) = W (X p z)*G (X q z)*K (X q z)
      exact (mul_assoc ..).symm
    _ = ∫ z, Z z * F (X u z) ∂P := nativeWeightedTransition D μ a hqu hZa hZb hF hFb
    _ = ∫ z, Y z * terminalRead D μ u f (X u z) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      change Z z*(H (X u z)* terminalRead D μ u f (X u z)) = _
      exact (mul_assoc ..).symm
    _ = _ := nativeWeightedTerminal D μ a u f hYa hYb

end
end SKSharp.Thermal
