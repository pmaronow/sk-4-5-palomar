module
public import SKUpper.Marked.MovingBindingV3

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace SKUpper

theorem rawPayingSignedLaw_map
    {I Y B : Type} [MeasurableSpace I] [MeasurableSpace Y] [MeasurableSpace B]
    (μ : Measure I) (P : PayingHistory Y B) (record : I → Y) (c : I → ℝ)
    (hrecord : Measurable record) (hcoefficient : Measurable P.coefficient)
    (hlaw : μ.map record = P.law) (hc : Integrable c μ)
    (hsign : c =ᵐ[μ] P.coefficient ∘ record) :
    (μ.withDensityᵥ c).map record = P.law.withDensityᵥ P.coefficient := by
  have hNative : Integrable P.coefficient P.law := by
    rw [← hlaw]
    exact (integrable_map_measure hcoefficient.aestronglyMeasurable hrecord.aemeasurable).2
      (hc.congr hsign)
  apply VectorMeasure.ext
  intro s hs
  rw [VectorMeasure.map_apply _ hrecord hs, withDensityᵥ_apply hc (hrecord hs),
    withDensityᵥ_apply hNative hs, ← hlaw,
    setIntegral_map hs hcoefficient.aestronglyMeasurable hrecord.aemeasurable]
  exact integral_congr_ae (ae_restrict_of_ae hsign)

theorem rawPayingProductIntegral_eq_chart
    {I Y Ω B : Type} [MeasurableSpace I] [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure I) (Q : Measure Ω) (P : PayingHistory Y B) (record : I → Y) (c : I → ℝ)
    (readout : I → Ω → B × ℝ × ℝ)
    (hrecord : Measurable record) (hcoefficient : Measurable P.coefficient)
    (hlaw : μ.map record = P.law) (hsign : c =ᵐ[μ] P.coefficient ∘ record)
    (hread : ∀ᵐ i ∂μ, Measurable (readout i) ∧ Q.map (readout i) = P.testLaw (record i)) :
    (∫ i, c i * (∫ x, (readout i x).2.1 * (readout i x).2.2 ∂Q) ∂μ) =
      ∫ y, P.coefficient y * (∫ z, z.2.1 * z.2.2 ∂P.testLaw y) ∂P.law := by
  let product := fun z : B × ℝ × ℝ => z.2.1 * z.2.2
  have hp : Measurable product := measurable_snd.fst.mul measurable_snd.snd
  let κ : Kernel Y (B × ℝ × ℝ) :=
    ⟨P.testLaw, Measure.measurable_of_measurable_coe _ P.measurableTestLaw⟩
  let value := fun y => P.coefficient y * (∫ z, product z ∂P.testLaw y)
  have hvalue : Measurable value :=
    hcoefficient.mul (hp.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hchart : (fun i => c i * (∫ x, product (readout i x) ∂Q)) =ᵐ[μ]
      fun i => value (record i) := by
    filter_upwards [hread, hsign] with i h hci
    rw [hci]
    congr 1
    rw [← integral_map h.1.aemeasurable hp.aestronglyMeasurable, h.2]
  change (∫ i, c i * (∫ x, product (readout i x) ∂Q) ∂μ) = ∫ y, value y ∂P.law
  rw [integral_congr_ae hchart, ← hlaw]
  exact (integral_map hrecord.aemeasurable hvalue.aestronglyMeasurable).symm

end SKUpper
