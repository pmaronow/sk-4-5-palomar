module
public import SX.Move.Statements.Stamps

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.CompactShape SKSharp.Heat.MarkedNames

namespace SKSharp.Move.Proofs

noncomputable section

private theorem integral_add_outcome {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (a : ℝ) (t : CompactShape X) (q : clocks t)
    (f g : Outcome (Configuration n) t → ℝ) :
    ∫ σ, (f σ + g σ) ∂(spinLaw D μ a t q) =
      ∫ σ, f σ ∂(spinLaw D μ a t q) + ∫ σ, g σ ∂(spinLaw D μ a t q) := by
  let _ := outcomeSingleton (S := Configuration n) t
  have _ := spinLaw_probability D μ a t q
  exact integral_add Integrable.of_finite Integrable.of_finite

private theorem endpointValue_add {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (a : ℝ) (φ : ClockLevel → ClockLevel)
    (F₁ F₂ : EndpointObservable n X) (T : CompactTree X) :
    endpointValue D μ a φ (fun t q σ => F₁ t q σ + F₂ t q σ) T =
      endpointValue D μ a φ F₁ T + endpointValue D μ a φ F₂ T := by
  unfold endpointValue
  exact integral_add_outcome D μ a _ _ _ _

private theorem endpointValue_smul {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (a : ℝ) (φ : ClockLevel → ClockLevel) (c : ℝ)
    (F : EndpointObservable n X) (T : CompactTree X) :
    endpointValue D μ a φ (fun t q σ => c * F t q σ) T =
      c * endpointValue D μ a φ F T := by
  unfold endpointValue
  exact integral_const_mul _ _

private theorem pairObservable_add {O : Type} (D : Trial)
    (G₁ G₂ : (O → Configuration D.N) → ℝ) (i : ℕ) :
    pairObservable D (G₁ + G₂) i =
      fun t q σ => pairObservable D G₁ i t q σ + pairObservable D G₂ i t q σ := by
  funext t q σ
  simp only [pairObservable, Pi.add_apply, mul_add]

private theorem pairObservable_smul {O : Type} (D : Trial) (c : ℝ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    pairObservable D (c • G) i = fun t q σ => c * pairObservable D G i t q σ := by
  funext t q σ
  simp only [pairObservable, Pi.smul_apply, smul_eq_mul]
  ring

private theorem clipped_add {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G₁ G₂ : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O)) :
    SKSharp.Heat.Sites.clipped D ht (G₁ + G₂) i T =
      SKSharp.Heat.Sites.clipped D ht G₁ i T + SKSharp.Heat.Sites.clipped D ht G₂ i T := by
  unfold SKSharp.Heat.Sites.clipped
  rw [pairObservable_add]
  exact endpointValue_add _ _ _ _ _ _ _

private theorem clipped_smul {O : Type} (D : Trial) (ht : 0 < D.ρ) (c : ℝ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O)) :
    SKSharp.Heat.Sites.clipped D ht (c • G) i T =
      c * SKSharp.Heat.Sites.clipped D ht G i T := by
  unfold SKSharp.Heat.Sites.clipped
  rw [pairObservable_smul]
  exact endpointValue_smul _ _ _ _ _ _ _

private theorem scalarClockResponse_add {O : Type} (D : Trial) (clock : WeakClock D)
    (ht : 0 < D.ρ) (G₁ G₂ : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O)) :
    SKSharp.Heat.Sites.scalarClockResponse D clock ht (G₁ + G₂) i T =
      SKSharp.Heat.Sites.scalarClockResponse D clock ht G₁ i T +
        SKSharp.Heat.Sites.scalarClockResponse D clock ht G₂ i T := by
  unfold SKSharp.Heat.Sites.scalarClockResponse
  split_ifs with h
  · exact clipped_add D ht G₁ G₂ i _
  · rw [add_zero]

private theorem scalarClockResponse_smul {O : Type} (D : Trial) (clock : WeakClock D)
    (ht : 0 < D.ρ) (c : ℝ) (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O)) :
    SKSharp.Heat.Sites.scalarClockResponse D clock ht (c • G) i T =
      c * SKSharp.Heat.Sites.scalarClockResponse D clock ht G i T := by
  unfold SKSharp.Heat.Sites.scalarClockResponse
  split_ifs with h
  · exact clipped_smul D ht c G i _
  · rw [mul_zero]

private theorem scalarLinearTest_add {O : Type} (D : Trial) (clock : WeakClock D)
    (ht : 0 < D.ρ) (G₁ G₂ : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ)
    (μ : Paper.ParisiMeasure) (U : CompactTree (Name O)) :
    SKSharp.Heat.Sites.scalarLinearTest D clock ht (G₁ + G₂) a b i μ U =
      SKSharp.Heat.Sites.scalarLinearTest D clock ht G₁ a b i μ U +
        SKSharp.Heat.Sites.scalarLinearTest D clock ht G₂ a b i μ U := by
  unfold SKSharp.Heat.Sites.scalarLinearTest
  rw [scalarClockResponse_add]
  ring

private theorem scalarLinearTest_smul {O : Type} (D : Trial) (clock : WeakClock D)
    (ht : 0 < D.ρ) (c : ℝ) (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ)
    (μ : Paper.ParisiMeasure) (U : CompactTree (Name O)) :
    SKSharp.Heat.Sites.scalarLinearTest D clock ht (c • G) a b i μ U =
      c * SKSharp.Heat.Sites.scalarLinearTest D clock ht G a b i μ U := by
  unfold SKSharp.Heat.Sites.scalarLinearTest
  rw [scalarClockResponse_smul]
  ring

private theorem scalarLinearDerivativeTest_add {O : Type} (D : Trial) (clock : WeakClock D)
    (ht : 0 < D.ρ) (G₁ G₂ : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ)
    (μ : Paper.ParisiMeasure) (U : CompactTree (Name O)) :
    SKSharp.Heat.Sites.scalarLinearDerivativeTest D clock ht (G₁ + G₂) a b i j μ U =
      SKSharp.Heat.Sites.scalarLinearDerivativeTest D clock ht G₁ a b i j μ U +
        SKSharp.Heat.Sites.scalarLinearDerivativeTest D clock ht G₂ a b i j μ U := by
  unfold SKSharp.Heat.Sites.scalarLinearDerivativeTest
  rw [scalarClockResponse_add]
  ring

private theorem scalarLinearDerivativeTest_smul {O : Type} (D : Trial) (clock : WeakClock D)
    (ht : 0 < D.ρ) (c : ℝ) (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ)
    (μ : Paper.ParisiMeasure) (U : CompactTree (Name O)) :
    SKSharp.Heat.Sites.scalarLinearDerivativeTest D clock ht (c • G) a b i j μ U =
      c * SKSharp.Heat.Sites.scalarLinearDerivativeTest D clock ht G a b i j μ U := by
  unfold SKSharp.Heat.Sites.scalarLinearDerivativeTest
  rw [scalarClockResponse_smul]
  ring

private theorem moveStampCharge_add {O : Type} (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D)
    (a b : O) (second : Bool) (G₁ G₂ : (O → Configuration D.N) → ℝ)
    (U : CompactTree (Name O)) :
    SKSharp.moveStampCharge D ht hc a b second (G₁ + G₂) U =
      SKSharp.moveStampCharge D ht hc a b second G₁ U +
        SKSharp.moveStampCharge D ht hc a b second G₂ U := by
  unfold SKSharp.moveStampCharge
  dsimp only
  split_ifs
  · exact scalarLinearDerivativeTest_add D hc ht G₁ G₂ a b 0 1 _ _
  · exact scalarLinearTest_add D hc ht G₁ G₂ a b 0 _ _

private theorem moveStampCharge_smul {O : Type} (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D)
    (a b : O) (second : Bool) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (U : CompactTree (Name O)) :
    SKSharp.moveStampCharge D ht hc a b second (c • G) U =
      c * SKSharp.moveStampCharge D ht hc a b second G U := by
  unfold SKSharp.moveStampCharge
  dsimp only
  split_ifs
  · exact scalarLinearDerivativeTest_smul D hc ht c G a b 0 1 _ _
  · exact scalarLinearTest_smul D hc ht c G a b 0 _ _

end

public theorem StampChargeLinear : SKSharp.MoveStampChargeLinearStatement := by
  intro D ht hc O a b second
  exact ⟨fun G₁ G₂ => funext fun U => moveStampCharge_add D ht hc a b second G₁ G₂ U,
    fun c G => funext fun U => moveStampCharge_smul D ht hc a b second c G U⟩

end SKSharp.Move.Proofs
