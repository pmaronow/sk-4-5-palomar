module
public import ShortThermalCompactThree
public import HeatNamedReadout

@[expose] public section

open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Thermal

variable {n : ℕ} {X : Type}

def threeSpineRead (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (p q u : ClockLevel) (A : Multiset X) (U Q P : CompactForestShape X)
    (r : forestClocks U) (t : forestClocks Q) (s : forestClocks P)
    (F : Outcome (Configuration n) (threeSpineShape A U Q P) → ℝ)
    (ω : AnisotropicDisorderBrownianSample n × Configuration n) : ℝ :=
  ∫ yP, ∫ yQ, ∫ yU, F (((ω.2,yU),yQ),yP)
    ∂forestKernel D μ u U r (anisotropicNativeObservation D μ u ω.1)
    ∂forestKernel D μ q Q t (anisotropicNativeObservation D μ q ω.1)
    ∂forestKernel D μ p P s (anisotropicNativeObservation D μ p ω.1)

theorem threeSpineRead_tensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (p q u : ClockLevel) (A : Multiset X) (U Q P : CompactForestShape X)
    (r : forestClocks U) (t : forestClocks Q) (s : forestClocks P)
    (F : X → Configuration n → ℝ) (ω : AnisotropicDisorderBrownianSample n × Configuration n) :
    threeSpineRead D μ p q u A U Q P r t s (tensor F (threeSpineShape A U Q P)) ω =
    sideRead D μ p F P s (anisotropicNativeObservation D μ p ω.1) *
      sideRead D μ q F Q t (anisotropicNativeObservation D μ q ω.1) *
      sideRead D μ u F U r (anisotropicNativeObservation D μ u ω.1) *
      ((A.map (fun x => F x ω.2)).prod) := by
  unfold threeSpineRead sideRead
  have he (yP : ForestOutcome (Configuration n) P) (yQ : ForestOutcome (Configuration n) Q)
      (yU : ForestOutcome (Configuration n) U) :
    tensor F (threeSpineShape A U Q P) (((ω.2,yU),yQ),yP) =
      (((A.map (fun x => F x ω.2)).prod * forestTensor F U yU) * forestTensor F Q yQ) *
        forestTensor F P yP := rfl
  simp_rw [he,integral_mul_const,integral_const_mul]
  ring

theorem threeSpineRead_sum (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (p q u : ClockLevel) (A : Multiset X) (U Q P : CompactForestShape X)
    (r : forestClocks U) (t : forestClocks Q) (s : forestClocks P)
    {J : Type} (J₀ : Finset J) (a : J → ℝ)
    (F : J → Outcome (Configuration n) (threeSpineShape A U Q P) → ℝ)
    (ω : AnisotropicDisorderBrownianSample n × Configuration n) :
    (∑ j ∈ J₀, a j*threeSpineRead D μ p q u A U Q P r t s (F j) ω) =
      threeSpineRead D μ p q u A U Q P r t s (fun z => ∑ j ∈ J₀, a j*F j z) ω := by
  let _ := forestOutcomeSingleton (S := Configuration n) U
  let _ := forestOutcomeSingleton (S := Configuration n) Q
  let _ := forestOutcomeSingleton (S := Configuration n) P
  let _ := forestKernel_markov D μ u U r
  let _ := forestKernel_markov D μ q Q t
  let _ := forestKernel_markov D μ p P s
  unfold threeSpineRead
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  filter_upwards [] with yP
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  filter_upwards [] with yQ
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem threeSpine_joint (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    {p q u : ClockLevel} (hpq : p≤q) (hqu : q≤u) (A : Multiset X) (U Q P : CompactForestShape X)
    (r : forestClocks U) (t : forestClocks Q) (s : forestClocks P)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ x∈M, (shapeLabels (threeSpineShape A U Q P)).count x=1) :
    let S := threeSpineShape A U Q P
    (∫ z, F (readNames M S z) ∂spinLaw D μ a S (threeSpineClocks p q u r t s)) =
      ∫ ω, threeSpineRead D μ p q u A U Q P r t s (fun z => F (readNames M S z)) ω
        ∂anisotropicMeasureSpinPathLaw D μ a := by
  let S := threeSpineShape A U Q P
  let ν := anisotropicMeasureSpinPathLaw D μ a
  let 𝓟 := spinLaw D μ a S (threeSpineClocks p q u r t s)
  let Φ (v : Assignment (Configuration n) M) := indicatorObs (fun _ _ => 1) M v
  let Read := threeSpineRead D μ p q u A U Q P r t s
  let _ := spinLaw_probability D μ a S (threeSpineClocks p q u r t s)
  let _ : IsProbabilityMeasure ν := inferInstance
  change (∫ z, F (readNames M S z) ∂𝓟) = ∫ ω, Read (fun z => F (readNames M S z)) ω ∂ν
  have h (v : Assignment (Configuration n) M) :
      (∫ z, tensor (Φ v) S z ∂𝓟) = ∫ ω, Read (tensor (Φ v) S) ω ∂ν := by
    exact (threeSpine_tensor D μ a hpq hqu (Φ v) A U Q P r t s).trans
      (integral_congr_ae (.of_forall fun ω => (threeSpineRead_tensor D μ p q u A U Q P r t s (Φ v) ω).symm))
  have hi (v : Assignment (Configuration n) M) : Integrable (Read (tensor (Φ v) S)) ν := by
    change Integrable (fun ω => threeSpineRead D μ p q u A U Q P r t s (tensor (Φ v) (threeSpineShape A U Q P)) ω) ν
    simp_rw [threeSpineRead_tensor]
    let Z (b : ClockLevel) (L : CompactForestShape X) (c : forestClocks L)
        (ω : AnisotropicDisorderBrownianSample n × Configuration n) :=
      sideRead D μ b (Φ v) L c (anisotropicNativeObservation D μ b ω.1)
    let f (ω : AnisotropicDisorderBrownianSample n × Configuration n) := (A.map (fun x => Φ v x ω.2)).prod
    have hm (b : ClockLevel) (L : CompactForestShape X) (c : forestClocks L) : Measurable (Z b L c) :=
      (sideRead_measurable D μ b (Φ v) L c).comp ((measurable_anisotropicNativeObservation D μ b).comp measurable_fst)
    have hF : Measurable f := (measurable_of_finite (fun σ : Configuration n => (A.map fun x => Φ v x σ).prod)).comp measurable_snd
    let C (L : CompactForestShape X) := ∑ σ : ForestOutcome (Configuration n) L, ‖forestTensor (Φ v) L σ‖
    let B := ∑ σ : Configuration n, ‖(A.map fun x => Φ v x σ).prod‖
    refine Integrable.of_bound ((((hm p P s).mul (hm q Q t)).mul (hm u U r)).mul hF).aestronglyMeasurable
      (C P*C Q*C U*B) (.of_forall fun ω => ?_)
    have hc (L : CompactForestShape X) : 0≤C L := by unfold C; positivity
    have hf : ‖f ω‖ ≤ B := Finset.single_le_sum
      (f := fun σ => ‖(A.map (fun x => Φ v x σ)).prod‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ ω.2)
    rw [norm_mul,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (sideRead_bound D μ p (Φ v) P s _)
      (sideRead_bound D μ q (Φ v) Q t _) (norm_nonneg _) (hc P)) (sideRead_bound D μ u (Φ v) U r _)
        (norm_nonneg _) (mul_nonneg (hc P) (hc Q))) hf (norm_nonneg _) (by positivity [hc])
  rw [← joint_integral M F S 𝓟 hM]
  have hSum : (∑ v, F v * ∫ z, tensor (Φ v) S z ∂𝓟) = ∑ v, F v * ∫ ω, Read (tensor (Φ v) S) ω ∂ν :=
    Finset.sum_congr rfl (fun v _ => congrArg (F v * ·) (h v))
  rw [hSum]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun v _ => (hi v).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [threeSpineRead_sum]
  congr 1
  funext z
  exact sum_indicator_tensor M F S z hM

end
end SKSharp.Heat
