module
public import ShortMixedAnchorRetime

@[expose] public section

open MeasureTheory Set Filter Paper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape
variable {X I : Type} {n : ℕ} {l : Filter I} [l.IsCountablyGenerated]

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

mutual
  theorem tensor_norm_le_one (F : X → Configuration n → ℝ) (hF : ∀ x σ,‖F x σ‖≤1)
      (T : CompactShape X) (σ : Outcome (Configuration n) T) : ‖tensor F T σ‖≤1 := by
    cases T with
    | leaf A =>
      change ‖(A.map (fun x => F x σ)).prod‖≤1
      induction A using Multiset.induction_on with
      | empty => simp
      | cons x A ih =>
        rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
        exact (mul_le_mul (hF x σ) (ih σ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    | fork P => exact forestTensor_norm_le_one F hF P σ
  termination_by structural T

  theorem forestTensor_norm_le_one (F : X → Configuration n → ℝ) (hF : ∀ x σ,‖F x σ‖≤1)
      (P : CompactForestShape X) (σ : ForestOutcome (Configuration n) P) : ‖forestTensor F P σ‖≤1 := by
    cases P with
    | nil => simp [forestTensor]
    | cons T P =>
      rw [forestTensor,norm_mul]
      exact (mul_le_mul (tensor_norm_le_one F hF T σ.1) (forestTensor_norm_le_one F hF P σ.2)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  termination_by structural P
end

theorem conditionalForestTensor_norm_le_one (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (hF : ∀ x σ,‖F x σ‖≤1) (a : ClockLevel)
    (A : CompactForest X) (s : AnisotropicObservationState n) : ‖conditionalForestTensor D μ F a A s‖≤1 := by
  let P := (forestShapeOf A).1
  let q := (forestShapeOf A).2
  let _ := forestKernel_markov D μ a P q
  rw [← realize_forestShapeOf A,conditionalForestTensor_eq]
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := forestKernel D μ a P q s) (.of_forall (forestTensor_norm_le_one F hF P))

theorem conditionalForestTensor_retime_tendsto (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (A : CompactForest X) (a : ClockLevel) (ω : AnisotropicDisorderBrownianSample n)
    {f : I → ClockLevel → ClockLevel} {g : ClockLevel → ClockLevel}
    (h : ∀ q,Tendsto (fun k => f k q) l (𝓝 (g q)))
    (hA : ∀ k,(A.retimeClocks (f k)).forward (f k a)) (hG : (A.retimeClocks g).forward (g a)) :
    Tendsto (fun k => conditionalForestTensor D μ F (f k a) (A.retimeClocks (f k))
      (anisotropicNativeObservation D μ (f k a) ω)) l
      (𝓝 (conditionalForestTensor D μ F (g a) (A.retimeClocks g) (anisotropicNativeObservation D μ (g a) ω))) := by
  let P := (forestShapeOf A).1
  let q := (forestShapeOf A).2
  let V (b : ClockLevel → ClockLevel) := mapForestClocks b P q
  have hClock (b : ClockLevel → ClockLevel) (hb : (A.retimeClocks b).forward (b a)) : forestClockOrdered (b a) P (V b) := by
    change forestClockOrdered (b a) (forestShapeOf (A.retimeClocks b)).1 (forestShapeOf (A.retimeClocks b)).2 at hb
    rw [retime_forestShape] at hb
    exact hb
  let _ := forestOutcomeSingleton (S := Configuration n) P
  have hK (b : ClockLevel → ClockLevel) :
    conditionalForestTensor D μ F (b a) (A.retimeClocks b) (anisotropicNativeObservation D μ (b a) ω) =
      ∑ y : ForestOutcome (Configuration n) P, atomMass (forestKernel D μ (b a) P (V b)) y
        (anisotropicNativeObservation D μ (b a) ω)*forestTensor F P y := by
    have e : A.retimeClocks b=realizeForest P (V b) :=
      ((realize_mapForestClocks_retime b P q).trans (congrArg (CompactForest.retimeClocks b) (realize_forestShapeOf A))).symm
    let _ := forestKernel_markov D μ (b a) P (V b)
    rw [e,conditionalForestTensor_eq,integral_fintype Integrable.of_finite]
    rfl
  simp_rw [hK]
  have ht (y : ForestOutcome (Configuration n) P) :
      Tendsto (fun k => atomMass (forestKernel D μ (f k a) P (V (f k))) y
        (anisotropicNativeObservation D μ (f k a) ω)) l
        (𝓝 (atomMass (forestKernel D μ (g a) P (V g)) y (anisotropicNativeObservation D μ (g a) ω))) :=
    forestKernel_mass_tendsto D tendsto_const_nhds ω.1 (h a) P (forestClockTendsto_retime P q h)
      (fun k => hClock (f k) (hA k)) (hClock g hG)
      ((continuous_nativeState_time D μ ω).continuousAt.tendsto.comp (h a)) y
  exact tendsto_finsetSum _ (fun y _ => (ht y).mul tendsto_const_nhds)

theorem Spine.nativeWeight_norm_le_one (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (hF : ∀ x σ,‖F x σ‖≤1) (S : Spine X)
    (ω : AnisotropicDisorderBrownianSample n) : ‖S.nativeWeight D μ F ω‖≤1 := by
  induction S with
  | hole => simp [Spine.nativeWeight]
  | fork q L S R ih =>
    change ‖conditionalForestTensor D μ F q L (anisotropicNativeObservation D μ q ω) *
      conditionalForestTensor D μ F q R (anisotropicNativeObservation D μ q ω)*S.nativeWeight D μ F ω‖≤1
    rw [norm_mul,norm_mul]
    exact (mul_le_mul ((mul_le_mul (conditionalForestTensor_norm_le_one D μ F hF q L _)
      (conditionalForestTensor_norm_le_one D μ F hF q R _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      ih (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem Spine.nativeWeight_retime_tendsto (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (S : Spine X) (ω : AnisotropicDisorderBrownianSample n)
    {f : I → ClockLevel → ClockLevel} {g : ClockLevel → ClockLevel} (h : ∀ q,Tendsto (fun k => f k q) l (𝓝 (g q)))
    (hS : ∀ k,(S.retimeClocks (f k)).sideOrdered) (hG : (S.retimeClocks g).sideOrdered) :
    Tendsto (fun k => (S.retimeClocks (f k)).nativeWeight D μ F ω) l (𝓝 ((S.retimeClocks g).nativeWeight D μ F ω)) := by
  induction S with
  | hole => exact tendsto_const_nhds
  | fork q L S R ih =>
    have hL (k : I) : (L.retimeClocks (f k)).forward (f k q) := (hS k).1
    have hR (k : I) : (R.retimeClocks (f k)).forward (f k q) := (hS k).2.1
    have hL' : (L.retimeClocks g).forward (g q) := hG.1
    have hR' : (R.retimeClocks g).forward (g q) := hG.2.1
    have eL := conditionalForestTensor_retime_tendsto D μ F L q ω h hL hL'
    have eR := conditionalForestTensor_retime_tendsto D μ F R q ω h hR hR'
    exact (eL.mul eR).mul (ih (fun k => (hS k).2.2) hG.2.2)

theorem Spine.anchoredTensor_retime_tendsto (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (A : Multiset X) (F : X → Configuration n → ℝ) (hF : ∀ x σ,‖F x σ‖≤1)
    (W : AnisotropicDisorderBrownianSample n → ℝ) (hW : Measurable W) (C : ℝ) (hC : ∀ ω,‖W ω‖≤C)
    {f : I → ClockLevel → ClockLevel} {g : ClockLevel → ClockLevel}
    (h : ∀ q,Tendsto (fun k => f k q) l (𝓝 (g q)))
    (hS : ∀ k,(S.retimeClocks (f k)).sideOrdered) (hG : (S.retimeClocks g).sideOrdered) :
    Tendsto (fun k => (S.retimeClocks (f k)).anchoredTensor D μ s A F W) l
      (𝓝 ((S.retimeClocks g).anchoredTensor D μ s A F W)) := by
  unfold Spine.anchoredTensor
  let ν := anisotropicMeasureSpinPathLaw D μ s
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (anisotropicMeasureSpinPathLaw D μ s))
  let G (ω : AnisotropicDisorderBrownianSample n × Configuration n) := W ω.1*(A.map fun x => F x ω.2).prod
  have hM : Measurable G := (hW.comp measurable_fst).mul
    ((measurable_of_finite (fun z : Configuration n => (A.map fun x => F x z).prod)).comp measurable_snd)
  have hB (ω : _) : ‖G ω‖≤C := by
    change ‖W ω.1*((A.map fun x => F x ω.2).prod)‖≤C
    rw [norm_mul]
    exact (mul_le_mul (hC _) (tensor_norm_le_one F hF (.leaf A) ω.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hC ω.1))).trans_eq (mul_one _)
  have hTarget (b : ClockLevel → ClockLevel) :
      (∫ ω, W ω.1*((A.map fun x => F x ω.2).prod*(S.retimeClocks b).nativeWeight D μ F ω.1) ∂ν) =
        ∫ ω, G ω*(S.retimeClocks b).nativeWeight D μ F ω.1 ∂ν := by
    exact integral_congr_ae (.of_forall fun ω => (mul_assoc _ _ _).symm)
  change Tendsto (fun k => ∫ ω, W ω.1*((A.map fun x => F x ω.2).prod*(S.retimeClocks (f k)).nativeWeight D μ F ω.1) ∂ν) l
    (𝓝 (∫ ω, W ω.1*((A.map fun x => F x ω.2).prod*(S.retimeClocks g).nativeWeight D μ F ω.1) ∂ν))
  rw [show (fun k => ∫ ω, W ω.1*((A.map fun x => F x ω.2).prod*(S.retimeClocks (f k)).nativeWeight D μ F ω.1) ∂ν) =
    (fun k => ∫ ω, G ω*(S.retimeClocks (f k)).nativeWeight D μ F ω.1 ∂ν) from funext fun k => hTarget (f k),hTarget g]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun k => (hM.mul (((S.retimeClocks (f k)).nativeWeight_measurable D μ F).comp measurable_fst)).aestronglyMeasurable)
    (.of_forall fun k => .of_forall fun z => (norm_mul _ _).trans_le
      ((mul_le_mul (hB z) ((S.retimeClocks (f k)).nativeWeight_norm_le_one D μ F hF z.1) (norm_nonneg _)
        ((norm_nonneg _).trans (hC z.1))).trans_eq (mul_one _))) (integrable_const C)
  exact .of_forall fun ω => tendsto_const_nhds.mul (S.nativeWeight_retime_tendsto D μ F ω.1 h hS hG)

end
end SKSharp.Heat
