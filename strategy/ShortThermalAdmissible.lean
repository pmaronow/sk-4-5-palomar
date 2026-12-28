module
public import WeakClock
public import ShortThermalLaterCharge
public import SitesRestore

@[expose] public section

open MeasureTheory Set Filter Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar SKSharp.Heat.Sites
open scoped Classical Topology

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem admissible_sub {X : Type} {f g : CompactTree X → ℝ} (hf : Admissible f) (hg : Admissible g) :
    Admissible (fun T => f T - g T) := by
  obtain ⟨C,hC,hf'⟩ := hf.bdd
  obtain ⟨E,hE,hg'⟩ := hg.bdd
  exact ⟨fun t => (hf.meas t).sub (hg.meas t), ⟨C+E,add_nonneg hC hE,
    fun T => (norm_sub_le _ _).trans (add_le_add (hf' T) (hg' T))⟩⟩

def fixedScalarObservable (keep : FourNames → Bool) : EndpointObservable 1 FourNames :=
  fun t _ σ => ((shapeLabels t).map (fun x => selectedScalarFeature keep x (readName t σ x))).prod

theorem fixedScalarObservable_abs_le (keep : FourNames → Bool) (t : CompactShape FourNames)
    (q : clocks t) (σ : Outcome (Configuration 1) t) : ‖fixedScalarObservable keep t q σ‖ ≤ 1 := by
  unfold fixedScalarObservable
  have h (x : FourNames) : ‖selectedScalarFeature keep x (readName t σ x)‖ = 1 := by
    cases hx : keep x <;> cases hs : readName t σ x 0 <;> simp [selectedScalarFeature,hx,hs,Paper.spinSign]
  generalize shapeLabels t = A
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih => simpa only [Multiset.map_cons,Multiset.prod_cons,norm_mul,h x,one_mul] using ih

theorem scalarNamedMoment_eq_endpoint (D : Trial) (h : WeakClock D)
    (T : CompactTree FourNames) (keep : FourNames → Bool) :
    scalarNamedMoment (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
      (Rearranged.restore (varianceMap D) 0 T) keep =
      endpointValue (scalarRestartSpinModel (thermalBeta D) (thermalBeta_pos D h)) (imageProfile D) D.s
        (varianceMap D) (fixedScalarObservable keep) T := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  have e : T = CompactShape.realize t q := (realize_shapeOf T).symm
  rw [e,Rearranged.restore_realize,endpointValue_realize,scalarNamedMoment,CompactTree.namedEval_realize]
  simp only [scalarNamedProduct,labels_realize,fixedScalarObservable]

theorem scalarThermalMoment_admissible (D : Trial) (h : WeakClock D) (keep : FourNames → Bool) :
    Admissible (fun T => scalarNamedMoment (thermalBeta D) (thermalBeta_pos D h) (imageProfile D) D.s
      (Rearranged.restore (varianceMap D) 0 T) keep) := by
  simp_rw [scalarNamedMoment_eq_endpoint D h]
  obtain ⟨hc,hm,h₀,_⟩ := CompactRow.trialVarianceClock_properties D h
  exact Sites.Admissible.endpoint (μ := imageProfile D) (scalarRestartSpinModel (thermalBeta D) (thermalBeta_pos D h)) D.s _ hm.monotone h₀ hc _ (fun _ _ => continuous_const)
    zero_le_one (fun t q σ => by simpa only [← Real.norm_eq_abs] using fixedScalarObservable_abs_le keep t q σ)

theorem sixNameScalarCovariance_admissible (D : Trial) (h : WeakClock D) (a b x y : FourNames) :
    Admissible (fun T => sixNameScalarCovariance D h T a b x y) :=
  admissible_sub (scalarThermalMoment_admissible D h _)
    ((scalarThermalMoment_admissible D h _).mul (scalarThermalMoment_admissible D h _))

def physicalResponseObservable (D : Trial) : EndpointObservable D.N FourNames :=
  fun t q σ => if coincide 4 5 t then 0 else
    thermalSpinTest (expectedSelfOverlap D ((CompactShape.realize t q).sharedLevel 4 5)) (readName t σ)

theorem physicalResponseObservable_continuous (D : Trial) (t : CompactShape FourNames)
    (σ : Outcome (Configuration D.N) t) :
    Continuous (fun q => physicalResponseObservable D t q σ) := by
  have h : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold physicalResponseObservable
  split
  · exact continuous_const
  · unfold thermalSpinTest
    exact (continuous_const.sub (h.comp (continuous_sharedLevel 4 5 t))).mul continuous_const

theorem physicalResponseObservable_abs_le (D : Trial) (t : CompactShape FourNames)
    (q : clocks t) (σ : Outcome (Configuration D.N) t) : ‖physicalResponseObservable D t q σ‖ ≤ 4 := by
  let z := readName t σ
  have hO (i j : FourNames) : |overlap D.N (z i) (z j)| ≤ 1 :=
    SpinGlass.Targets.abs_overlap_le_one D.positiveSize _ _
  have hg := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) ((CompactShape.realize t q).sharedLevel 4 5)
  have hg' : |expectedSelfOverlap D ((CompactShape.realize t q).sharedLevel 4 5)| ≤ 1 :=
    (abs_of_nonneg hg.1).trans_le hg.2
  unfold physicalResponseObservable
  split_ifs
  · simp
  · rw [Real.norm_eq_abs]
    change |(overlap D.N (z 4) (z 5)-expectedSelfOverlap D ((CompactShape.realize t q).sharedLevel 4 5)) *
      (overlap D.N (z 0) (z 2)-overlap D.N (z 3) (z 2))| ≤ 4
    rw [abs_mul]
    have a : |overlap D.N (z 4) (z 5)-expectedSelfOverlap D ((CompactShape.realize t q).sharedLevel 4 5)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [hO 4 5,hg'])
    have b : |overlap D.N (z 0) (z 2)-overlap D.N (z 3) (z 2)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [hO 0 2,hO 3 2])
    exact (mul_le_mul a b (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

def clippedPhysicalResponse (D : Trial) (ht : 0 < D.ρ) (T : CompactTree FourNames) : ℝ :=
  endpointValue (trialCompleted D ht) D.profile.val D.s id (physicalResponseObservable D) T

theorem clippedPhysicalResponse_admissible (D : Trial) (ht : 0 < D.ρ) :
    Admissible (clippedPhysicalResponse D ht) :=
  Sites.Admissible.endpoint (C := 4) (μ := D.profile.val) (trialCompleted D ht) D.s id monotone_id rfl continuous_id _ (physicalResponseObservable_continuous D)
    (by norm_num) (fun t q σ => by simpa only [← Real.norm_eq_abs] using physicalResponseObservable_abs_le D t q σ)

theorem clippedPhysicalResponse_eq (D : Trial) (ht : 0 < D.ρ) (T : CompactTree FourNames)
    (ho : T.orderedForks) :
    clippedPhysicalResponse D ht T =
      if T.shareLeaf 4 5 then 0 else physicalNamedResponse D ht (T.sharedLevel 4 5) T := by
  unfold clippedPhysicalResponse endpointValue
  dsimp only
  rw [mapClocks_id,CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho))]
  unfold physicalResponseObservable
  have hshare : coincide (4:FourNames) 5 (shapeOf T).1 ↔ T.shareLeaf 4 5 := by
    rw [← shareLeaf_realize _ _ _ (shapeOf T).2,realize_shapeOf]
  simp only [hshare]
  split_ifs
  · simp
  · rw [realize_shapeOf]
    rfl

def clippedSixNameThermalCharge (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) : ℝ :=
  sixNameScalarCovariance D h T 0 1 4 5 * clippedPhysicalResponse D ht T

theorem clippedSixNameThermalCharge_admissible (D : Trial) (h : WeakClock D)
    (ht : 0 < D.ρ) : Admissible (clippedSixNameThermalCharge D h ht) :=
  (sixNameScalarCovariance_admissible D h 0 1 4 5).mul (clippedPhysicalResponse_admissible D ht)

theorem clippedSixNameThermalCharge_eq (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) (ho : T.orderedForks) :
    clippedSixNameThermalCharge D h ht T = sixNameThermalCharge D h ht T := by
  unfold clippedSixNameThermalCharge sixNameThermalCharge
  rw [clippedPhysicalResponse_eq D ht T ho]
  split_ifs <;> simp

theorem admissible_activeArm {f : CompactTree FourNames → ℝ} (hf : Admissible f) (p : Level) :
    Admissible (fun T => f (activeArm p T)) := by
  obtain ⟨C,hC,hf'⟩ := hf.bdd
  refine ⟨?_,⟨C,hC,fun T => hf' _⟩⟩
  intro t
  let ts : CompactForestShape FourNames := .cons t (.cons (.leaf (1 ::ₘ 0))
    (.cons (.leaf (2 ::ₘ 0)) (.cons (.leaf (3 ::ₘ 0)) .nil)))
  let f : clocks t → clocks (.fork ts) := fun q => (p,(q,(),(),(),()))
  have hm : Measurable f := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (hf.meas (.fork ts)).comp hm

def clippedLaterChargeDifference (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (T : CompactTree FourNames) : ℝ :=
  let U := activeArm p T
  (sixNameScalarCovariance D h U 0 1 4 5-sixNameScalarCovariance D h U 3 1 4 5) *
    clippedPhysicalResponse D ht U

theorem clippedLaterChargeDifference_admissible (D : Trial) (h : WeakClock D)
    (ht : 0 < D.ρ) (p : Level) : Admissible (clippedLaterChargeDifference D h ht p) :=
  admissible_activeArm
    ((admissible_sub (sixNameScalarCovariance_admissible D h 0 1 4 5)
      (sixNameScalarCovariance_admissible D h 3 1 4 5)).mul (clippedPhysicalResponse_admissible D ht)) p

theorem clippedLaterChargeDifference_eq (D : Trial) (h : WeakClock D)
    (ht : 0 < D.ρ) (p : Level) (T : CompactTree FourNames) (ho : (activeArm p T).orderedForks) :
    clippedLaterChargeDifference D h ht p T = laterChargeDifference D h ht p T := by
  unfold clippedLaterChargeDifference laterChargeDifference
  dsimp only
  rw [clippedPhysicalResponse_eq D ht _ ho]
  split_ifs <;> simp

end
end SKSharp.Thermal
