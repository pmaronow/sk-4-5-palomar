module
public import WeakClock
public import ShortThermalPrefixGates
public import ShortThermalPrefixRename

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical Topology

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def clippedPrefixPhysical (D : Trial) (ht : 0 < D.ρ) (p q : Level) (H : NativeMarkedSample D → ℝ) :
    CompactTree FourNames → ℝ
  | .leaf _ => 0
  | .fork _ cs =>
    let ts := (forestShapeOf cs).1
    let c := (forestShapeOf cs).2
    ∫ ω, H ω * (∫ σ, thermalSpinTest (expectedSelfOverlap D q) (readName (.fork ts) σ)
      ∂forestKernel (trialCompleted D ht) D.profile.val p ts (clipForest p ts c) (trialState D ht p ω))
        ∂trialNativeLaw D ht

def clippedPrefixCharge (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) (p : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) : ℝ :=
  if T.shareLeaf 4 5 then 0 else sixNameScalarCovariance D h T 0 1 4 5 *
    clippedPrefixPhysical D ht p (T.sharedLevel 4 5) H T

theorem thermalSpinTest_bound (D : Trial) (q : Level) (z : FourNames → Configuration D.N) :
    ‖thermalSpinTest (expectedSelfOverlap D q) z‖ ≤ 4 := by
  have hO (i j : FourNames) : |overlap D.N (z i) (z j)| ≤ 1 :=
    SpinGlass.Targets.abs_overlap_le_one D.positiveSize _ _
  obtain ⟨hl,hu⟩ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) q
  have hg : |expectedSelfOverlap D q| ≤ 1 := (abs_of_nonneg hl).trans_le hu
  unfold thermalSpinTest
  rw [Real.norm_eq_abs,abs_mul]
  have a : |overlap D.N (z 4) (z 5)-expectedSelfOverlap D q| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hO 4 5,hg])
  have b : |overlap D.N (z 0) (z 2)-overlap D.N (z 3) (z 2)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hO 0 2,hO 3 2])
  exact (mul_le_mul a b (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem clippedPrefixPhysical_fork_eq (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (cs : CompactForest FourNames) :
    clippedPrefixPhysical D ht p q H (.fork p cs) =
      prefixPhysicalNamedResponse D ht p q H (Rearranged.restore id p (.fork p cs)) := by
  let t := (forestShapeOf cs).1
  let c := (forestShapeOf cs).2
  have hcs : realizeForest t c = cs := realize_forestShapeOf cs
  have h := Rearranged.restore_realize id p (.fork t) (p,c)
  rw [mapClocks_id] at h
  change Rearranged.restore id p (.fork p (realizeForest t c)) =
    CompactTree.fork (max p p) (realizeForest t (clipForest (max p p) t c)) at h
  rw [max_self,hcs] at h
  rw [h,prefixPhysicalNamedResponse,clippedPrefixPhysical,prefixForestPhysicalResponse]
  rw [forestShapeOf_realize]

theorem clippedPrefixCharge_eq_forward (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) (p : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactForest FourNames) (hT : (CompactTree.fork p T).forward p) :
    clippedPrefixCharge D h ht p H (.fork p T) = prefixSixNameThermalCharge D h ht p H (.fork p T) := by
  let U := CompactTree.fork p T
  let t := (shapeOf U).1
  let q := (shapeOf U).2
  have hR := Rearranged.restore_realize id p t q
  have hq : clockOrdered p t q := hT
  rw [clip_eq _ _ _ hq,mapClocks_id,realize_shapeOf] at hR
  unfold clippedPrefixCharge prefixSixNameThermalCharge
  split_ifs
  · rfl
  · rw [clippedPrefixPhysical_fork_eq,hR]

theorem clippedPrefixPhysical_fork_realize (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (ts : CompactForestShape FourNames) (c : clocks (.fork ts)) :
    clippedPrefixPhysical D ht p q H (CompactShape.realize (.fork ts) c) =
      ∫ ω, H ω * (∫ σ, thermalSpinTest (expectedSelfOverlap D q) (readName (.fork ts) σ)
        ∂forestKernel (trialCompleted D ht) D.profile.val p ts (clipForest p ts c.2) (trialState D ht p ω))
          ∂trialNativeLaw D ht := by
  unfold CompactShape.realize clippedPrefixPhysical
  dsimp only
  rw [forestShapeOf_realize]

theorem clippedPrefixPhysical_continuous (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (H : NativeMarkedSample D → ℝ) (hH : Measurable H) {C : ℝ}
    (hHb : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z‖ ≤ C) (t : CompactShape FourNames) :
    Continuous (fun c : clocks t => clippedPrefixPhysical D ht p ((CompactShape.realize t c).sharedLevel 4 5) H
      (CompactShape.realize t c)) := by
  cases t with
  | leaf A => exact continuous_const
  | fork ts =>
    let _ := clockSecondCountable (.fork ts)
    simp_rw [clippedPrefixPhysical_fork_realize]
    apply continuous_iff_continuousAt.mpr
    intro c₀
    let F (c : clocks (.fork ts)) := fun σ : ForestOutcome (Configuration D.N) ts =>
      thermalSpinTest (expectedSelfOverlap D ((CompactShape.realize (.fork ts) c).sharedLevel 4 5)) (readName (.fork ts) σ)
    let K (c : clocks (.fork ts)) :=
      forestKernel (trialCompleted D ht) D.profile.val p ts (clipForest p ts c.2)
    let J (c : clocks (.fork ts)) (z : NativeMarkedSample D) :=
      ∫ σ, F c σ ∂K c (trialState D ht p z)
    let _ := anisotropicMeasureSpinPathLaw_probability (trialCompleted D ht) D.profile.val D.s
    change Tendsto (fun c => ∫ z, H z*J c z ∂trialNativeLaw D ht) (𝓝 c₀)
      (𝓝 (∫ z, H z*J c₀ z ∂trialNativeLaw D ht))
    have hF (c : clocks (.fork ts)) : Measurable (F c) := by
      let _ := forestOutcomeSingleton (S := Configuration D.N) ts
      exact measurable_of_finite _
    have hM (c : clocks (.fork ts)) :
        AEStronglyMeasurable (fun z => H z * J c z) (trialNativeLaw D ht) :=
      (hH.mul (((hF c).stronglyMeasurable.integral_kernel).measurable.comp (trialState_measurable D ht p))).aestronglyMeasurable
    have hJ (c : clocks (.fork ts)) (z : NativeMarkedSample D) : ‖J c z‖ ≤ 4 := by
      let _ : IsMarkovKernel (K c) := forestKernel_markov _ _ _ _ _
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
        (μ := K c (trialState D ht p z)) (.of_forall fun σ => thermalSpinTest_bound D _ (readName (.fork ts) σ))
    have hB (c : clocks (.fork ts)) : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z*J c z‖ ≤ C*4 := by
      filter_upwards [hHb] with z hz
      rw [norm_mul]
      exact mul_le_mul hz (hJ c z) (norm_nonneg _) (norm_nonneg (H z) |>.trans hz)
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*4) (.of_forall hM)
      (.of_forall hB) (integrable_const _)
    apply Filter.Eventually.of_forall
    intro z
    apply tendsto_const_nhds.mul
    have hsum (c : clocks (.fork ts)) : J c z = ∑ σ, atomMass (K c) σ (trialState D ht p z) * F c σ := by
      let _ := forestOutcomeSingleton (S := Configuration D.N) ts
      let _ : IsMarkovKernel (K c) := forestKernel_markov _ _ _ _ _
      exact integral_fintype Integrable.of_finite
    simp_rw [hsum]
    apply tendsto_finsetSum
    intro σ _
    have hclip : Continuous (fun c : clocks (.fork ts) => clipForest p ts c.2) :=
      (continuous_clipForest ts).comp (continuous_const.prodMk continuous_snd)
    have hm := forestKernel_mass_tendsto (trialCompleted D ht)
      (l := 𝓝 c₀) (μ := fun _ => D.profile.val) tendsto_const_nhds (trialState D ht p z).1
      (q := fun _ => p) tendsto_const_nhds ts
      ((forestClockTendsto_iff ts _ _).mpr hclip.continuousAt.tendsto)
      (fun c => clipForest_ordered p ts c.2) (clipForest_ordered p ts c₀.2)
      (x := fun _ => (trialState D ht p z).2) tendsto_const_nhds σ
    have hg : Continuous (expectedSelfOverlap D) :=
      continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    have hc : Continuous (fun c => F c σ) := by
      unfold F thermalSpinTest
      exact (continuous_const.sub (hg.comp (continuous_sharedLevel 4 5 (.fork ts)))).mul continuous_const
    exact hm.mul hc.continuousAt.tendsto

theorem clippedPrefixPhysical_admissible (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (H : NativeMarkedSample D → ℝ) (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z‖ ≤ C) :
    Sites.Admissible (fun T => if T.shareLeaf 4 5 then 0 else clippedPrefixPhysical D ht p (T.sharedLevel 4 5) H T) := by
  constructor
  · intro t
    let _ := clockBorel t
    simp only [shareLeaf_realize]
    exact Measurable.ite (MeasurableSet.const _) measurable_const
      (clippedPrefixPhysical_continuous D ht p H hH hHb t).measurable
  · refine ⟨C*4,by positivity,?_⟩
    intro T
    split_ifs
    · simp only [norm_zero]
      positivity
    · cases T with
      | leaf A => simpa only [clippedPrefixPhysical,norm_zero] using mul_nonneg hC (by norm_num : (0:ℝ) ≤ 4)
      | fork q cs =>
        unfold clippedPrefixPhysical
        dsimp only
        let _ : IsMarkovKernel (forestKernel (trialCompleted D ht) D.profile.val p (forestShapeOf cs).1
          (clipForest p (forestShapeOf cs).1 (forestShapeOf cs).2)) := forestKernel_markov _ _ _ _ _
        let _ := anisotropicMeasureSpinPathLaw_probability (trialCompleted D ht) D.profile.val D.s
        rw [← mul_one (C*4),← probReal_univ (μ := trialNativeLaw D ht)]
        apply norm_integral_le_of_norm_le_const
        filter_upwards [hHb] with z hz
        rw [norm_mul]
        refine mul_le_mul hz ?_ (norm_nonneg _) hC
        let K := forestKernel (trialCompleted D ht) D.profile.val p (forestShapeOf cs).1
          (clipForest p (forestShapeOf cs).1 (forestShapeOf cs).2)
        have he : (K (trialState D ht p z)).real Set.univ = 1 := probReal_univ
        simpa only [he,mul_one] using norm_integral_le_of_norm_le_const (μ := K (trialState D ht p z))
          (.of_forall fun σ => thermalSpinTest_bound D ((CompactTree.fork q cs).sharedLevel 4 5) (readName (.fork (forestShapeOf cs).1) σ))

theorem clippedPrefixCharge_admissible (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) (p : Level)
    (H : NativeMarkedSample D → ℝ) (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z‖ ≤ C) :
    Sites.Admissible (clippedPrefixCharge D h ht p H) := by
  have E := (sixNameScalarCovariance_admissible D h 0 1 4 5).mul
    (clippedPrefixPhysical_admissible D ht p H hH hC hHb)
  rw [show clippedPrefixCharge D h ht p H =
    (fun T => sixNameScalarCovariance D h T 0 1 4 5 *
      (if T.shareLeaf 4 5 then 0 else clippedPrefixPhysical D ht p (T.sharedLevel 4 5) H T)) from funext fun T => by
    unfold clippedPrefixCharge
    split_ifs
    · exact (mul_zero _).symm
    · rfl]
  exact E

end
end SKSharp.Thermal
