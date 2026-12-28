module
public import SX.Short.Statements.Mask
public import UActualHeightGeometry
public import UNativeLongKeep
public import UShortMeanLists
public import ExactOrder

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical

noncomputable section

private theorem curv_excl {D : Trial} {I : Set Level} {H V v : ℝ} (hH : 0 < H) (hV : 0 < V)
    (hv : 0 < v) (hCurv : ScalarNearCurvatureOn D I V v) (p : Level)
    (hpc : |rightCurvature D p| ≤ 9/8*H) : p ∉ curvatureSelection D I H := by
  rintro ⟨j, hpj, y, hyj, hy⟩
  obtain ⟨A, hA, -⟩ :=
    (SKUpper.curvatureCutsVariationThresholdMesh_of_deps D I V v hV hv hCurv).2.2.2 H hH
  have hmem : j ∈ A.indices := (hA.1 j).2 ⟨p, hpj⟩
  have hbd := (hA.2.1 j hmem).2.2
  have hsub : variationCell D I H j ⊆ closure I := fun z hz => subset_closure hz.1
  have hfin : eVariationOn (rightCurvature D) (variationCell D I H j) ≠ ⊤ :=
    ne_top_of_le_ne_top hCurv.2.2.2.2.1.ne (eVariationOn.mono _ hsub)
  have hdist : dist (rightCurvature D p) (rightCurvature D y) ≤ H/4 := by
    have h1 := eVariationOn.edist_le (rightCurvature D) hpj hyj
    have h2 : eVariationOn (rightCurvature D) (variationCell D I H j) ≤
        ENNReal.ofReal (H/4) := (ENNReal.le_ofReal_iff_toReal_le hfin (div_pos hH (by norm_num)).le).2 hbd
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (div_pos hH (by norm_num)).le).1 (h1.trans h2)
  rw [Real.dist_eq] at hdist
  have h3 := abs_sub_abs_le_abs_sub (rightCurvature D y) (rightCurvature D p)
  have h4 : |rightCurvature D y - rightCurvature D p| ≤ H/4 := by
    rw [abs_sub_comm]; exact hdist
  linarith

private theorem point_height {D : Trial} {I : Set Level} {H ξ v V : ℝ} (hH : 0 < H)
    (hξ : 0 < ξ) (hv : 0 < v) (hV : 0 < V) (hCurv : ScalarNearCurvatureOn D I V v)
    (hHeight : HeightBandGeometryOn D I v V) (p : Level) (hp : p ∈ I)
    (hbig : ξ/4 < |imageMultiplier D p - 1|) (hcurv : |rightCurvature D p| ≤ 9/8*H) :
    p ∈ signedHeightTest D I H ξ := by
  by_contra hnot
  obtain ⟨_, _, _, _, _, _, hGap⟩ := SKSharp.actualHeightGeometry hH hξ hv hV hCurv hHeight
  have hc := curv_excl hH hV hv hCurv p hcurv
  have hle := hGap p ⟨hp, fun h => h.elim hc hnot⟩
  linarith

private theorem nullMeas_level {D : Trial} {i : ℕ} {far V c1 c2 c3 : ℝ}
    (clock : VarianceClockGeometry D) (hNear : ScalarNearBandOn D i far V)
    (hHeight : HeightBandGeometryOn D (scalarNearBand D i far) (bandValue D.s i) V)
    (η : Measure Level)
    (hdom : η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior)) :
    NullMeasurableSet {q : Level | varianceMap D q ∈ scalarNearBand D i far ∧
      c1 < |imageMultiplier D (varianceMap D q) - 1| ∧
      |imageMultiplier D (varianceMap D q) - 1| ≤ c3 ∧
      |rightCurvature D (varianceMap D q)| ≤ c2} η := by
  have hcont : ContinuousOn (fun p : Level => imageMultiplier D p)
      (closure (scalarNearBand D i far)) := hHeight.2.1
  have hcontC : ContinuousOn (rightCurvature D) (closure (scalarNearBand D i far)) :=
    hNear.1.2.2.2.1
  have hvm : Continuous (varianceMap D) := hNear.2.2.1
  have hinj : Function.Injective (varianceMap D) := hNear.2.1.injective
  have hmaps : MapsTo (varianceMap D) (hardNear D i far)
      (closure (scalarNearBand D i far)) :=
    fun q hq => subset_closure (Set.mem_image_of_mem (varianceMap D) hq)
  have hp : MeasurableSet (physicalInterior : Set Level) :=
    measurable_subtype_coe measurableSet_Ioo
  have hHard : MeasurableSet (hardNear D i far) :=
    SKSharp.UpperFlank.hardNear_measurable clock i far
  have hmeas : MeasurableSet (hardNear D i far ∩ physicalInterior) := hHard.inter hp
  have hF : AEStronglyMeasurable (fun q : Level => imageMultiplier D (varianceMap D q)) η :=
    (((hcont.comp hvm.continuousOn hmaps).mono inter_subset_left).aestronglyMeasurable
      hmeas).mono_measure hdom
  have hG : AEStronglyMeasurable (fun q : Level => rightCurvature D (varianceMap D q)) η :=
    (((hcontC.comp hvm.continuousOn hmaps).mono inter_subset_left).aestronglyMeasurable
      hmeas).mono_measure hdom
  have hFa : AEStronglyMeasurable (fun q : Level => |imageMultiplier D (varianceMap D q) - 1|) η :=
    continuous_abs.comp_aestronglyMeasurable (hF.sub aestronglyMeasurable_const)
  have hGa : AEStronglyMeasurable (fun q : Level => |rightCurvature D (varianceMap D q)|) η :=
    continuous_abs.comp_aestronglyMeasurable hG
  have hset1 : NullMeasurableSet {q : Level | c1 < |imageMultiplier D (varianceMap D q) - 1|} η :=
    nullMeasurableSet_lt aemeasurable_const hFa.aemeasurable
  have hset2 : NullMeasurableSet {q : Level | |imageMultiplier D (varianceMap D q) - 1| ≤ c3} η :=
    nullMeasurableSet_le hFa.aemeasurable aemeasurable_const
  have hset3 : NullMeasurableSet {q : Level | |rightCurvature D (varianceMap D q)| ≤ c2} η :=
    nullMeasurableSet_le hGa.aemeasurable aemeasurable_const
  have hiff : ∀ q : Level, varianceMap D q ∈ scalarNearBand D i far ↔ q ∈ hardNear D i far := by
    intro q
    constructor
    · rintro ⟨p, hp', hpq⟩
      rw [hinj hpq] at hp'
      exact hp'
    · intro h
      exact ⟨q, h, rfl⟩
  have heq : {q : Level | varianceMap D q ∈ scalarNearBand D i far ∧
      c1 < |imageMultiplier D (varianceMap D q) - 1| ∧
      |imageMultiplier D (varianceMap D q) - 1| ≤ c3 ∧
      |rightCurvature D (varianceMap D q)| ≤ c2} =
      hardNear D i far ∩ ({q : Level | c1 < |imageMultiplier D (varianceMap D q) - 1|} ∩
        ({q : Level | |imageMultiplier D (varianceMap D q) - 1| ≤ c3} ∩
          {q : Level | |rightCurvature D (varianceMap D q)| ≤ c2})) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hiff]
  rw [heq]
  exact hHard.nullMeasurableSet.inter (hset1.inter (hset2.inter hset3))

public theorem ShortMaskHeight : SKSharp.ShortMaskHeightStatement := by
  intro s n x V hV hNear m _
  have hNear' : ScalarNearBandOn x.D x.i s.K.far V ∧
      HeightBandGeometryOn x.D (scalarNearBand x.D x.i s.K.far) x.v V := hNear
  obtain ⟨hNearB, hHeightB⟩ := hNear'
  have hA : 0 < x.A := lt_of_lt_of_le one_pos x.one
  have hρ : 0 < x.D.ρ := by
    rcases x.D.timeRange.1.eq_or_lt with h | h
    · exfalso
      have h1 : (1:ℝ) ≤ x.D.ρ / hardStart x.D.N := x.one
      rw [← h, zero_div] at h1
      norm_num at h1
    · exact h
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hpow : (0:ℝ) < (2:ℝ)^m := pow_pos (by norm_num) m
  have hξ : 0 < x.D.ρ*((2:ℝ)^m)^2 := mul_pos hρ (pow_pos hpow 2)
  have hH : 0 < x.b₀*(2:ℝ)^m :=
    mul_pos (mul_pos hr (Real.rpow_pos_of_pos hA _)) hpow
  have hv : 0 < x.v := Geometry.bandValue_pos x.D x.i
  have hc : x.ceiling m / 2 = 9/8*(x.b₀*(2:ℝ)^m) := by
    simp only [ShortCase.ceiling, ShortCase.b₀]
    ring
  have hL : NullMeasurableSet (x.levelSet m) x.η₀ :=
    nullMeas_level x.geometry.2.1 hNearB hHeightB x.η₀ x.geometry.2.2.2.2.2.1
  have hdom : x.θ (x.slice m) m ≤ x.η₀.restrict (x.levelSet m) :=
    SKSharp.UpperFlank.shortMeanSelected_dom _ _ _ _ _
  filter_upwards [ae_mono hdom (ae_restrict_mem₀ hL)] with q hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [hc] at h4
  exact point_height hH hξ hv hV hNearB.1 hHeightB (varianceMap x.D q) h1 h2 h4
end

end SKSharp.Short.Proofs
