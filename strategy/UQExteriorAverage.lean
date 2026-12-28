module
public import UQActualExterior
public import KCompactRunIntegrate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

variable {X E : Type} [MeasurableSpace E]

theorem sameChildPhysical_absolute (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H)
    (old x y : X) {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ}
    (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) (U : CompactTree X) :
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    |sameChildPhysical D q p b old x y G U| ≤ L*(8*physicalThermalSquare D q+2*R) := by
  intro R
  have hC := exterior_mean_thermal_clock D hN hρ hqp hqb hu hv hSince hCDF hWidth
  have hR : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans hC.1
  have hT : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  unfold sameChildPhysical
  split_ifs with hU
  · let A := shapeOf U
    have hA : shapeLabels A.1 = U.labels := by rw [← labels_realize A.1 A.2,realize_shapeOf]
    have hx : (shapeLabels A.1).count x = 1 := hA ▸ hU.2.2.1
    have hy : (shapeLabels A.1).count y = 1 := hA ▸ hU.2.2.2
    exact (rawExteriorPayoff_thermal D hN hρ hqp A.1 (CompactShape.clip q A.1 A.2)
      (clip_ordered q A.1 A.2) old x y hx hy hG hL hGb).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hR,hT]) hL)
  · exact frozenExteriorPayoff_price D hN hρ hqp hqb hu hv hSince hCDF hWidth hL hGb

set_option maxHeartbeats 1400000 in

theorem same_exterior_child_averaged_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (atomless : ∀ q : Level, freeMeasure D {q} = 0)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H)
    (old x y : X) (keep : X → Bool) (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true)
    {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ}
    (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L)
    (P : Measure E) [IsProbabilityMeasure P] {field other : E → ℝ} (hField : Measurable field)
    (hOther : Measurable other) (hb : ∀ z, |other z| ≤ 1) :
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    let T := 8*physicalThermalSquare D q+2*R
    let S (U : CompactTree X) (z : E) := maskedScalarTree D.β (imageProfile D) (varianceMap D q) keep
      (U.retimeClocks (varianceMap D)) (field z)
    |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
      (fun U => sameChildPhysical D q p b old x y G U*(∫ z, other z*S U z ∂P))| ≤
      L*(T*(cdf D q+40000*(freeMeasure D).real (Ioc q b))+20000*Real.sqrt R*Real.sqrt T) := by
  intro R T S
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let U := CompactTree.twig old
  let Phy := sameChildPhysical D q p b old x y G
  let F (z : E) (V : CompactTree X) := other z*(Phy V*S V z)
  have hm : D.s+ν.real univ ≤ 1 := (Sites.freeMass D).le
  have hMass : w.free.real univ ≤ 1 := by
    change ν.real univ ≤ 1
    linarith [D.floorRange.1]
  have hW := CompactTree.bounded_one w (CompactWeights.ofFree_cdf_eq D.s ν atomless) hMass
    (CompactWeights.ofFree_cdf_range D.s ν D.floorRange.1.le hm)
  have hR₀ : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans
    (exterior_mean_thermal_clock D hN hρ hqp hqb hu hv hSince hCDF hWidth).1
  have hT : 0 ≤ T := by
    unfold T
    exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) (by positivity)
  have hFm : TreeTestMeasurable F := by
    intro C
    let _ : BorelSpace (clocks C) := clockBorel C
    have hPhys := (TreeTestMeasurable.static (sameChildPhysical_measurable D hρ q p b old x y hG hL hGb) C)
    have hφ := (CompactRow.trialVarianceClock_properties D clock).1
    have hS : Measurable (fun z : E × clocks C => S (CompactShape.realize C z.2) z.1) := by
      have hm0 := (maskedScalarTree_borel D.β (imageProfile D) (varianceMap D q) keep) C
      have hg : Measurable (fun z : E × clocks C => (field z.1,mapClocks (varianceMap D) C z.2)) :=
        (hField.comp measurable_fst).prodMk ((continuous_mapClocks hφ C).measurable.comp measurable_snd)
      simpa only [S,Function.comp_def,realize_mapClocks_retime] using hm0.comp hg
    exact (hOther.comp measurable_fst).mul ((hPhys.comp measurable_snd).mul hS)
  have hCap (z : E) (V : CompactTree X) : ‖F z V‖ ≤ L*T := by
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_mul,abs_mul]
    have hS : |S V z| ≤ 1 := (scalarTreeValue_control D.β (imageProfile D)
      (selectTreeMarks keep (V.retimeClocks (varianceMap D))) (varianceMap D q)).2 (field z)
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hb z)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hS).trans
        (sameChildPhysical_absolute D hN hρ hqp hqb hu hv hSince hCDF hWidth old x y hG hL hGb V))
  have hComm := U.run_integral_bounded P w hW (mul_nonneg hL hT)
    (CompactWeights.ofFree_left_measurable D.s ν) (CompactWeights.ofFree_right_measurable D.s ν)
    q [x,y] F hFm hCap
  have hInner (V : CompactTree X) : (∫ z, F z V ∂P) =
      Phy V*(∫ z, other z*S V z ∂P) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by unfold F; ring)
  simp_rw [hInner] at hComm
  change |U.run w q [x,y] (fun V => Phy V * ∫ z, other z*S V z ∂P)| ≤ _
  rw [hComm,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (.of_forall fun z => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  have hZ := same_exterior_child_raw_price D hN hρ clock mass atomless hqp hqb hu hv hSince hCDF hWidth
    old x y keep hOld hx hy (field z) hG hL hGb
  change |U.run w q [x,y] (fun V => Phy V*S V z)| ≤ _ at hZ
  change ‖U.run w q [x,y] (fun V => other z*(Phy V*S V z))‖ ≤ _
  rw [CompactTree.run_mulConst,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb z)).trans hZ

end
end SKSharp.UpperFlank
