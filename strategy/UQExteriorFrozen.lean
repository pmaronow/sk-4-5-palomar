module
public import UQExteriorPocket
public import KCompactWindowMeasure
public import SitesPrices

@[expose] public section

open Set Filter MeasureTheory SKUpper Paper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

theorem exteriorScalar_retained_meas {X : Type} (D : Trial) (clock : VarianceClockGeometry D)
    (q : Level) (keep : X → Bool) (z : ℝ) :
    TreeTestMeasurable (fun (_ : Unit) U =>
      maskedScalarTree D.β (imageProfile D) (varianceMap D q) keep (U.retimeClocks (varianceMap D)) z) := by
  have h := maskedScalarTree_borel D.β (imageProfile D) (varianceMap D q) keep (X := X)
  have hφ := (CompactRow.trialVarianceClock_properties D clock).1
  intro T
  let _ : BorelSpace (clocks T) := clockBorel T
  have hz : Measurable (fun r : Unit × clocks T => (z,mapClocks (varianceMap D) T r.2)) :=
    measurable_const.prodMk ((continuous_mapClocks hφ T).measurable.comp measurable_snd)
  simpa only [Function.comp_def,realize_mapClocks_retime] using (h T).comp hz

set_option maxHeartbeats 1000000 in
theorem same_exterior_child_summed_price {X : Type} (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (atomless : ∀ q : Level, freeMeasure D {q} = 0)
    (q : Level) (keep : X → Bool) (old x y : X)
    (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true) (z : ℝ)
    (J : Set Level) (hJ : MeasurableSet J)
    (F : CompactTree X → ℝ) (hF : TreeTestMeasurable (fun (_ : Unit) => F))
    (frozen : ℝ) {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hCold : ∀ T, |F T-frozen| ≤ B)
    (hGood : ∀ T, T.windowForks J = 0 → |F T-frozen| ≤ G) :
    let S (U : CompactTree X) := maskedScalarTree D.β (imageProfile D) (varianceMap D q) keep
      (U.retimeClocks (varianceMap D)) z
    |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y] (fun U => F U*S U)| ≤
      20000*B*(freeMeasure D).real J+10000*G+ |frozen| * cdf D q := by
  intro S
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let T := CompactTree.twig old
  let U (V : CompactTree X) := F V*S V
  let V (V : CompactTree X) := frozen*S V
  let E (V : CompactTree X) := (F V-frozen)*S V
  have hS := exteriorScalar_retained_meas D clock q keep z
  have hU : TreeTestMeasurable (fun (_ : Unit) => U) := fun A => (hF A).mul (hS A)
  have hV : TreeTestMeasurable (fun (_ : Unit) => V) := fun A => (hS A).const_mul _
  have hE : TreeTestMeasurable (fun (_ : Unit) => E) := fun A => ((hF A).sub_const _).mul (hS A)
  have hs (V : CompactTree X) : |S V| ≤ 1 :=
    (scalarTreeValue_control D.β (imageProfile D)
      (selectTreeMarks keep (V.retimeClocks (varianceMap D))) (varianceMap D q)).2 z
  have hErr (V : CompactTree X) : |E V| ≤ |F V-frozen| := by
    change |(F V-frozen)*S V| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hs V)
  have hMass : D.s+ν.real univ ≤ 1 := (Sites.freeMass D).le
  have hp := exterior_twig_run_price q old x y ν atomless D.s D.floorRange.1.le hMass
    J hJ E hE hB hG (fun V => (hErr V).trans (hCold V)) (fun V h => (hErr V).trans (hGood V h))
  have hFree : w.free.real univ ≤ 1 := by change ν.real univ ≤ 1; linarith [D.floorRange.1]
  have hw := CompactTree.bounded_one w (CompactWeights.ofFree_cdf_eq D.s ν atomless)
    hFree (CompactWeights.ofFree_cdf_range D.s ν D.floorRange.1.le hMass)
  have hVb (W : CompactTree X) : ‖V W‖ ≤ |frozen| := by
    change ‖frozen*S W‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hs W)
  have hUb (W : CompactTree X) : ‖U W‖ ≤ B+|frozen| := by
    have h := abs_add_le (E W) (V W)
    have he : E W+V W = U W := by dsimp [E,V,U]; ring
    rw [he,← Real.norm_eq_abs (V W)] at h
    rw [Real.norm_eq_abs]
    exact h.trans (add_le_add ((hErr W).trans (hCold W)) (hVb W))
  have hLin := T.run_static_sub w hw (add_nonneg hB (abs_nonneg _))
    (CompactWeights.ofFree_left_measurable D.s ν) (CompactWeights.ofFree_right_measurable D.s ν)
    q [x,y] U V hU hV hUb hVb
  have hEq : (fun W => U W-V W) = E := by
    ext W
    dsimp [U,V,E]
    ring
  rw [hEq] at hLin
  change |T.run w q [x,y] U| ≤ _
  have hfrozen : |T.run w q [x,y] V| ≤ |frozen| * cdf D q := by
    unfold V
    rw [CompactTree.run_mulConst,abs_mul]
    have h := actual_exterior_twig_two_choices D clock mass q keep old x y hOld hx hy z
    change T.run w q [x,y] S ∈ Icc 0 (cdf D q) at h
    rw [abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
  rw [show T.run w q [x,y] U=T.run w q [x,y] E+T.run w q [x,y] V by rw [hLin,sub_add_cancel]]
  exact (abs_add_le _ _).trans (add_le_add hp hfrozen)

end
end SKSharp.UpperFlank
