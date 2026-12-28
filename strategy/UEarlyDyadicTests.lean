module
public import UEarlyMeanInput
public import UNativeNearCut

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators Function

namespace SKSharp.UpperFlank
noncomputable section

theorem curvatureTest_height_bounds {D : Trial} {i : ℕ} {far C b : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hNear : ScalarNearBandOn D i far C)
    {p : Level} (hp : p ∈ testedVariationUnion D (scalarNearBand D i far) b) :
    b ≤ C*bandValue D.s i ∧
      3*b/4 ≤ |rightCurvature D p| ∧ |rightCurvature D p| ≤ 9*b/4 := by
  let I := scalarNearBand D i far
  let v := bandValue D.s i
  obtain ⟨j,hj,hHit⟩ := hp
  obtain ⟨w,hw,hbw,hbw2⟩ := hHit
  have hCw := hNear.1.2.2.2.2.2.1 w (subset_closure hw.1)
  have hv := Geometry.bandValue_pos D i
  obtain ⟨_,_,get⟩ := curvatureCutsDyadicCurvatureLegs_of_deps
    curvatureCutsVariationThresholdMesh_of_deps C hC
  obtain ⟨_,_,_,_,_,ht⟩ := get D I b v hb hv hNear.1
  have hTest := (ht b hb).2.2 j (show variationCellHits D I b j from ⟨w,hw,hbw,hbw2⟩)
  have hG : b ≤ C*v := hbw.trans (le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) hCw)
  refine ⟨hG,?_,hTest.2.1 p hj⟩
  rcases hTest.1 with hPos | hNeg
  · exact (hPos p hj).trans (le_abs_self _)
  · exact (by linarith only [hNeg p hj] : 3*b/4 ≤ -rightCurvature D p).trans (neg_le_abs _)

theorem earlier_dyadic_test_disjoint {D : Trial} {i : ℕ} {far C b : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hNear : ScalarNearBandOn D i far C)
    {j k : ℕ} (hjk : j+2 ≤ k) :
    Disjoint (testedVariationUnion D (scalarNearBand D i far) (b*(2:ℝ)^j))
      (testedVariationUnion D (scalarNearBand D i far) (b*(2:ℝ)^k)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hj := curvatureTest_height_bounds hC (show 0 < b*(2:ℝ)^j by positivity) hNear hp
  have hk := curvatureTest_height_bounds hC (show 0 < b*(2:ℝ)^k by positivity) hNear hq
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hjk
  rw [pow_add] at he
  norm_num at he
  have he' := mul_le_mul_of_nonneg_left he hb.le
  have hPos : 0 < b*(2:ℝ)^j := by positivity
  linarith only [hj.2.2,hk.2.1,he',hPos]

theorem finite_dyadic_test_cover {D : Trial} {i : ℕ} {far C b : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hNear : ScalarNearBandOn D i far C) :
    ∃ d : ℕ, curvatureSelection D (scalarNearBand D i far) b ⊆
      ⋃ j ∈ Finset.range d, testedVariationUnion D (scalarNearBand D i far) (b*(2:ℝ)^j) := by
  let I := scalarNearBand D i far
  let v := bandValue D.s i
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (C*v/b) (by norm_num : (1:ℝ) < 2)
  have hv := Geometry.bandValue_pos D i
  obtain ⟨_,_,get⟩ := curvatureCutsDyadicCurvatureLegs_of_deps
    curvatureCutsVariationThresholdMesh_of_deps C hC
  obtain ⟨_,_,_,hCover,_,_⟩ := get D I b v hb hv hNear.1
  refine ⟨d,fun p hp => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover hp)
  have hj' : p ∈ testedVariationUnion D I (b*(2:ℝ)^j) := by simpa only [mul_comm] using hj
  refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ?_,hj'⟩
  by_contra hn
  have hPow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_of_not_gt hn)
  have hLim := (curvatureTest_height_bounds hC (show 0 < b*(2:ℝ)^j by positivity) hNear hj').1
  exact (not_lt_of_ge (hLim.trans' (mul_le_mul_of_nonneg_left hPow hb.le)))
    (by simpa only [mul_comm] using (div_lt_iff₀ hb).1 hd)

private theorem integral_restrictions_finset {η : Measure Level} {f : Level → ℝ} {E : ℕ → Set Level}
    (hf : Integrable f η) (hf₀ : ∀ q, 0 ≤ f q) (hE : ∀ j, MeasurableSet (E j))
    (J : Finset ℕ) (hd : (J : Set ℕ).Pairwise (Disjoint on E)) :
    (∑ j ∈ J, ∫ q, f q ∂η.restrict (E j)) ≤ ∫ q, f q ∂η := by
  have hEq := Measure.restrict_biUnion_finset (μ := η) hd hE
  have hInt := integral_mono_measure (Measure.restrict_le_self (μ := η) (s := ⋃ j ∈ J,E j))
    (.of_forall hf₀) hf
  rw [hEq,Measure.sum_fintype,integral_finsetSum_measure (fun j _ => hf.restrict)] at hInt
  rw [← Finset.sum_attach J]
  exact hInt

set_option maxHeartbeats 1400000 in

theorem dyadic_test_tail_sum {D : Trial} {i : ℕ} {far C b : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hNear : ScalarNearBandOn D i far C)
    {η : Measure Level} {f : Level → ℝ} (hf : Integrable f η) (hf₀ : ∀ q, 0 ≤ f q)
    (J : Finset ℕ) :
    let E := fun j : ℕ => varianceMap D ⁻¹'
      testedVariationUnion D (scalarNearBand D i far) (b*(2:ℝ)^j)
    (∑ j ∈ J, ∫ q, f q ∂η.restrict (E j)) ≤ 2*(∫ q, f q ∂η) := by
  intro E
  have hE (j : ℕ) : MeasurableSet (E j) :=
    hNear.2.1.monotone.measurable (curvatureTest_receipt hC (show 0 < b*(2:ℝ)^j by positivity) hNear).1
  have hs (a : ℕ) : ((J.filter (fun j => j%2=a) : Finset ℕ) : Set ℕ).Pairwise (Disjoint on E) := by
    intro j hj k hk hjk
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    have hDir (j k : ℕ) (h : j+2 ≤ k) : Disjoint (E j) (E k) :=
      (earlier_dyadic_test_disjoint hC hb hNear h).preimage _
    rcases lt_or_gt_of_ne hjk with hjk | hjk
    · exact hDir j k (by omega)
    · exact (hDir k j (by omega)).symm
  have hZero := integral_restrictions_finset hf hf₀ hE (J.filter fun j => j%2=0) (hs 0)
  have hOne := integral_restrictions_finset hf hf₀ hE (J.filter fun j => j%2=1) (hs 1)
  have hEq : (J.filter fun j => j%2=1) = J.filter (fun j => ¬ j%2=0) := by
    ext j; simpa only [Finset.mem_filter,and_congr_right_iff] using (fun _ => show j%2=1 ↔ ¬j%2=0 by omega)
  rw [hEq] at hOne
  rw [← Finset.sum_filter_add_sum_filter_not J (fun j => j%2=0)]
  linarith only [hZero,hOne]

end
end SKSharp.UpperFlank
