module
public import KScalarTreeJet
public import KScalarPayoffNodeGeneral
public import HeatGridEmbed

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Topology Classical NNReal

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem scalarLeaf_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel) (A : Multiset X) (z : X) (x : ℝ) :
    CompactTree.choose (nativeScalarWeights μ s) z a (.leaf A) (fun U => scalarTreeValue β μ a U x) =
      (scalarTreePayoffJet β hβ μ a (.leaf A)).first x+
        parisiCDF μ a*scalarMagnetization β μ a x*scalarTreeValue β μ a (.leaf A) x := by
  let w := nativeScalarWeights μ s
  have hcongr (B : Multiset X) (e : A.card%2 = B.card%2)
      (ez : (z ::ₘ A).card%2 = (z ::ₘ B).card%2) :
      CompactTree.choose w z a (.leaf A) (fun U => scalarTreeValue β μ a U x) =
        CompactTree.choose w z a (.leaf B) (fun U => scalarTreeValue β μ a U x) := by
    rw [CompactTree.choose,CompactTree.choose]
    apply congrArg₂ (· - ·)
    · simp only [scalarTreeValue,ez]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro q hq
      simp only [CompactTree.branchAt,scalarTreeValue,max_eq_right hq.1.le,scalarForestValue,e]
  by_cases h : A.card%2 = 0
  · have he : A.card%2 = (z ::ₘ z ::ₘ (0 : Multiset X)).card%2 := by simpa using h
    have hz : (z ::ₘ A).card%2 = (z ::ₘ z ::ₘ z ::ₘ (0 : Multiset X)).card%2 := by
      simp only [Multiset.card_cons,Multiset.card_zero]
      omega
    rw [hcongr _ he hz,scalarEvenLeaf_oneMark β hβ μ s hs hμ a z z z x,
      scalarTreePayoffJet_first_leaf_even β hβ μ a A h]
    simp only [scalarTreeValue,h,ite_true,mul_one,zero_add]
  · have he : A.card%2 = (z ::ₘ (0 : Multiset X)).card%2 := by
      simp only [Multiset.card_cons,Multiset.card_zero]
      omega
    have hz : (z ::ₘ A).card%2 = (z ::ₘ z ::ₘ (0 : Multiset X)).card%2 := by
      simp only [Multiset.card_cons,Multiset.card_zero]
      omega
    rw [hcongr _ he hz,show (CompactTree.leaf (z ::ₘ 0)) = CompactTree.twig z from rfl,
      scalarTwig_oneMark β hβ μ s hs hμ a z z x,scalarTreePayoffJet_first_leaf_odd β hβ μ a A h]
    simp only [scalarTreeValue,h,ite_false]
    ring

set_option maxHeartbeats 1150000 in
private theorem scalarFork_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a c : ClockLevel) (hac : a < c)
    (cs : CompactForest X) (z : X) (x : ℝ)
    (hinner : ∀ y, CompactTree.chooseChildren (nativeScalarWeights μ s) z c cs
      (fun ds => scalarForestValue β μ c ds y) =
        (scalarForestPayoffJet β hβ μ c cs).first y+
          (cs.length:ℝ)*parisiCDF μ c*scalarMagnetization β μ c y*scalarForestValue β μ c cs y) :
    CompactTree.choose (nativeScalarWeights μ s) z a (.fork c cs) (fun U => scalarTreeValue β μ a U x) =
      (scalarTreePayoffJet β hβ μ a (.fork c cs)).first x+
        parisiCDF μ a*scalarMagnetization β μ a x*scalarTreeValue β μ a (.fork c cs) x := by
  let w := nativeScalarWeights μ s
  let ν := (μ : Measure Paper.Overlap)
  let G := scalarForestValue β μ c cs
  let j := scalarForestPayoffJet β hβ μ c cs
  let E := scalarMagnetization β μ c*G
  let P (q : Paper.Overlap) := payoffMarkMoment β μ a c q G x
  let Q := compactTransition β μ a c E x
  have h₁ : CompactTree.chooseChildren w z c cs (fun ds => scalarTreeValue β μ a (.fork c ds) x) =
      compactTransition β μ a c j.first x+((cs.length:ℝ)*parisiCDF μ c)*Q := by
    simp only [scalarTreeValue,max_eq_right hac.le]
    rw [scalarForestChoice_transition β hβ μ s hs a c hac.le,funext hinner]
    change compactTransition β μ a c (fun y => j.first y+(cs.length:ℝ)*parisiCDF μ c*
      scalarMagnetization β μ c y*G y) x = _
    have he (y : ℝ) : (cs.length:ℝ)*parisiCDF μ c*scalarMagnetization β μ c y*G y =
        ((cs.length:ℝ)*parisiCDF μ c)*E y := by simp only [E,Pi.mul_apply]; ring
    have hm : Measurable E := ((magnetizationPayoffJet β μ c).mul j).continuous.measurable
    have hb (y : ℝ) : ‖((cs.length:ℝ)*parisiCDF μ c)*E y‖ ≤
        ‖(cs.length:ℝ)*parisiCDF μ c‖*(j.bound:ℝ) := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [E,Pi.mul_apply,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (scalarMagnetization_bound β μ c y)).trans (j.bounded y)
    simp_rw [he]
    rw [compactTransition_add β μ a c j.firstContinuous.measurable (hm.const_mul _) j.firstBounded hb,
      compactTransition_mulConst]
  have h₂ : scalarTreeValue β μ a (.fork c (.cons (.twig z) cs)) x = Q := by
    simp only [Q,E,G,scalarTreeValue,max_eq_right hac.le,scalarForestValue,scalarTreeValue_twig]
    rfl
  have h₃ (r : Paper.Overlap) (hr : r ∈ Ioo a c) :
      scalarTreeValue β μ a (CompactTree.branchAt r z (.fork c cs)) x = P r := by
    simp only [P,payoffMarkMoment,CompactTree.branchAt,scalarTreeValue,max_eq_right hr.1.le,scalarForestValue,
      scalarTreeValue_twig,mul_one,max_eq_right hr.2.le]
    congr 1
    funext y
    exact mul_comm _ _
  have hP : P c = Q := by
    have he : compactTransition β μ c c G = G := funext (compactTransition_self β hβ μ c j.continuous.measurable)
    simp only [P,Q,payoffMarkMoment,E,he]
  have hPm : Measurable P :=
    ((continuous_payoffMarkMoment_family β μ a c j).comp (continuous_id.prodMk continuous_const)).measurable
  have hPi : Integrable P ν := (integrable_const (j.bound:ℝ)).mono' hPm.aestronglyMeasurable
    (.of_forall fun r => payoffMarkMoment_bound β μ a c r j x)
  have h0 : zeroOverlap ∉ Ioo a c := fun h => (not_lt_of_ge a.property.1) h.1
  have hI : (∫ r in Ioo a c, scalarTreeValue β μ a (CompactTree.branchAt r z (.fork c cs)) x ∂w.free) =
      (∫ r in Ioc a c, P r ∂ν)-ν.real {c}*Q := by
    rw [setIntegral_congr_fun measurableSet_Ioo h₃]
    change (∫ r, P r ∂(parisiFreeMeasure μ s).restrict (Ioo a c)) = _
    rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioo h0,scalar_setIntegral_Ioc_split_end ν a c hac P hPi,hP]
    ring
  have hL : w.left c = parisiCDF μ c-ν.real {c} := by
    linear_combination nativeScalarWeights_left_add_atom μ s c
  have hR : w.right c = parisiCDF μ c := rfl
  have h := scalarPayoffNode_balance_all β hβ μ a c hac.le j x
  change CompactTree.choose w z a (.fork c cs) (fun U => scalarTreeValue β μ a U x) = _
  rw [CompactTree.choose,h₁,h₂,hI,hL,hR,scalarTreePayoffJet_first_fork β hβ μ a c hac.le]
  simp only [scalarTreeValue,max_eq_right hac.le]
  change _ = payoffDerivative β μ j a c x+parisiCDF μ a*scalarMagnetization β μ a x*compactTransition β μ a c G x
  change _ = compactTransition β μ a c j.first x+parisiCDF μ c*Q-(∫ r in Ioc a c, P r ∂ν) at h
  linear_combination -h

mutual

  theorem scalarTree_oneMark_all (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
      (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel)
      (T : CompactTree X) (hT : CompactTree.orderedForest a (.cons T .nil)) (z : X) (x : ℝ) :
      CompactTree.choose (nativeScalarWeights μ s) z a T (fun U => scalarTreeValue β μ a U x) =
        (scalarTreePayoffJet β hβ μ a T).first x+
          parisiCDF μ a*scalarMagnetization β μ a x*scalarTreeValue β μ a T x := by
    cases T with
    | leaf A => exact scalarLeaf_oneMark β hβ μ s hs hμ a A z x
    | fork c cs =>
      have hac : a < c := hT.1 c cs rfl
      have hcs : CompactTree.orderedForest c cs := hT.2.1
      exact scalarFork_oneMark β hβ μ s hs hμ a c hac cs z x
        (fun y => scalarForest_oneMark_all β hβ μ s hs hμ c cs hcs z y)
  termination_by structural T

  theorem scalarForest_oneMark_all (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
      (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel)
      (cs : CompactForest X) (hcs : CompactTree.orderedForest a cs) (z : X) (x : ℝ) :
      CompactTree.chooseChildren (nativeScalarWeights μ s) z a cs (fun ds => scalarForestValue β μ a ds x) =
        (scalarForestPayoffJet β hβ μ a cs).first x+
          (cs.length:ℝ)*parisiCDF μ a*scalarMagnetization β μ a x*scalarForestValue β μ a cs x := by
    let w := nativeScalarWeights μ s
    cases cs with
    | nil => simp [CompactTree.chooseChildren,CompactForest.length,scalarForestValue]
    | cons t cs =>
      have ht : CompactTree.orderedForest a (.cons t .nil) := ⟨hcs.1,hcs.2.1,trivial⟩
      have h₁ := scalarTree_oneMark_all β hβ μ s hs hμ a t ht z x
      have h₂ := scalarForest_oneMark_all β hβ μ s hs hμ a cs hcs.2.2 z x
      rw [CompactTree.chooseChildren]
      simp only [scalarForestValue,scalarForestPayoffJet_first_cons,CompactForest.length,Nat.cast_add,Nat.cast_one]
      rw [show (fun U => scalarTreeValue β μ a U x*scalarForestValue β μ a cs x) =
        (fun U => scalarForestValue β μ a cs x*scalarTreeValue β μ a U x) by funext U; ring,
        CompactTree.choose_mulConst,CompactTree.chooseForest_mulConst,h₁,h₂]
      ring
  termination_by structural cs
end

theorem scalarTree_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel)
    (_hCDF : ∀ t ∈ Ioo (a:ℝ) 1, ContinuousAt (parisiCDF μ) t)
    (T : CompactTree X) (hT : CompactTree.orderedForest a (.cons T .nil)) (z : X) (x : ℝ) :
    CompactTree.choose (nativeScalarWeights μ s) z a T (fun U => scalarTreeValue β μ a U x) =
      (scalarTreePayoffJet β hβ μ a T).first x+
        parisiCDF μ a*scalarMagnetization β μ a x*scalarTreeValue β μ a T x :=
  scalarTree_oneMark_all β hβ μ s hs hμ a T hT z x

theorem scalarForest_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel)
    (_hCDF : ∀ t ∈ Ioo (a:ℝ) 1, ContinuousAt (parisiCDF μ) t)
    (cs : CompactForest X) (hcs : CompactTree.orderedForest a cs) (z : X) (x : ℝ) :
    CompactTree.chooseChildren (nativeScalarWeights μ s) z a cs (fun ds => scalarForestValue β μ a ds x) =
      (scalarForestPayoffJet β hβ μ a cs).first x+
        (cs.length:ℝ)*parisiCDF μ a*scalarMagnetization β μ a x*scalarForestValue β μ a cs x :=
  scalarForest_oneMark_all β hβ μ s hs hμ a cs hcs z x

end
end SKSharp.Scalar
