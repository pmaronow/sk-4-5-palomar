module
public import KScalarMask

@[expose] public section

open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Topology Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem nativeScalarWeights_left_sub_free (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a c : ClockLevel) (hac : a < c) :
    (nativeScalarWeights μ s).left c-(nativeScalarWeights μ s).free.real (Ioo a c) = parisiCDF μ a := by
  let ν := (μ : Measure Paper.Overlap)
  have h0 : zeroOverlap ∉ Ioo a c := fun h => (not_lt_of_ge a.property.1) h.1
  have hF : (nativeScalarWeights μ s).free.real (Ioo a c) = ν.real (Ioo a c) := by
    rw [←measureReal_restrict_apply_univ (μ := (nativeScalarWeights μ s).free),
      ←measureReal_restrict_apply_univ (μ := ν),
      show (nativeScalarWeights μ s).free.restrict (Ioo a c) = ν.restrict (Ioo a c) from
        nativeFree_restrict_eq μ s hs hμ measurableSet_Ioo h0]
  have hS : Iic a ∪ Ioo a c = Iio c := by
    ext q
    change q ≤ a ∨ (a < q ∧ q < c) ↔ q < c
    constructor
    · rintro (h|h)
      · exact h.trans_lt hac
      · exact h.2
    · intro h
      exact (le_or_gt q a).elim Or.inl fun ha => Or.inr ⟨ha,h⟩
  have hd : Disjoint (Iic a) (Ioo a c) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx) hy.1
  rw [hF]
  change ν.real (Iio c)-ν.real (Ioo a c) = ν.real (Iic a)
  rw [←hS,measureReal_union hd measurableSet_Ioo]
  ring

private theorem maskedTree_branch_ignored (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a q : ClockLevel) (haq : a ≤ q) (keep : X → Bool) (T : CompactTree X)
    (hT : ∀ c cs, T = .fork c cs → q ≤ c) (z : X) (hz : keep z = false) (x : ℝ) :
    maskedScalarTree β μ a keep (CompactTree.branchAt q z T) x = maskedScalarTree β μ a keep T x := by
  have hO (c : ClockLevel) (cs : CompactForest X) (he : selectTreeMarks keep T = .fork c cs) : q ≤ c := by
    cases T with
    | leaf _ => cases he
    | fork r ds =>
      change CompactTree.fork r (selectForestMarks keep ds) = CompactTree.fork c cs at he
      have hr : r = c := (CompactTree.fork.inj he).1
      rw [←hr]
      exact hT r ds rfl
  simp only [maskedScalarTree,CompactTree.branchAt,selectTreeMarks,selectForestMarks,selectTwig_of_ignored keep z hz,
    scalarTreeValue,max_eq_right haq,scalarForestValue,Multiset.card_zero,Nat.zero_mod,ite_true,mul_one]
  exact scalarTree_compactTransition β hβ μ a q haq (selectTreeMarks keep T) hO x

private theorem nativeScalarLeaf_mass (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel) (z : X) :
    1-(nativeScalarWeights μ s).free.real (Ioc a 1) = parisiCDF μ a := by
  have h := scalarTwig_oneMark_const μ s hs hμ a z z
  simpa only [CompactTree.twig,CompactTree.choose,setIntegral_const,smul_eq_mul,mul_one] using h

private theorem maskedLeaf_ignored_mass (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel) (keep : X → Bool)
    (A : Multiset X) (z : X) (hz : keep z = false) (x : ℝ) :
    CompactTree.choose (nativeScalarWeights μ s) z a (.leaf A) (fun U => maskedScalarTree β μ a keep U x) =
      parisiCDF μ a*maskedScalarTree β μ a keep (.leaf A) x := by
  have hC : maskedScalarTree β μ a keep (.leaf (z ::ₘ A)) x = maskedScalarTree β μ a keep (.leaf A) x := by
    simp only [maskedScalarTree,selectTreeMarks,Multiset.filter_cons,Bool.false_eq_true,hz,ite_false,zero_add]
  have hB (r : ClockLevel) (hr : r ∈ Ioc a 1) :
      maskedScalarTree β μ a keep (CompactTree.branchAt r z (.leaf A)) x =
        maskedScalarTree β μ a keep (.leaf A) x :=
    maskedTree_branch_ignored β hβ μ a r hr.1.le keep (.leaf A) (by intro _ _ h;cases h) z hz x
  rw [CompactTree.choose,hC,setIntegral_congr_fun measurableSet_Ioc hB,setIntegral_const,smul_eq_mul,
    ←nativeScalarLeaf_mass μ s hs hμ a z]
  ring

private theorem maskedFork_ignored_mass (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a c : ClockLevel) (hac : a < c) (keep : X → Bool)
    (cs : CompactForest X) (z : X) (hz : keep z = false) (x : ℝ)
    (hinner : ∀ y, CompactTree.chooseChildren (nativeScalarWeights μ s) z c cs
      (fun ds => maskedScalarForest β μ c keep ds y) =
        (cs.length:ℝ)*parisiCDF μ c*maskedScalarForest β μ c keep cs y) :
    CompactTree.choose (nativeScalarWeights μ s) z a (.fork c cs) (fun U => maskedScalarTree β μ a keep U x) =
      parisiCDF μ a*maskedScalarTree β μ a keep (.fork c cs) x := by
  let w := nativeScalarWeights μ s
  let V := maskedScalarTree β μ a keep (.fork c cs) x
  have hC : CompactTree.chooseChildren w z c cs (fun ds => maskedScalarTree β μ a keep (.fork c ds) x) =
      (cs.length:ℝ)*parisiCDF μ c*V := by
    simp only [maskedScalarTree,selectTreeMarks,scalarTreeValue,max_eq_right hac.le]
    change CompactTree.chooseChildren w z c cs
      (fun ds => compactTransition β μ a c (maskedScalarForest β μ c keep ds) x) = _
    rw [maskedScalarForestChoice_transition β hβ μ s hs a c hac.le,funext hinner,
      compactTransition_mulConst]
    simp only [V,maskedScalarTree,selectTreeMarks,scalarTreeValue,max_eq_right hac.le,maskedScalarForest]
  have hT : maskedScalarTree β μ a keep (.fork c (.cons (.twig z) cs)) x = V := by
    simp only [V,maskedScalarTree,selectTreeMarks,selectForestMarks,selectTwig_of_ignored keep z hz,
      scalarTreeValue,max_eq_right hac.le,scalarForestValue,Multiset.card_zero,Nat.zero_mod,ite_true,one_mul]
  have hB (r : ClockLevel) (hr : r ∈ Ioo a c) :
      maskedScalarTree β μ a keep (CompactTree.branchAt r z (.fork c cs)) x = V := by
    apply maskedTree_branch_ignored β hβ μ a r hr.1.le keep (.fork c cs) ?_ z hz
    intro _ _ he
    cases he
    exact hr.2.le
  change CompactTree.choose w z a (.fork c cs) (fun U => maskedScalarTree β μ a keep U x) = parisiCDF μ a*V
  rw [CompactTree.choose,hC,hT,setIntegral_congr_fun measurableSet_Ioo hB,setIntegral_const,smul_eq_mul,
    ←nativeScalarWeights_left_sub_free μ s hs hμ a c hac]
  change _ + (w.left c - _ * parisiCDF μ c) * _ - _ = _
  ring

mutual

  theorem maskedTree_ignored_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
      (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel) (keep : X → Bool)
      (T : CompactTree X) (hT : CompactTree.orderedForest a (.cons T .nil)) (z : X) (hz : keep z = false) (x : ℝ) :
      T.choose (nativeScalarWeights μ s) z a (fun U => maskedScalarTree β μ a keep U x) =
        parisiCDF μ a*maskedScalarTree β μ a keep T x := by
    cases T with
    | leaf A => exact maskedLeaf_ignored_mass β hβ μ s hs hμ a keep A z hz x
    | fork c cs =>
      exact maskedFork_ignored_mass β hβ μ s hs hμ a c (hT.1 c cs rfl) keep cs z hz x
        (fun y => maskedForest_ignored_oneMark β hβ μ s hs hμ c keep cs hT.2.1 z hz y)
  termination_by structural T

  theorem maskedForest_ignored_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
      (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel) (keep : X → Bool)
      (cs : CompactForest X) (hcs : CompactTree.orderedForest a cs) (z : X) (hz : keep z = false) (x : ℝ) :
      CompactTree.chooseChildren (nativeScalarWeights μ s) z a cs (fun ds => maskedScalarForest β μ a keep ds x) =
        (cs.length:ℝ)*parisiCDF μ a*maskedScalarForest β μ a keep cs x := by
    cases cs with
    | nil => simp [CompactTree.chooseChildren,CompactForest.length,maskedScalarForest,selectForestMarks,scalarForestValue]
    | cons t cs =>
      have ht : CompactTree.orderedForest a (.cons t .nil) := ⟨hcs.1,hcs.2.1,trivial⟩
      have h₁ := maskedTree_ignored_oneMark β hβ μ s hs hμ a keep t ht z hz x
      have h₂ := maskedForest_ignored_oneMark β hβ μ s hs hμ a keep cs hcs.2.2 z hz x
      simp only [CompactTree.chooseChildren,CompactForest.length,Nat.cast_add,Nat.cast_one]
      have hV (U : CompactTree X) (ds : CompactForest X) : maskedScalarForest β μ a keep (.cons U ds) x =
          maskedScalarTree β μ a keep U x*maskedScalarForest β μ a keep ds x := rfl
      simp only [hV]
      rw [show (fun U => maskedScalarTree β μ a keep U x*maskedScalarForest β μ a keep cs x) =
        (fun U => maskedScalarForest β μ a keep cs x*maskedScalarTree β μ a keep U x) by funext U; ring,
        CompactTree.choose_mulConst,CompactTree.chooseForest_mulConst,h₁,h₂]
      ring
  termination_by structural cs
end

end
end SKSharp.Scalar
