module
public import KScalarMaskMass
public import KRetainedArityAlgebra

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper SKSharp.Heat SKSharp.Thermal
open scoped Topology
open scoped Classical BigOperators

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem valueProd_update {n : ℕ} (T : Fin n → CompactTree X) (f : CompactTree X → ℝ) (i : Fin n)
    (U : CompactTree X) :
    (∏ j, f (Function.update T i U j)) = f U*productExcept (fun j => f (T j)) i := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem valueProd_update_two {n : ℕ} (T : Fin n → CompactTree X) (f : CompactTree X → ℝ)
    (i j : Fin n) (hji : j ≠ i) (U V : CompactTree X) :
    (∏ k, f (Function.update (Function.update T i U) j V k)) =
      f U*f V*productExceptTwo (fun k => f (T k)) i j := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ _⟩
  rw [←Finset.mul_prod_erase _ _ hi,Function.update_of_ne hji.symm,Function.update_self]
  rw [←mul_assoc,mul_comm (f V) (f U)]
  congr 1
  have hs : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
    ext k
    simp [and_comm]
  apply Finset.prod_congr hs
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]

set_option maxHeartbeats 1050000 in
theorem retainedIndexedGrouped_product (w : CompactWeights) (q : ClockLevel) {n : ℕ}
    (T : Fin n → CompactTree X) (x y : X) (f : CompactTree X → ℝ) (leaf : X → ℝ)
    (hfork : ∀ V : Fin n → CompactTree X, f (indexedFork q V) = ∏ i, f (V i))
    (hat : ∀ (V : Fin n → CompactTree X) (z : X), f (atFork q V z) = leaf z*(∏ i, f (V i)))
    (hboth : f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) =
      (leaf x*leaf y)*(∏ i,f (T i))) :
    let V (i : Fin n) := f (T i)
    let U (i : Fin n) := CompactTree.choose w x q (T i) f
    let W (i : Fin n) := CompactTree.choose w y q (T i) f
    let a := w.left q-(n:ℝ)*w.right q
    let b := w.left q-((n:ℝ)+1)*w.right q
    retainedIndexedGrouped w q T x y f =
      (∑ i,U i*((∑ j, if j=i then 0 else W j*productExceptTwo V i j)+a*leaf y*productExcept V i))+
        a*((∑ j,W j*(leaf x*productExcept V j))+b*((leaf x*leaf y)*(∏ i,V i))) := by
  let a := w.left q-(n:ℝ)*w.right q
  let b := w.left q-((n:ℝ)+1)*w.right q
  let V (i : Fin n) := f (T i)
  let C (z : X) (j : Fin n) := CompactTree.choose w z q (T j)
  have hD (i j : Fin n) (hji : j ≠ i) (U : CompactTree X) :
      C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))) =
        f U*(C y j f*productExceptTwo V i j) := by
    have he (W : CompactTree X) : f (indexedFork q (Function.update (Function.update T i U) j W)) =
        (f U*productExceptTwo V i j)*f W := by
      rw [hfork, valueProd_update_two T f i j hji U W]
      change f U*f W*productExceptTwo V i j = _
      ring
    change CompactTree.choose w y q (T j) _ = _
    rw [funext he,CompactTree.choose_mulConst]
    change (f U*productExceptTwo V i j)*C y j f = _
    ring
  have hBirth (i : Fin n) (U : CompactTree X) (z : X) :
      f (atFork q (Function.update T i U) z) = f U*(leaf z*productExcept V i) := by
    rw [hat, valueProd_update T f i U]
    ring
  have hFirst (i : Fin n) (U : CompactTree X) :
      (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))))+
        a*f (atFork q (Function.update T i U) y) =
      ((∑ j, if j=i then 0 else C y j f*productExceptTwo V i j)+a*leaf y*productExcept V i)*f U := by
    have hSum : (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W)))) =
        f U*(∑ j, if j=i then 0 else C y j f*productExceptTwo V i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · simp [hji]
      · rw [ite_eq_right hji,ite_eq_right hji,hD i j hji U]
    rw [hSum,hBirth]
    ring
  have hRow (i : Fin n) :
      C x i (fun U =>
        (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))))+
          a*f (atFork q (Function.update T i U) y)) =
        C x i f*((∑ j, if j=i then 0 else C y j f*productExceptTwo V i j)+a*leaf y*productExcept V i) := by
    change CompactTree.choose w x q (T i) _ = _
    rw [funext (hFirst i),CompactTree.choose_mulConst]
    exact mul_comm _ _
  have hSecond (j : Fin n) : C y j (fun U => f (atFork q (Function.update T j U) x)) =
      C y j f*(leaf x*productExcept V j) := by
    have he (U : CompactTree X) : f (atFork q (Function.update T j U) x) = (leaf x*productExcept V j)*f U := by
      rw [hBirth]
      exact mul_comm _ _
    change CompactTree.choose w y q (T j) _ = _
    rw [funext he,CompactTree.choose_mulConst]
    exact mul_comm _ _
  have hBoth : f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) = (leaf x*leaf y)*(∏ j,V j) := hboth
  change (∑ i,C x i (fun U =>
    (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))))+
      a*f (atFork q (Function.update T i U) y)))+
    a*((∑ j,C y j (fun U => f (atFork q (Function.update T j U) x)))+
      b*f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T))))) = _
  simp only [hRow,hSecond,hBoth]
  rfl

def maskedLeafValue (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel) (keep : X → Bool) (z : X) (v : ℝ) : ℝ :=
  if keep z then scalarMagnetization β μ q v else 1

@[simp] theorem maskedScalarTree_twig (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel) (keep : X → Bool)
    (z : X) (v : ℝ) :
    maskedScalarTree β μ q keep (.twig z) v = maskedLeafValue β μ q keep z v := by
  cases h : keep z with
  | false => simp [maskedScalarTree,maskedLeafValue,h,selectTwig_of_ignored keep z h,scalarTreeValue]
  | true => simp [maskedScalarTree,maskedLeafValue,h,selectTwig_of_kept keep z h]

theorem maskedForest_indexed (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel) (keep : X → Bool)
    {n : ℕ} (T : Fin n → CompactTree X) (v : ℝ) :
    maskedScalarForest β μ q keep (indexedForest T) v = ∏ i, maskedScalarTree β μ q keep (T i) v := by
  induction n with
  | zero => simp [indexedForest,maskedScalarForest,selectForestMarks,scalarForestValue]
  | succ n ih =>
    rw [indexedForest,Fin.prod_univ_succ]
    have eq : maskedScalarForest β μ q keep (.cons (T 0) (indexedForest fun i => T i.succ)) v =
        maskedScalarTree β μ q keep (T 0) v*maskedScalarForest β μ q keep (indexedForest fun i => T i.succ) v := rfl
    rw [eq,ih]

theorem maskedTree_indexedFork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : ClockLevel) (keep : X → Bool)
    {n : ℕ} (T : Fin n → CompactTree X) (v : ℝ) :
    maskedScalarTree β μ q keep (indexedFork q T) v = ∏ i, maskedScalarTree β μ q keep (T i) v := by
  change scalarTreeValue β μ q (.fork q (selectForestMarks keep (indexedForest T))) v = _
  rw [scalarTreeValue_fork_on_level β hβ μ]
  exact maskedForest_indexed β μ q keep T v

theorem maskedTree_atFork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : ClockLevel) (keep : X → Bool)
    {n : ℕ} (T : Fin n → CompactTree X) (z : X) (v : ℝ) :
    maskedScalarTree β μ q keep (atFork q T z) v =
      maskedLeafValue β μ q keep z v*(∏ i, maskedScalarTree β μ q keep (T i) v) := by
  change scalarTreeValue β μ q (.fork q (.cons (selectTreeMarks keep (.twig z))
    (selectForestMarks keep (indexedForest T)))) v = _
  rw [scalarTreeValue_fork_on_level β hβ μ,scalarForestValue]
  exact congrArg₂ (· * ·) (maskedScalarTree_twig β μ q keep z v) (maskedForest_indexed β μ q keep T v)

theorem maskedTree_twoBirths (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : ClockLevel) (keep : X → Bool)
    {n : ℕ} (T : Fin n → CompactTree X) (x y : X) (v : ℝ) :
    maskedScalarTree β μ q keep (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) v =
      (maskedLeafValue β μ q keep x v*maskedLeafValue β μ q keep y v)*(∏ i, maskedScalarTree β μ q keep (T i) v) := by
  have h (z : X) := maskedScalarTree_twig β μ q keep z v
  change scalarTreeValue β μ q (.fork q (.cons (selectTreeMarks keep (.twig y))
    (.cons (selectTreeMarks keep (.twig x)) (selectForestMarks keep (indexedForest T))))) v = _
  rw [scalarTreeValue_fork_on_level β hβ μ]
  change maskedScalarTree β μ q keep (.twig y) v *
    (maskedScalarTree β μ q keep (.twig x) v*maskedScalarForest β μ q keep (indexedForest T) v) = _
  rw [h,h,maskedForest_indexed β μ q keep]
  ring

def maskedChildSlope (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : ClockLevel) (keep : X → Bool)
    (z : X) (T : CompactTree X) (v : ℝ) : ℝ :=
  if keep z then (scalarTreePayoffJet β hβ μ q (selectTreeMarks keep T)).first v else 0

theorem maskedTree_oneMark_all (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel)
    (keep : X → Bool) (T : CompactTree X) (hT : CompactTree.orderedForest q (.cons T .nil))
    (z : X) (v : ℝ) :
    T.choose (nativeScalarWeights μ s) z q (fun U => maskedScalarTree β μ q keep U v) =
      maskedChildSlope β hβ μ q keep z T v+parisiCDF μ q*maskedLeafValue β μ q keep z v*maskedScalarTree β μ q keep T v := by
  cases hz : keep z with
  | false =>
    simpa only [maskedChildSlope,maskedLeafValue,hz,Bool.false_eq_true,ite_false,mul_one,zero_add] using
      maskedTree_ignored_oneMark β hβ μ s hs hμ q keep T hT z hz v
  | true =>
    simpa only [maskedChildSlope,maskedLeafValue,hz,ite_true] using
      maskedTree_kept_oneMark_all β hβ μ s hs hμ q keep T hT z hz v

theorem maskedTree_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel)
    (_hCDF : ∀ t ∈ Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) t)
    (keep : X → Bool) (T : CompactTree X) (hT : CompactTree.orderedForest q (.cons T .nil))
    (z : X) (v : ℝ) :
    T.choose (nativeScalarWeights μ s) z q (fun U => maskedScalarTree β μ q keep U v) =
      maskedChildSlope β hβ μ q keep z T v+parisiCDF μ q*maskedLeafValue β μ q keep z v*maskedScalarTree β μ q keep T v :=
  maskedTree_oneMark_all β hβ μ s hs hμ q keep T hT z v

set_option maxHeartbeats 1250000 in

theorem scalarRun_retained_indexed_masked_all (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel)
    (hq1 : q < 1) (hq : (μ:Measure Paper.Overlap) {q} = 0)
    {n : ℕ} (T : Fin n → CompactTree X) (x y : X) (hxy : x ≠ y)
    (hx : ∀ i, x ∉ (T i).labels) (hy : ∀ i, y ∉ (T i).labels)
    (hAfter : ∀ i, (T i).forksAfter q) (hT : ∀ i, CompactTree.orderedForest q (.cons (T i) .nil))
    (keep : X → Bool) (v : ℝ) :
    CompactTree.run (nativeScalarWeights μ s) lower [x,y] (indexedFork q T)
      (retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U v)) =
      retainedCrossing (fun i => maskedScalarTree β μ q keep (T i) v)
        (fun i => maskedChildSlope β hβ μ q keep x (T i) v)
        (fun i => maskedChildSlope β hβ μ q keep y (T i) v) := by
  let w := nativeScalarWeights μ s
  let f (U : CompactTree X) := maskedScalarTree β μ q keep U v
  let m (z : X) := maskedLeafValue β μ q keep z v
  let A := parisiCDF μ q
  have hf : w.free {q} = 0 := nativeFree_noAtom_of_noAtom μ s hs hμ q hq
  have hL : w.left q = A := nativeScalarWeights_left_eq_right μ s q hq
  have hR : w.right q = A := rfl
  rw [run_retained_indexed_grouped w lower q hq1 hf T x y hxy hx hy hAfter,
    retainedIndexedGrouped_product w q T x y f m (fun V => maskedTree_indexedFork β hβ μ q keep V v)
      (fun V z => maskedTree_atFork β hβ μ q keep V z v) (maskedTree_twoBirths β hβ μ q keep T x y v)]
  simp only [hL,hR]
  have hm (z : X) (i : Fin n) : CompactTree.choose w z q (T i) f =
      maskedChildSlope β hβ μ q keep z (T i) v+A*m z*f (T i) :=
    maskedTree_oneMark_all β hβ μ s hs hμ q keep (T i) (hT i) z v
  simp only [hm]
  exact retainedScalarPolynomial_twoFeatures A (m x) (m y) (fun i => f (T i))
    (fun i => maskedChildSlope β hβ μ q keep x (T i) v)
    (fun i => maskedChildSlope β hβ μ q keep y (T i) v)

theorem scalarRun_retained_indexed_masked (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel)
    (hq1 : q < 1) (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (_hCDF : ∀ t ∈ Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) t)
    {n : ℕ} (T : Fin n → CompactTree X) (x y : X) (hxy : x ≠ y)
    (hx : ∀ i, x ∉ (T i).labels) (hy : ∀ i, y ∉ (T i).labels)
    (hAfter : ∀ i, (T i).forksAfter q) (hT : ∀ i, CompactTree.orderedForest q (.cons (T i) .nil))
    (keep : X → Bool) (v : ℝ) :
    CompactTree.run (nativeScalarWeights μ s) lower [x,y] (indexedFork q T)
      (retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U v)) =
      retainedCrossing (fun i => maskedScalarTree β μ q keep (T i) v)
        (fun i => maskedChildSlope β hβ μ q keep x (T i) v)
        (fun i => maskedChildSlope β hβ μ q keep y (T i) v) :=
  scalarRun_retained_indexed_masked_all β hβ μ s hs hμ lower q hq1 hq T x y hxy hx hy hAfter hT keep v

end
end SKSharp.Scalar
