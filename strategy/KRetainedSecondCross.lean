module
public import KRetainedScalarPolynomial
public import KScalarSignedTwigDerivative

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper SKSharp.Heat SKSharp.Thermal
open scoped Classical BigOperators

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def firstTwigSupport (q : ClockLevel) (o x : X) (T : CompactTree X) : Prop :=
  T = .leaf (x ::ₘ o ::ₘ 0) ∨ ∃ r ∈ Ioc q 1, T = CompactTree.branchAt r x (.twig o)

private theorem firstTwigSupport_labels (q : ClockLevel) (o x : X) (T : CompactTree X)
    (h : firstTwigSupport q o x T) : T.labels = x ::ₘ o ::ₘ 0 := by
  rcases h with rfl|⟨r,_,rfl⟩
  · rfl
  · change (o ::ₘ 0)+(x ::ₘ 0)+0 = _
    simpa only [add_zero,Multiset.cons_add,zero_add] using Multiset.cons_swap o x (0:Multiset X)

structure RetainedFresh (q : ClockLevel) (z t : X) (T : CompactTree X) : Prop where
  after : T.forksAfter q
  fresh₁ : z ∉ T.labels
  fresh₂ : t ∉ T.labels

theorem RetainedFresh.twig (q : ClockLevel) (z t o : X) (hz : z ≠ o) (ht : t ≠ o) :
    RetainedFresh q z t (.twig o) :=
  ⟨trivial,by simp [CompactTree.twig,CompactTree.labels,hz],by simp [CompactTree.twig,CompactTree.labels,ht]⟩

theorem firstTwigSupport_fresh (q : ClockLevel) (o x z t : X) (T : CompactTree X)
    (h : firstTwigSupport q o x T) (hzo : z ≠ o) (hzx : z ≠ x) (hto : t ≠ o) (htx : t ≠ x) :
    RetainedFresh q z t T := by
  have hL := firstTwigSupport_labels q o x T h
  refine ⟨?_,by rw [hL]; simp [hzo,hzx],by rw [hL]; simp [hto,htx]⟩
  rcases h with rfl|⟨r,hr,rfl⟩
  · trivial
  · exact ⟨hr.1,trivial,trivial,trivial⟩

def scalarChildResponse (β : ℝ) (μ : Paper.ParisiMeasure) (s : ℝ)
    (q : ClockLevel) (z : X) (T : CompactTree X) (v : ℝ) : ℝ :=
  centeredChild (parisiCDF μ q) (scalarMagnetization β μ q v) (scalarTreeValue β μ q T v)
    (CompactTree.choose (nativeScalarWeights μ s) z q T (fun U => scalarTreeValue β μ q U v))

theorem scalarChildResponse_twig (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel) (z o : X) (v : ℝ) :
    scalarChildResponse β μ s q z (.twig o) v = parisiHessian β μ (q,v) := by
  rw [scalarChildResponse,centeredChild,scalarTwig_oneMark β hβ μ s hs hμ q o z v,scalarTreeValue_twig]
  ring

theorem scalarChildResponse_leaf (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel) (z o x : X) (v : ℝ) :
    scalarChildResponse β μ s q z (.leaf (x ::ₘ o ::ₘ 0)) v = 0 := by
  rw [scalarChildResponse,centeredChild,scalarEvenLeaf_oneMark β hβ μ s hs hμ q o x z v,scalarTreeValue_twoMarks]
  ring

theorem scalarChildResponse_split (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q r : ClockLevel) (hqr : q < r)
    (hCDF : ∀ t ∈ Ioo (q:ℝ) (r:ℝ), ContinuousAt (parisiCDF μ) t) (z o x : X) (v : ℝ) :
    scalarChildResponse β μ s q z (CompactTree.branchAt r x (.twig o)) v = conditionalDerivative β μ gradientSquare q r v := by
  rw [scalarChildResponse,centeredChild,show CompactTree.branchAt r x (.twig o) = scalarPairTree o x r from rfl,
    scalarPair_oneMark_atom β hβ μ s hs hμ q r hqr hCDF o x z v,scalarTreeValue_pair β μ q r hqr.le]
  ring

theorem scalarChildResponse_eq_of_firstTwig (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel)
    (hCDF : ∀ t ∈ Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) t) (z t o x : X) (T : CompactTree X)
    (h : firstTwigSupport q o x T) (v : ℝ) :
    scalarChildResponse β μ s q z T v = scalarChildResponse β μ s q t T v := by
  rcases h with rfl|⟨r,hr,rfl⟩
  · rw [scalarChildResponse_leaf β hβ μ s hs hμ q z o x v,scalarChildResponse_leaf β hβ μ s hs hμ q t o x v]
  · have hc : ∀ t ∈ Ioo (q:ℝ) (r:ℝ), ContinuousAt (parisiCDF μ) t :=
      fun t ht => hCDF t ⟨ht.1,ht.2.trans_le r.property.2⟩
    rw [scalarChildResponse_split β hβ μ s hs hμ q r hr.1 hc z o x v,
      scalarChildResponse_split β hβ μ s hs hμ q r hr.1 hc t o x v]

private theorem scalarRun_retained_indexed_poly (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) {n : ℕ} (T : Fin n → CompactTree X)
    (z t : X) (hzt : z ≠ t) (hFresh : ∀ i, RetainedFresh q z t (T i)) (v : ℝ) :
    let f : CompactTree X → ℝ := fun U => scalarTreeValue β μ q U v
    let A := parisiCDF μ q
    let M := scalarMagnetization β μ q v
    let w := nativeScalarWeights μ s
    CompactTree.run w lower [z,t] (indexedFork q T) (retainedSplitTest q z t f) =
      retainedScalarPolynomial (fun i => f (T i))
        (fun i => CompactTree.choose w z q (T i) f) (fun i => CompactTree.choose w t q (T i) f)
        M (A-(n:ℝ)*A) (A-((n:ℝ)+1)*A) := by
  intro f A M w
  have hLeft : w.left q = A := nativeScalarWeights_left_eq_right μ s q hq
  have hRight : w.right q = A := rfl
  rw [run_retained_indexed_grouped w lower q hq1 (nativeFree_noAtom_of_noAtom μ s hs hμ q hq) T z t hzt
    (fun i => (hFresh i).fresh₁) (fun i => (hFresh i).fresh₂) (fun i => (hFresh i).after),
    retainedIndexedGrouped_scalar β hβ μ w q T z t v,hLeft,hRight]

theorem scalarRun_second_two (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (z t : X) (hzt : z ≠ t) (U V : CompactTree X)
    (hU : RetainedFresh q z t U) (hV : RetainedFresh q z t V) (v : ℝ) :
    CompactTree.run (nativeScalarWeights μ s) lower [z,t] (fork₂ q U V)
        (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) =
      scalarChildResponse β μ s q z U v*scalarChildResponse β μ s q t V v+
        scalarChildResponse β μ s q z V v*scalarChildResponse β μ s q t U v := by
  let T : Fin 2 → CompactTree X := ![U,V]
  have hF (i : Fin 2) : RetainedFresh q z t (T i) := by fin_cases i; exacts [hU,hV]
  change CompactTree.run (nativeScalarWeights μ s) lower [z,t] (indexedFork q T)
      (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) = _
  rw [scalarRun_retained_indexed_poly β hβ μ s hs hμ lower q hq1 hq T z t hzt hF v]
  norm_num
  exact retainedScalarPolynomial_binary _ _ _ _ _

private theorem scalarRun_second_three_indexed (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (z t : X) (hzt : z ≠ t) (T : Fin 3 → CompactTree X)
    (hF : ∀ i, RetainedFresh q z t (T i)) (v : ℝ)
    (hCost : ∀ i, scalarChildResponse β μ s q z (T i) v = scalarChildResponse β μ s q t (T i) v) :
    let F (i : Fin 3) := scalarTreeValue β μ q (T i) v
    let D (i : Fin 3) := scalarChildResponse β μ s q z (T i) v
    CompactTree.run (nativeScalarWeights μ s) lower [z,t] (indexedFork q T)
        (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) =
      2*(D 0*D 1*F 2+D 0*D 2*F 1+D 1*D 2*F 0) := by
  intro F D
  rw [scalarRun_retained_indexed_poly β hβ μ s hs hμ lower q hq1 hq T z t hzt hF v]
  norm_num
  apply retainedScalarPolynomial_ternary
  funext i
  unfold scalarChildResponse centeredChild at hCost
  exact sub_left_injective (hCost i)

theorem scalarRun_second_three_left (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (z t a b : X) (hzt : z ≠ t) (U : CompactTree X)
    (hU : RetainedFresh q z t U) (ha : RetainedFresh q z t (.twig a)) (hb : RetainedFresh q z t (.twig b))
    (v : ℝ) (hCost : scalarChildResponse β μ s q z U v = scalarChildResponse β μ s q t U v) :
    CompactTree.run (nativeScalarWeights μ s) lower [z,t] (fork₃ q (.twig a) U (.twig b))
        (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) =
      2*(2*scalarMagnetization β μ q v*parisiHessian β μ (q,v)*scalarChildResponse β μ s q z U v+
        scalarTreeValue β μ q U v*parisiHessian β μ (q,v)^2) := by
  let T : Fin 3 → CompactTree X := ![.twig a,U,.twig b]
  have hF (i : Fin 3) : RetainedFresh q z t (T i) := by fin_cases i; exacts [ha,hU,hb]
  have hC (i : Fin 3) : scalarChildResponse β μ s q z (T i) v = scalarChildResponse β μ s q t (T i) v := by
    fin_cases i
    · change scalarChildResponse β μ s q z (.twig a) v = scalarChildResponse β μ s q t (.twig a) v
      rw [scalarChildResponse_twig β hβ μ s hs hμ q z a v,scalarChildResponse_twig β hβ μ s hs hμ q t a v]
    · exact hCost
    · change scalarChildResponse β μ s q z (.twig b) v = scalarChildResponse β μ s q t (.twig b) v
      rw [scalarChildResponse_twig β hβ μ s hs hμ q z b v,scalarChildResponse_twig β hβ μ s hs hμ q t b v]
  change CompactTree.run (nativeScalarWeights μ s) lower [z,t] (indexedFork q T)
      (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) = _
  rw [scalarRun_second_three_indexed β hβ μ s hs hμ lower q hq1 hq z t hzt T hF v hC]
  simp only [show T 0 = .twig a from rfl,show T 1 = U from rfl,show T 2 = .twig b from rfl,
    scalarChildResponse_twig β hβ μ s hs hμ,scalarTreeValue_twig]
  ring

theorem scalarRun_second_three_right (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (z t a b : X) (hzt : z ≠ t) (U : CompactTree X)
    (hU : RetainedFresh q z t U) (ha : RetainedFresh q z t (.twig a)) (hb : RetainedFresh q z t (.twig b))
    (v : ℝ) (hCost : scalarChildResponse β μ s q z U v = scalarChildResponse β μ s q t U v) :
    CompactTree.run (nativeScalarWeights μ s) lower [z,t] (fork₃ q (.twig a) (.twig b) U)
        (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) =
      2*(2*scalarMagnetization β μ q v*parisiHessian β μ (q,v)*scalarChildResponse β μ s q z U v+
        scalarTreeValue β μ q U v*parisiHessian β μ (q,v)^2) := by
  let T : Fin 3 → CompactTree X := ![.twig a,.twig b,U]
  have hF (i : Fin 3) : RetainedFresh q z t (T i) := by fin_cases i; exacts [ha,hb,hU]
  have hC (i : Fin 3) : scalarChildResponse β μ s q z (T i) v = scalarChildResponse β μ s q t (T i) v := by
    fin_cases i
    · change scalarChildResponse β μ s q z (.twig a) v = scalarChildResponse β μ s q t (.twig a) v
      rw [scalarChildResponse_twig β hβ μ s hs hμ q z a v,scalarChildResponse_twig β hβ μ s hs hμ q t a v]
    · change scalarChildResponse β μ s q z (.twig b) v = scalarChildResponse β μ s q t (.twig b) v
      rw [scalarChildResponse_twig β hβ μ s hs hμ q z b v,scalarChildResponse_twig β hβ μ s hs hμ q t b v]
    · exact hCost
  change CompactTree.run (nativeScalarWeights μ s) lower [z,t] (indexedFork q T)
      (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) = _
  rw [scalarRun_second_three_indexed β hβ μ s hs hμ lower q hq1 hq z t hzt T hF v hC]
  simp only [show T 0 = .twig a from rfl,show T 1 = .twig b from rfl,show T 2 = U from rfl,
    scalarChildResponse_twig β hβ μ s hs hμ,scalarTreeValue_twig]
  ring

theorem scalarRun_second_four (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (z t : X) (hzt : z ≠ t) (o p x y : X)
    (hO : RetainedFresh q z t (.twig o)) (hP : RetainedFresh q z t (.twig p))
    (hX : RetainedFresh q z t (.twig x)) (hY : RetainedFresh q z t (.twig y)) (v : ℝ) :
    CompactTree.run (nativeScalarWeights μ s) lower [z,t] (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p))
      (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) =
      12*(parisiHessian β μ (q,v))^2*(scalarMagnetization β μ q v)^2 := by
  let tags : Fin 4 → X := ![y,x,o,p]
  let T (i : Fin 4) := CompactTree.twig (tags i)
  have hF (i : Fin 4) : RetainedFresh q z t (T i) := by fin_cases i; exacts [hY,hX,hO,hP]
  let M := scalarMagnetization β μ q v
  let A := parisiCDF μ q
  let H := parisiHessian β μ (q,v)
  have hV (i : Fin 4) : scalarTreeValue β μ q (T i) v = M := scalarTreeValue_twig β μ q (tags i) v
  have hC (r : X) (i : Fin 4) : CompactTree.choose (nativeScalarWeights μ s) r q (T i)
      (fun U => scalarTreeValue β μ q U v) = H+A*M^2 := scalarTwig_oneMark β hβ μ s hs hμ q (tags i) r v
  change CompactTree.run (nativeScalarWeights μ s) lower [z,t] (indexedFork q T)
      (retainedSplitTest q z t (fun T => scalarTreeValue β μ q T v)) = _
  rw [scalarRun_retained_indexed_poly β hβ μ s hs hμ lower q hq1 hq T z t hzt hF v]
  norm_num
  change retainedScalarPolynomial _ _ _ M (A-4*A) (A-5*A) = 12*H^2*M^2
  rw [retainedScalarPolynomial_quaternary_of_const A M _ _ _ M (H+A*M^2) hV (hC z) (hC t)]
  unfold centeredChild
  ring

end
end SKSharp.Scalar
