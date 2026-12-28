module
public import KScalarTreeOneMark
public import KScalarSelectedTree

@[expose] public section

open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Topology Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def maskedScalarTree (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (keep : X → Bool) (T : CompactTree X) : ℝ → ℝ :=
  scalarTreeValue β μ a (selectTreeMarks keep T)

def maskedScalarForest (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (keep : X → Bool) (cs : CompactForest X) : ℝ → ℝ :=
  scalarForestValue β μ a (selectForestMarks keep cs)

mutual
  def selectShapeMarks (keep : X → Bool) : CompactShape X → CompactShape X
    | .leaf A => .leaf (A.filter (fun x => keep x = true))
    | .fork cs => .fork (selectForestShapeMarks keep cs)

  def selectForestShapeMarks (keep : X → Bool) : CompactForestShape X → CompactForestShape X
    | .nil => .nil
    | .cons t ts => .cons (selectShapeMarks keep t) (selectForestShapeMarks keep ts)
end

mutual
  def selectClockMarks (keep : X → Bool) : (T : CompactShape X) → clocks T → clocks (selectShapeMarks keep T)
    | .leaf _, q => q
    | .fork cs, q => (q.1,selectForestClockMarks keep cs q.2)

  def selectForestClockMarks (keep : X → Bool) :
      (cs : CompactForestShape X) → forestClocks cs → forestClocks (selectForestShapeMarks keep cs)
    | .nil, q => q
    | .cons t ts, q => (selectClockMarks keep t q.1,selectForestClockMarks keep ts q.2)
end

mutual
  theorem continuous_selectClockMarks (keep : X → Bool) :
      (T : CompactShape X) → Continuous (selectClockMarks keep T)
    | .leaf _ => continuous_id
    | .fork cs => continuous_fst.prodMk ((continuous_selectForestClockMarks keep cs).comp continuous_snd)

  theorem continuous_selectForestClockMarks (keep : X → Bool) :
      (cs : CompactForestShape X) → Continuous (selectForestClockMarks keep cs)
    | .nil => continuous_id
    | .cons t ts => ((continuous_selectClockMarks keep t).comp continuous_fst).prodMk
        ((continuous_selectForestClockMarks keep ts).comp continuous_snd)
end

mutual
  theorem realize_selectClockMarks (keep : X → Bool) :
      (T : CompactShape X) → ∀ q : clocks T,
        realize (selectShapeMarks keep T) (selectClockMarks keep T q) = selectTreeMarks keep (realize T q)
    | .leaf _, _ => rfl
    | .fork cs, q => by
      change CompactTree.fork q.1 (realizeForest (selectForestShapeMarks keep cs) (selectForestClockMarks keep cs q.2)) =
        CompactTree.fork q.1 (selectForestMarks keep (realizeForest cs q.2))
      rw [realize_selectForestClockMarks keep cs q.2]

  theorem realize_selectForestClockMarks (keep : X → Bool) :
      (cs : CompactForestShape X) → ∀ q : forestClocks cs,
        realizeForest (selectForestShapeMarks keep cs) (selectForestClockMarks keep cs q) =
          selectForestMarks keep (realizeForest cs q)
    | .nil, _ => rfl
    | .cons t ts, q => by
      change CompactForest.cons (realize (selectShapeMarks keep t) (selectClockMarks keep t q.1))
        (realizeForest (selectForestShapeMarks keep ts) (selectForestClockMarks keep ts q.2)) =
        CompactForest.cons (selectTreeMarks keep (realize t q.1)) (selectForestMarks keep (realizeForest ts q.2))
      rw [realize_selectClockMarks keep t q.1,realize_selectForestClockMarks keep ts q.2]
end

theorem maskedScalarForest_borel (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel) (keep : X → Bool) :
    ForestTestMeasurable (fun y : ℝ => fun cs => maskedScalarForest β μ a keep cs y) := by
  intro S
  let S' := selectForestShapeMarks keep S
  let _ : BorelSpace (forestClocks S) := forestClockBorel S
  let _ : BorelSpace (forestClocks S') := forestClockBorel S'
  let _ : SecondCountableTopology (forestClocks S) := forestClockSecondCountable S
  let _ : SecondCountableTopology (forestClocks S') := forestClockSecondCountable S'
  have h := (scalarForestValue_borel (X := X) β μ a S').comp
    (measurable_fst.prodMk ((continuous_selectForestClockMarks keep S).measurable.comp measurable_snd))
  simpa only [S',Function.comp_def,maskedScalarForest,realize_selectForestClockMarks] using h

theorem maskedScalarTree_borel (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel) (keep : X → Bool) :
    TreeTestMeasurable (fun y : ℝ => fun T => maskedScalarTree β μ a keep T y) := by
  intro S
  let S' := selectShapeMarks keep S
  let _ : BorelSpace (clocks S) := clockBorel S
  let _ : BorelSpace (clocks S') := clockBorel S'
  let _ : SecondCountableTopology (clocks S) := clockSecondCountable S
  let _ : SecondCountableTopology (clocks S') := clockSecondCountable S'
  have hC : Continuous (fun p : ℝ×clocks S' => ((μ,a,p.1),p.2) : _ → ScalarTreeParameters×clocks S') :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  have h := ((continuous_scalarTreeValue_of_shape β S').comp hC).measurable.comp
    (measurable_fst.prodMk ((continuous_selectClockMarks keep S).measurable.comp measurable_snd))
  simpa only [S',Function.comp_def,maskedScalarTree,realize_selectClockMarks] using h

theorem selectTwig_of_kept (keep : X → Bool) (z : X) (hz : keep z = true) :
    selectTreeMarks keep (CompactTree.twig z) = CompactTree.twig z := by
  simp [selectTreeMarks,CompactTree.twig,hz]

theorem selectTwig_of_ignored (keep : X → Bool) (z : X) (hz : keep z = false) :
    selectTreeMarks keep (CompactTree.twig z) = .leaf 0 := by
  simp [selectTreeMarks,CompactTree.twig,hz]

mutual
  theorem selectTree_ordered (keep : X → Bool) :
      ∀ (T : CompactTree X), T.orderedForks → (selectTreeMarks keep T).orderedForks
    | .leaf _, _ => trivial
    | .fork q cs, h => selectForest_ordered keep cs q h

  theorem selectForest_ordered (keep : X → Bool) :
      ∀ (cs : CompactForest X) (q : ClockLevel),
        CompactTree.orderedForest q cs → CompactTree.orderedForest q (selectForestMarks keep cs)
    | .nil, _, _ => trivial
    | .cons t ts, q, h => by
      change CompactTree.orderedForest q (.cons (selectTreeMarks keep t) (selectForestMarks keep ts))
      refine ⟨?_,selectTree_ordered keep t h.2.1,selectForest_ordered keep ts q h.2.2⟩
      intro r ds he
      cases t with
      | leaf A => cases he
      | fork p cs =>
        change CompactTree.fork p (selectForestMarks keep cs) = CompactTree.fork r ds at he
        have hp : p = r := (CompactTree.fork.inj he).1
        rw [←hp]
        exact h.1 p cs rfl
end

theorem selectForest_length (keep : X → Bool) (cs : CompactForest X) :
    (selectForestMarks keep cs).length = cs.length := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp only [selectForestMarks,CompactForest.length,ih]

mutual
  theorem choose_selectTree_kept (keep : X → Bool) (w : CompactWeights) (z : X) (hz : keep z = true)
      (a : ClockLevel) (T : CompactTree X) (f : CompactTree X → ℝ) :
      T.choose w z a (fun U => f (selectTreeMarks keep U)) = (selectTreeMarks keep T).choose w z a f := by
    cases T with
    | leaf A =>
      simp only [selectTreeMarks,CompactTree.choose,Multiset.filter_cons,ite_eq_left hz]
      simp only [CompactTree.branchAt,selectTreeMarks,selectForestMarks,selectTwig_of_kept keep z hz,Multiset.singleton_add]
    | fork q cs =>
      simp only [selectTreeMarks,CompactTree.choose]
      rw [choose_selectForest_kept keep w z hz q cs (fun ds => f (.fork q ds))]
      simp only [selectForestMarks,selectTwig_of_kept keep z hz,CompactTree.branchAt,selectTreeMarks,selectForest_length]
  termination_by structural T

  theorem choose_selectForest_kept (keep : X → Bool) (w : CompactWeights) (z : X) (hz : keep z = true)
      (a : ClockLevel) (cs : CompactForest X) (f : CompactForest X → ℝ) :
      CompactTree.chooseChildren w z a cs (fun ds => f (selectForestMarks keep ds)) =
        CompactTree.chooseChildren w z a (selectForestMarks keep cs) f := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [selectForestMarks,CompactTree.chooseChildren]
      rw [choose_selectTree_kept keep w z hz a t (fun U => f (.cons U (selectForestMarks keep ts))),
        choose_selectForest_kept keep w z hz a ts (fun ds => f (.cons (selectTreeMarks keep t) ds))]
  termination_by structural cs
end

theorem maskedTree_kept_oneMark_all (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel)
    (keep : X → Bool) (T : CompactTree X) (hT : CompactTree.orderedForest a (.cons T .nil))
    (z : X) (hz : keep z = true) (x : ℝ) :
    T.choose (nativeScalarWeights μ s) z a (fun U => maskedScalarTree β μ a keep U x) =
      (scalarTreePayoffJet β hβ μ a (selectTreeMarks keep T)).first x+
        parisiCDF μ a*scalarMagnetization β μ a x*maskedScalarTree β μ a keep T x := by
  unfold maskedScalarTree
  rw [choose_selectTree_kept keep _ z hz a T (fun U => scalarTreeValue β μ a U x)]
  exact scalarTree_oneMark_all β hβ μ s hs hμ a _ (selectForest_ordered keep (.cons T .nil) a hT) z x

theorem maskedTree_kept_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : ClockLevel)
    (_hCDF : ∀ t ∈ Ioo (a:ℝ) 1, ContinuousAt (parisiCDF μ) t)
    (keep : X → Bool) (T : CompactTree X) (hT : CompactTree.orderedForest a (.cons T .nil))
    (z : X) (hz : keep z = true) (x : ℝ) :
    T.choose (nativeScalarWeights μ s) z a (fun U => maskedScalarTree β μ a keep U x) =
      (scalarTreePayoffJet β hβ μ a (selectTreeMarks keep T)).first x+
        parisiCDF μ a*scalarMagnetization β μ a x*maskedScalarTree β μ a keep T x :=
  maskedTree_kept_oneMark_all β hβ μ s hs hμ a keep T hT z hz x

theorem scalarTree_compactTransition (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : ClockLevel) (hab : a ≤ b) (T : CompactTree X)
    (hT : ∀ c cs, T = .fork c cs → b ≤ c) (x : ℝ) :
    compactTransition β μ a b (scalarTreeValue β μ b T) x = scalarTreeValue β μ a T x := by
  cases T with
  | leaf A =>
    by_cases h : A.card%2 = 0
    · simp only [scalarTreeValue,h,ite_true,compactTransition_const]
    · simpa only [scalarTreeValue,h,ite_false] using compactTransition_magnetization β hβ μ a b hab x
  | fork c cs =>
    have hbc := hT c cs rfl
    simp only [scalarTreeValue,max_eq_right hbc,max_eq_right (hab.trans hbc)]
    exact (compactTransition_semigroup β hβ μ a b c hab hbc
      (scalarForestValue_control β μ cs c).1.measurable (scalarForestValue_control β μ cs c).2 x).symm

theorem maskedScalarForestChoice_transition (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (a c : ClockLevel) (hac : a ≤ c) (keep : X → Bool) (cs : CompactForest X) (z : X) (x : ℝ) :
    CompactTree.chooseChildren (nativeScalarWeights μ s) z c cs (fun ds =>
      compactTransition β μ a c (maskedScalarForest β μ c keep ds) x) =
    compactTransition β μ a c (fun y =>
      CompactTree.chooseChildren (nativeScalarWeights μ s) z c cs (fun ds => maskedScalarForest β μ c keep ds y)) x := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let Y (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a c hac (x,W)
  have hY : Measurable Y :=
    (measurable_parisiPhysicalRestartEndpoint β hβ μ a c hac).comp (measurable_const.prodMk measurable_id)
  let F (W : C(Paper.Overlap,ℝ)) (ds : CompactForest X) := maskedScalarForest β μ c keep ds (Y W)
  have hF : ForestTestMeasurable F := by
    intro S
    exact (maskedScalarForest_borel β μ c keep S).comp ((hY.comp measurable_fst).prodMk measurable_snd)
  have hBound (W : C(Paper.Overlap,ℝ)) (ds : CompactForest X) : ‖F W ds‖ ≤ 1 :=
    (scalarForestValue_control β μ (selectForestMarks keep ds) c).2 (Y W)
  simp only [compactTransition_of_le β μ hac,scalarTransitionExpectation]
  exact CompactForest.choose_integral canonicalWienerMeasure w (nativeScalarWeights_bounded μ s hs)
    zero_le_one (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) z c cs F hF hBound

end
end SKSharp.Scalar
