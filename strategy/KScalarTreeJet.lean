module
public import KScalarPayoffNode
public import KScalarSignedTwigDerivative
public import KLaterTwigMoments

@[expose] public section

open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Topology Classical NNReal

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

mutual

  def scalarTreePayoffJet (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (a : ClockLevel) :
      (T : CompactTree X) → BoundedPayoffJet (scalarTreeValue β μ a T)
    | .leaf marks =>
      if h : marks.card % 2 = 0 then
        (show (fun _ : ℝ => (1:ℝ)) = scalarTreeValue β μ a (.leaf marks) by
          simp [scalarTreeValue,h]) ▸ BoundedPayoffJet.const 1
      else
        (show scalarMagnetization β μ a = scalarTreeValue β μ a (.leaf marks) by
          simp [scalarTreeValue,h]) ▸ magnetizationPayoffJet β μ a
    | .fork q cs =>
      (scalarForestPayoffJet β hβ μ (max a q) cs).continuation β hβ μ a q

  def scalarForestPayoffJet (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (a : ClockLevel) :
      (cs : CompactForest X) → BoundedPayoffJet (scalarForestValue β μ a cs)
    | .nil => BoundedPayoffJet.const 1
    | .cons t cs => (scalarTreePayoffJet β hβ μ a t).mul (scalarForestPayoffJet β hβ μ a cs)
end

@[simp] theorem scalarTreePayoffJet_first_leaf_even (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (marks : Multiset X) (h : marks.card % 2 = 0) :
    (scalarTreePayoffJet β hβ μ a (.leaf marks)).first = fun _ => 0 := by
  funext x
  apply ((scalarTreePayoffJet β hβ μ a (.leaf marks)).hasFirst x).unique
  simpa only [scalarTreeValue,h,ite_true] using hasDerivAt_const x (1:ℝ)

@[simp] theorem scalarTreePayoffJet_first_leaf_odd (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (marks : Multiset X) (h : marks.card % 2 ≠ 0) :
    (scalarTreePayoffJet β hβ μ a (.leaf marks)).first = fun x => parisiHessian β μ (a,x) := by
  funext x
  apply ((scalarTreePayoffJet β hβ μ a (.leaf marks)).hasFirst x).unique
  rw [show scalarTreeValue β μ a (.leaf marks) = scalarMagnetization β μ a by
    funext y; simp only [scalarTreeValue,h,ite_false]]
  exact (magnetizationPayoffJet β μ a).hasFirst x

@[simp] theorem scalarTreePayoffJet_first_fork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a q : ClockLevel) (haq : a ≤ q) (cs : CompactForest X) :
    (scalarTreePayoffJet β hβ μ a (.fork q cs)).first =
      payoffDerivative β μ (scalarForestPayoffJet β hβ μ q cs) a q := by
  rw [scalarTreePayoffJet]
  change transitionFieldDerivative β μ a (max a q) (scalarForestPayoffJet β hβ μ (max a q) cs).first = _
  rw [max_eq_right haq]

@[simp] theorem scalarForestPayoffJet_first_nil (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) : (scalarForestPayoffJet (X := X) β hβ μ a .nil).first = fun _ => 0 := rfl

@[simp] theorem scalarForestPayoffJet_first_cons (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (T : CompactTree X) (cs : CompactForest X) (x : ℝ) :
    (scalarForestPayoffJet β hβ μ a (.cons T cs)).first x =
      (scalarTreePayoffJet β hβ μ a T).first x*scalarForestValue β μ a cs x+
        scalarTreeValue β μ a T x*(scalarForestPayoffJet β hβ μ a cs).first x := rfl

theorem scalarForestValue_borel (β : ℝ) (μ : Paper.ParisiMeasure) (c : ClockLevel) :
    ForestTestMeasurable (X := X) (fun y : ℝ => fun cs => scalarForestValue β μ c cs y) := by
  intro S
  let _ : BorelSpace (forestClocks S) := forestClockBorel S
  let _ : SecondCountableTopology (forestClocks S) := forestClockSecondCountable S
  have hC : Continuous (fun p : ℝ×forestClocks S => ((μ,c,p.1),p.2) : _ → ScalarTreeParameters×forestClocks S) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  exact ((continuous_scalarForestValue_of_shape β S).comp hC).measurable

theorem scalarForestChoice_transition (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (a c : ClockLevel) (hac : a ≤ c) (cs : CompactForest X) (z : X) (x : ℝ) :
    CompactTree.chooseChildren (nativeScalarWeights μ s) z c cs (fun ds =>
      compactTransition β μ a c (scalarForestValue β μ c ds) x) =
    compactTransition β μ a c (fun y =>
      CompactTree.chooseChildren (nativeScalarWeights μ s) z c cs (fun ds => scalarForestValue β μ c ds y)) x := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let Y (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a c hac (x,W)
  have hY : Measurable Y :=
    (measurable_parisiPhysicalRestartEndpoint β hβ μ a c hac).comp (measurable_const.prodMk measurable_id)
  let F (W : C(Paper.Overlap,ℝ)) (ds : CompactForest X) := scalarForestValue β μ c ds (Y W)
  have hF : ForestTestMeasurable F := by
    intro S
    exact (scalarForestValue_borel (X:=X) β μ c S).comp ((hY.comp measurable_fst).prodMk measurable_snd)
  have hBound (W : C(Paper.Overlap,ℝ)) (ds : CompactForest X) : ‖F W ds‖ ≤ 1 :=
    (scalarForestValue_control β μ ds c).2 (Y W)
  simp only [compactTransition_of_le β μ hac,scalarTransitionExpectation]
  exact CompactForest.choose_integral canonicalWienerMeasure w (nativeScalarWeights_bounded μ s hs)
    zero_le_one (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) z c cs F hF hBound

end
end SKSharp.Scalar
