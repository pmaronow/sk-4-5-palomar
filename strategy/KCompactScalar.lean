module
public import HeatCompact
public import KConditionalCovariance
public import KStieltjesReduction

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup SKSharp.Heat
open MvPolynomial

namespace SKSharp.Scalar
noncomputable section

def scalarMagnetization (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel) (x : ℝ) : ℝ :=
  parisiGradient β μ (q,x)

def compactTransition (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ClockLevel)
    (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  scalarTransitionExpectation β μ a (max a b) (le_max_left _ _) F x

theorem compactTransition_of_le (β : ℝ) (μ : Paper.ParisiMeasure) {a b : ClockLevel}
    (hab : a ≤ b) (F : ℝ → ℝ) (x : ℝ) :
    compactTransition β μ a b F x = scalarTransitionExpectation β μ a b hab F x := by
  unfold compactTransition
  congr 1
  exact max_eq_right hab

theorem continuous_compactTransition_family {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (β : ℝ) (μ : Z → Paper.ParisiMeasure) (hμ : Continuous μ)
    (a b : Z → ClockLevel) (ha : Continuous a) (hb : Continuous b)
    (x : Z → ℝ) (hx : Continuous x) (F : Z → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) {B : ℝ} (hbF : ∀ z y, ‖F z y‖ ≤ B) :
    Continuous (fun z => compactTransition β (μ z) (a z) (b z) (F z) (x z)) := by
  let Y (z : Z) (W : C(Paper.Overlap,ℝ)) :=
    scalarFutureEndpointExtended β (μ z) (a z) (max (a z) (b z)) (x z) W
  have hY' : Continuous (fun p : Z×C(Paper.Overlap,ℝ) => Y p.1 p.2) := by
    have h : Continuous (fun p : Z×C(Paper.Overlap,ℝ) =>
      ((μ p.1,a p.1,max (a p.1) (b p.1),x p.1),p.2) : _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) :=
      ((hμ.comp continuous_fst).prodMk ((ha.comp continuous_fst).prodMk
        ((((ha.max hb).comp continuous_fst)).prodMk (hx.comp continuous_fst)))).prodMk continuous_snd
    convert! (continuous_scalarFutureEndpointExtended β).comp h using 1
  have hG : Continuous (fun p : Z×C(Paper.Overlap,ℝ) => F p.1 (Y p.1 p.2)) :=
    hF.comp (continuous_fst.prodMk hY')
  have h := continuous_of_dominated (μ := canonicalWienerMeasure) (bound := fun _ => B)
    (fun z => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun W => hbF z (Y z W)) (integrable_const B)
    (Eventually.of_forall fun W => hG.comp (continuous_id.prodMk continuous_const))
  convert! h using 1
  ext z
  unfold compactTransition scalarTransitionExpectation
  apply integral_congr_ae
  apply Eventually.of_forall
  intro W
  simp only [Function.comp_apply,id_eq,Y]
  rw [scalarFutureEndpointExtended_eq β (μ z) (a z) (max (a z) (b z)) (le_max_left _ _)]

mutual

  def scalarTreeValue {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel) :
      CompactTree X → ℝ → ℝ
    | .leaf marks, x => if marks.card % 2 = 0 then 1 else scalarMagnetization β μ a x
    | .fork q cs, x => compactTransition β μ a q
      (scalarForestValue β μ (max a q) cs) x

  def scalarForestValue {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel) :
      CompactForest X → ℝ → ℝ
    | .nil, _ => 1
    | .cons t cs, x => scalarTreeValue β μ a t x * scalarForestValue β μ a cs x
end

def scalarRootValue {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (T : CompactTree X) : ℝ :=
  scalarTreeValue β μ 0 T 0

def scalarPairTree {X : Type} (c d : X) (q : ClockLevel) : CompactTree X :=
  .fork q (.cons (.twig c) (.cons (.twig d) .nil))

@[simp] theorem scalarTreeValue_twig {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (c : X) (x : ℝ) :
    scalarTreeValue β μ a (.twig c) x = scalarMagnetization β μ a x := by
  simp [CompactTree.twig,scalarTreeValue]

@[simp] theorem scalarTreeValue_twoMarks {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (c d : X) (x : ℝ) :
    scalarTreeValue β μ a (.leaf (c ::ₘ d ::ₘ 0)) x = 1 := by
  simp [scalarTreeValue]

theorem conditionalMoment_gradientSquare (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : ClockLevel) (hab : a ≤ b) (x : ℝ) :
    conditionalMoment β μ gradientSquare a b x =
      compactTransition β μ a b (fun y => scalarMagnetization β μ b y ^ 2) x := by
  rw [compactTransition_of_le β μ hab,conditionalMoment_eq_transition β μ gradientSquare a b hab]
  congr 1
  ext y
  simp [gradientSquare,polynomialJetField,scalarMagnetization,parisiSpatialJet_one]

theorem scalarTreeValue_pair {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : ClockLevel) (hab : a ≤ b) (u v : X) (x : ℝ) :
    scalarTreeValue β μ a (scalarPairTree u v b) x = conditionalMoment β μ gradientSquare a b x := by
  rw [conditionalMoment_gradientSquare β μ a b hab,scalarPairTree,scalarTreeValue]
  simp only [max_eq_right hab,scalarForestValue,scalarTreeValue_twig,mul_one,sq]
end
end SKSharp.Scalar
