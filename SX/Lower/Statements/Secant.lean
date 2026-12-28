module
public import SX.Lower.Statements.Inputs
public import KKernelRowJump
public import KWindowFlow
public import KWindowKernelArea
public import KSpineChoiceFrames
public import LowerReplicaMoments

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.MarkedNames LowerFork Scalar

def SecantHessian (β H : ℝ) : Prop :=
  0 ≤ H ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
    ∀ a b z : Level, a ≤ b → b ≤ z →
      |kernelHessianResponse (Real.sqrt d) μ b z - kernelHessianResponse (Real.sqrt d) μ a z|
        ≤ H * ((b:ℝ)-a)

def SecantSmooth (β C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
    ∀ a b z : Level, a ≤ b →
      |movingKernelRemainder (Real.sqrt d) μ a b z| ≤ C * ((b:ℝ)-a)

def SecantHessianStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ H, SecantHessian β H

def SecantTrianglesStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ H, SecantHessian β H → ∃ C, SecantSmooth β C

def SecantWindowStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C, SecantSmooth β C

structure SecantAdd {I : Type} (S T : Spine I) (i : I) : Prop where
  support : S.OutsideSupport i 0 (.leaf 0) T
  size : T.size ≤ S.size+2
  erase : ∀ keep : I → Prop, ¬ keep i →
    (T.plug (.leaf 0)).trimKeep keep = (S.plug (.leaf 0)).trimKeep keep

def SecantCap {I : Type} (S : Spine I) (f : Level → ℝ) (M : ℝ) : Prop :=
  ∀ z ∈ (S.plug (.leaf 0)).forkNodes, f z ≤ M

def SecantChoiceStatement : Prop :=
  ∀ (I : Type) (w : CompactWeights) [IsFiniteMeasure w.free],
    w.Bounded 1 1 → Measurable w.left → Measurable w.right →
    ∀ (S : Spine I) (i : I), Placement.StrictAt 0 (S.plug (.leaf 0)) →
    ∀ (f : Level → ℝ) (M U V : ℝ), Integrable f w.free → (∀ z, 0 ≤ f z) →
    0 ≤ M → 0 ≤ U → 0 ≤ V → SecantCap S f M →
    ∀ F : Spine I → ℝ, SpineTestMeasurable (fun _ : Unit => F) →
    (∃ K : ℝ, ∀ T : Spine I, T.size ≤ S.size+2 → |F T| ≤ K) →
    (∀ T, SecantAdd S T i → ∀ R : ℝ, M ≤ R → SecantCap T f R → |F T| ≤ U*R+V) →
    |S.outside w i 0 F| ≤ 4*((S.size:ℝ)+2)^2 * (U*(M+(∫ z, f z ∂w.free))+V)

def SecantPlacements {O : Type} (S T : Spine (Name O)) : Option Bool → Prop
  | none => ∃ P, SecantAdd S P (mark 0 false) ∧ SecantAdd P T (mark 0 true)
  | some e => SecantAdd S T (mark 0 (!e))

namespace Sample

variable {P : Parameters} (X : Sample P)

def secSpine (s : History.Word) (x : ℝ) :=
  Placement.comb (jointPast (fun i => varianceMap X.D (X.past (row s) x i)))

def secCut (s : History.Word) (x : ℝ) := (X.secSpine s x).cut 0
def secPos (s : History.Word) (x : ℝ) (e : Bool) := varianceMap X.D (X.mark (row s) e x)
def secOpen (s : History.Word) (x : ℝ) :=
  Ioo (X.secCut s x : ℝ) (X.secPos s x true : ℝ)
def secLaw := parisiFreeMeasure (imageProfile X.D) X.D.s
def secSigma (z : Level) := Real.sqrt (replicaVariance X.D ((trialClockEquiv X.D X.hc).symm z))

def secPair (s : History.Word) (x : ℝ) :=
  descendantPairWeight X.D X.hc X.ht.1 (X.test (row s) x) 0 (X.secSpine s x)

def secOff (s : History.Word) (x y : ℝ) :=
  jointOff X.D X.ht.1 X.Q (X.test (row s) x) (none,false) (none,true)
    (jointPast (X.past (row s) x)) 0 ((trialClockEquiv X.D X.hc).symm (kernelLevel y))

def secU (s : History.Word) (x y : ℝ) :=
  jointSecond X.D X.ht.1 X.Q (X.test (row s) x) (none,false) (none,true)
    (jointPast (X.past (row s) x)) 0 1 ((trialClockEquiv X.D X.hc).symm (kernelLevel y))

def secInside (s : History.Word) (x y : ℝ) :=
  let θ := siteScalarBeta X.D
  let μ := imageProfile X.D
  let t := X.secCut s x
  let F := X.secPair s x
  (-(blend X.D)) * movingKernelRowSlope θ μ t X.secLaw F y -
    incidentVariance X.D / 2 * commonTwigCorrectionSlope θ μ t X.secLaw F y

def secOutside (s : History.Word) (x y : ℝ) :=
  incidentVariance X.D / 2 * scalarOffExteriorSlope X.D X.hc X.ht.1
    (X.test (row s) x) (none,false) (none,true) 0 (imageProfile X.D) (X.secSpine s x) y

def secError (s : History.Word) :=
  History.moving X.D X.r X.Z s.length s (X.slot (row s) 1)

def secOmega (x : ℝ) := |scalarSlope X.D (clock X.D X.D.profile x)|

structure SecantData (s : History.Word) (x : ℝ) (C : ℕ) : Prop where
  strict : Placement.StrictAt 0 ((X.secSpine s x).plug (.leaf 0))
  size : (X.secSpine s x).size = 3*(s.length+1)
  bottom : X.secCut s x < X.secPos s x false
  order : X.secPos s x false < X.secPos s x true
  top : X.secPos s x true < 1
  span : (X.secPos s x true:ℝ) - X.secCut s x ≤ Sides.price s.length C * X.r
  old : SecantCap (X.secSpine s x) X.secSigma (Sides.price s.length C * X.r)
  localPair : ∀ z ∈ Icc (X.secCut s x) (X.secPos s x true),
    X.secSigma z ≤ Sides.price s.length C * X.r
  fresh : Bill X.secLaw X.secSigma (Sides.price s.length C * X.r)
  strip : X.secLaw.real (Ioo (X.secCut s x) (X.secPos s x true)) ≤ Sides.price s.length C * X.r

structure SecantCharges (s : History.Word) (x : ℝ) (B : ℕ) : Prop where
  current : ∀ e, |X.obs (row s) e x - expectedSelfOverlap X.D (X.mark (row s) e x) *
      X.Y (row s) e x| ≤ Sides.price s.length B * X.secSigma (X.secPos s x e)
  later : ∀ z > X.secCut s x, |X.secPair s x z| ≤ Sides.price s.length B * X.secSigma z
  earlier : ∀ e T, SecantPlacements (X.secSpine s x) T e → ∀ R : ℝ, 0 ≤ R →
    SecantCap T X.secSigma R →
    |exteriorPhysicalWeight X.D X.hc X.ht.1 (X.test (row s) x) 0 e T| ≤
      Sides.price s.length B * R

structure SecantTrace (s : History.Word) : Prop where
  measurable : AEStronglyMeasurable (X.secError s) X.χ
  limit : ∀ x ∈ X.region, Tendsto (X.secU s x) (𝓝[>] (X.secCut s x : ℝ)) (𝓝 (X.Z s x))
  deriv : ∀ x ∈ X.region, ∀ y ∈ X.secOpen s x,
    HasDerivAt (X.secOff s x) (X.secU s x y) y
  integral : ∀ x ∈ X.region,
    let a := (X.secPos s x false : ℝ)
    let b := (X.secPos s x true : ℝ)
    IntervalIntegrable (fun y => X.secU s x y - X.Z s x) volume a b ∧
      (∫ y in a..b, X.secU s x y - X.Z s x) = X.secError s x

def SecantChange (s : History.Word) (x : ℝ) (f : ℝ → ℝ) (C : ℕ) : Prop :=
  ∀ y ∈ X.secOpen s x, |f y - f (X.secCut s x)| ≤ Sides.price s.length C * X.r^2

end Sample

def SecantCellsStatement : Prop :=
  ∀ (P : Parameters) (G : ℕ) (X : Sample P), X.Geo G →
    (∀ (f : ℝ → ℝ) (K : ℝ), Bill X.χ f K ↔ History.Paid X.t X.L X.S f K) ∧
    Integrable X.secOmega X.χ ∧ (∫ x, X.secOmega x ∂X.χ) = X.W

def SecantGeometryStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (G : ℕ), ∃ C : ℕ,
    ∀ X : Sample P, X.Geo G → X.Charts →
    ∀ s : History.Word, s.length < X.d → ∀ x ∈ X.region, X.SecantData s x C

def SecantChargesStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (G B : ℕ) (X : Sample P),
    X.Geo G → X.Charts → X.Moments B →
    ∀ s : History.Word, s.length < X.d → ∀ x ∈ X.region, X.SecantCharges s x B

def SecantTraceStatement : Prop :=
  NormalizeStatement → MoveStatement → ∀ (P : Parameters) (G : ℕ) (X : Sample P),
    X.Geo G → X.Charts → ∀ s : History.Word, s.length < X.d → X.SecantTrace s

def SecantDerivativeStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (G : ℕ) (X : Sample P),
    X.Geo G → X.Charts → ∀ s : History.Word, s.length < X.d →
    ∀ x ∈ X.region, ∀ y ∈ X.secOpen s x,
    HasDerivAt (X.secOff s x) (X.secInside s x y + X.secOutside s x y) y

def SecantInsideStatement : Prop :=
  ∀ (P : Parameters) (H : ℝ), SecantSmooth P.β H →
    ∀ D B : ℕ, ∃ C : ℕ, ∀ (X : Sample P) (s : History.Word) (x : ℝ),
    X.SecantData s x D → X.SecantCharges s x B →
    X.SecantChange s x (X.secInside s x) C

def SecantOutsideStatement : Prop :=
  SecantChoiceStatement → ∀ (P : Parameters) (D B : ℕ), ∃ C : ℕ,
    ∀ (X : Sample P) (s : History.Word) (x : ℝ),
    X.SecantData s x D → X.SecantCharges s x B →
    X.SecantChange s x (X.secOutside s x) C

def SecantGapStatement : Prop :=
  NormalizeStatement → ExpandStatement → ∀ (P : Parameters) (G : ℕ), ∃ C : ℕ,
    ∀ X : Sample P, X.Geo G → X.Charts →
    ∀ s : History.Word, s.length < X.d → ∀ e,
      AEStronglyMeasurable (X.left (row s) e) X.χ ∧
      ∀ x ∈ X.region, |oneSpinGap X.D (X.mark (row s) e x)| ≤
        Sides.price s.length C * (X.r^2 + X.secOmega x)

end
end SKSharp.Low
