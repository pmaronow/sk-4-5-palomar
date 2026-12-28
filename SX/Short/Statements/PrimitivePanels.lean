module
public import SX.Short.Statements.PrimitiveExpansion
public import HeatShiftMaskedCharge

@[expose] public section
open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Primitive
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity Scalar

variable {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o)

def TwoSquares (o : Order r) : Prop :=
  ∀ U : Tree o, U.orderedForks → U.labels = (active (O := JointName o.h) (marksA o)).val →
    ∀ G, bounded o G →
      |truncatedProductMoment r.D r.ht.1 o.b G (marksA o) U| ≤
        amount o * ∑ i ∈ marksA o, productReplicaPower r.D 2 U i

abbrev sizeBound : ℝ := 1+((T.tree.size+2*T.L.length : ℕ):ℝ)
abbrev multBound := (1+sizeBound T*2)^T.L.length
abbrev shiftBound :=
  cumulantBound (marksA o)*(T.L.length*sizeBound T*multBound T) +
    multBound T*cumulantMoveCap (marksA o).card*
      scalarMovingSlopeCap (Real.sqrt r.Q.scalarRate) R.tree.size R.tree.size

def Scale (k : ℕ) : Prop :=
  multBound T*cumulantBound (marksA o) ≤ price o k ∧ shiftBound T R ≤ price o k

abbrev weight (o : Order r) (R : RouteOn o) (σ : Times) :=
  R.multiplier r.w σ * scalarFactor r.Q r.D.profile.val (feature o) (marksA o)
    (R.tree.retimeClocks σ)

abbrev rise (z : Z) :=
  (cdf r.D (d.t z)-cdf r.D (d.x z).2) +
    ((varianceMap r.D (d.t z):ℝ)-varianceMap r.D (d.x z).2)

def Coefficient (k : ℕ) : Prop :=
  ∀ᵐ z ∂d.χ, ∀ σ,
    let u := T.atTime (d.x z) σ
    let v := T.atTime (d.other z) σ
    StrictAt 0 (R.tree.retimeClocks u) → StrictAt 0 (R.tree.retimeClocks v) →
    |weight o R v - weight o R u| ≤ price o k * rise d z

def PanelValue (k : ℕ) : Prop :=
  ∀ x, strict o x → ∀ G, bounded o G → ∀ σ,
    |T.read R x G σ| ≤ price o k * amount o * total o R σ

def Far (k : ℕ) : Prop :=
  ∀ᵐ z ∂d.χ, ∀ σ, ¬shiftNear R.freeSlots σ (d.lo z) (d.hi z) →
    |T.moved d R z σ| ≤ price o k *
      (rise d z * amount o * total o R σ + |T.physical d R (z,σ)|)

def Occupation : Prop :=
  Integrable (rise d) d.χ ∧ (∫ z, rise d z ∂d.χ) ≤ 2*d.e

def PanelVariation (k : ℕ) : Prop :=
  ∀ σ, Integrable (fun z => T.moved d R z σ) d.χ ∧
    listAbs d.χ (fun z => T.moved d R z σ) ≤ 82*price o k*amount o*d.e*total o R σ

abbrev routeCost (z : Z) := T.integral R (d.other z) (d.G z) - T.integral R (d.x z) (d.G z)

def SlotPrice : Prop :=
  integrateSlots (freeMeasure r.D) (total o R) R.freeSlots id ≤ 4*r.V

def RouteValue (k : ℕ) : Prop :=
  ∀ x, strict o x → ∀ G, bounded o G →
    |T.integral R x G| ≤ 512*price o k * amount o * r.V

def RouteVariation (k : ℕ) : Prop :=
  Integrable (routeCost T d R) d.χ ∧ listAbs d.χ (routeCost T d R) ≤
    512*price o k * amount o * d.e * r.V

def StrictPrice (o : Order r) (k : ℕ) : Prop :=
  (∀ x, strict o x → ∀ G, bounded o G → |value o x G| ≤ price o k*amount o*r.V) ∧
    ∀ {Z : Type} [MeasurableSpace Z] (d : Family o Z), d.Strict → d.Paid k

def TwoSquaresStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} (o : Order r), TwoSquares o

def ScaleStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∃ k : ℕ, ∀ {r : Row β} {o : Order r} (T : Template o),
    ∀ R ∈ T.activeRoutes, Scale T R k

def CoefficientStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o), Framework T d R →
    ∀ k, Scale T R k → Coefficient T d R k

def PanelValueStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), ∀ R ∈ T.activeRoutes,
    TwoSquares o → ∀ k, Scale T R k → PanelValue T R k

def FarStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o), Framework T d R →
    TwoSquares o → ∀ k, Scale T R k → Coefficient T d R k → Far T d R k

def OccupationStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (d : Family o Z), Occupation d

def PanelVariationStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o), Framework T d R →
    PanelRegular T R → Occupation d → (∀ σ, FixedTree T d R σ) →
    ∀ k, PanelValue T R k → Far T d R k → PanelVariation T d R k

def SlotPriceStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), ∀ R ∈ T.activeRoutes, SlotPrice R

def RouteValueStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), ∀ R ∈ T.activeRoutes,
    PanelRegular T R → SlotPrice R → ∀ k, PanelValue T R k → RouteValue T R k

def RouteVariationStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o), Framework T d R →
    PanelRegular T R → SlotPrice R → ∀ k, PanelVariation T d R k → RouteVariation T d R k

def CountStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ k, ∃ j, ∀ {r : Row β} {o : Order r} (T : Template o),
    512*|coeff o| *(T.activeRoutes.length:ℝ)*price o k ≤ price o j

def SumStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), Expanded T →
    ∀ k j, 512*|coeff o| *(T.activeRoutes.length:ℝ)*price o k ≤ price o j →
    (∀ R ∈ T.activeRoutes, RouteValue T R k) →
    (∀ {Z : Type} [MeasurableSpace Z] (d : Family o Z), d.Strict →
      ∀ R ∈ T.activeRoutes, RouteVariation T d R k) → StrictPrice o j

def StrictPriceStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∃ k, ∀ {r : Row β} (o : Order r), StrictPrice o k

end
end SKSharp.Primitive
