module
public import SX.Lower.Statements.Inputs
public import SitesListCombined
public import LowerTranslatedBudget

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.MarkedNames LowerFork

variable {P : Parameters}

def growthOrder (s : History.Word) := 2 * (depth s + 1)

def growthMoment (g : ℕ) (s : History.Word) : ℝ :=
  let a := 2 * growthOrder s
  ((2:ℝ)^g * (a:ℝ)^7)^a

def growthSize (s : History.Word) := 3*s.length + 3

namespace Sample
variable (X : Sample P)

def growthTree (s : History.Word) (e : Bool) (x : ℝ) := jointTree (X.times s e x)

def cutLevel (s : History.Word) (e : Bool) : Option (Fin s.length) → ℝ → Level
  | none => X.mark s e
  | some i => fun x => X.past s x i

def growthEighth (g : ℕ) (s : History.Word) : ℝ :=
  ((2:ℝ)^g * 8^7 * (X.r * Sides.price (depth s) 16))^8

def GrowthFrames (g : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e : Bool,
    PairFrame X.D X.χ (X.growthTree s e) (fun i => (i,false)) (fun i => (i,true))
      (X.cutLevel s e) (growthSize s) (X.growthEighth g s) ∧
    ∀ x ∈ X.region, ∀ i : Fin s.length, ∀ a : ℕ, 2 ≤ a →
      jointExpect X.D X.ht.1 (X.growthTree s e x) (fun z => |X.charge s i x z|^a) ≤
        ((2:ℝ)^g * (a:ℝ)^7)^a

def growthFactor (N : ℕ) (s : History.Word) (i : Fin s.length) (x : ℝ)
    (z : JointName s.length → Configuration N) :=
  (overlap N (z (some i,false)) (z (some i,true)) -
    expectedSelfOverlap X.D (X.past s x i)) / X.widths s i

def GrowthPolynomial (C : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ x ∈ X.region,
    X.atSize X.D.N s x = X.test s x ∧
    ∃ c : Fin (s.length+1) → ℝ, (∑ a, |c a|) ≤ Sides.price (depth s) C ∧
      ∀ N z, X.atSize N s x z = ∑ a, c a * ∏ i : Fin s.length,
        if a.val ≤ i.val then X.growthFactor N s i x z else 1

def growthSite (s : History.Word) (e : Bool) (x : ℝ) :=
  siteError X.Q X.D.profile.val (X.atSize (X.n - 1) s x)
    (X.atSize (X.n - 1 + 1) s x) (X.growthTree s e x)

def growthSingle (s : History.Word) (e : Bool) (i : ℕ) (x : ℝ) :=
  singlePrice X.D X.Q (X.atSize (X.n - 1) s x) (X.growthTree s e x) i 4

def GrowthSiteBound (C : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e, ∀ᵐ x ∂X.χ,
    X.growthSite s e x ≤ Sides.price (depth s) C * X.r^4

structure GrowthBudget (g A : ℕ) (s : History.Word)
    (B : Fin s.length → Path.Budget) : Prop where
  valid : ∀ i, (B i).Valid X.D X.χ (fun x => X.past s x i)
  width : ∀ i, (B i).w = X.widths s i
  positive : ∀ i, 0 < (B i).w
  lower : ∀ i, X.r ≤ (B i).w
  order : ∀ i, (B i).j + 1 = growthOrder s
  primary : ∀ i, Moving.primary (B i) (BudgetScale.threshold X.n) ≤ Sides.price (depth s) A
  secondary : ∀ i, Moving.secondary (B i) (BudgetScale.threshold X.n) ≤ X.r^4
  high : ∀ i, ∀ᵐ x ∂X.χ,
    Path.replicaMoment X.D (X.past s x i) (B i).w (2*((B i).j+1)) ≤ growthMoment g s
  eligible : ∀ e i l, ∀ᵐ x ∂X.χ,
    Moving.eligible (B i) (X.past s x i) 0 (X.cutLevel s e l x)

structure GrowthBudgets (g A : ℕ) : Prop where
  small : 2 * X.r^4 ≤ 1
  fourth : (∫ q, Heat.Spine.fourthReplica X.D q ∂freeMeasure X.D) ≤ (2:ℝ)^A * X.r^3
  choose : ∀ s : History.Word, s.length ≤ X.d → ∃ B, X.GrowthBudget g A s B

def GrowthDomination (g A p : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ B, X.GrowthBudget g A s B →
    ∀ᵐ x ∂X.χ, ∀ z, |X.atSize (X.n - 1) s x z| ≤ Sides.price (depth s) p *
      (1 + ∑ i, Heat.Spine.localOldRestPower X.Q (X.past s x i)
        (B i).w ((B i).j+1) (some i,false) (some i,true) z)

def GrowthBills (g A C : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d →
    Heat.Spine.unweightedPaid X.D (X.growthEighth g s) ≤ Sides.price (depth s) C * X.r^3 ∧
    ∀ B, X.GrowthBudget g A s B → ∀ i,
      frameBill X.D (B i) (BudgetScale.threshold X.n) (growthMoment g s)
        (X.growthEighth g s) (X.χ.real univ) ≤ Sides.price (depth s) C * X.r^3

def GrowthFrameCosts (g A p C : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ B, X.GrowthBudget g A s B →
    let l := growthSize s
    let n := Fintype.card (Option (Fin s.length))
    let k := Fintype.card (Fin s.length)
    ∃ W : ℝ, (∀ i, frameFactor l * ((n:ℝ) * frameBill X.D (B i)
        (BudgetScale.threshold X.n) (growthMoment g s) (X.growthEighth g s)
        (X.χ.real univ)) ≤ W) ∧
      oldTestCharge X.D l n k (Sides.price (depth s) p) (X.growthEighth g s)
        (X.χ.real univ) W ≤ Sides.price (depth s) C * X.r^3

def GrowthSingles (C : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e i,
    Moving.Majorant X.χ (X.growthSingle s e i) (Sides.price (depth s) C * X.r^3)

def GrowthReadout (C : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e,
    Integrable (X.rest s e) X.χ ∧
    ∀ᵐ x ∂X.χ, |X.rest s e x| ≤ Sides.price (depth s) C *
      ((∑ i ∈ Finset.range 4, X.growthSingle s e i x) + X.growthSite s e x)

def interiorSlope (s : History.Word) (e : Bool) (x : ℝ) :=
  jointSecond X.D X.ht.1 X.Q (X.test (e::s) x) (none,false) (none,true)
    (jointPast (X.past (e::s) x)) 0 1

def GrowthContinuation (h : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e, ∀ x ∈ X.region,
    ∀ v ∈ Ioc (X.mark s e x) (X.mark (e::s) false x),
      let T := jointTree (X.past (e::s) x, v)
      T.orderedForks ∧ T.labels = (emptyNames (JointName (e::s).length)).val ∧
      jointExpect X.D X.ht.1 T (fun w => |X.test (e::s) x w|) ≤ Sides.price s.length h

def GrowthInterior (C : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e, ∀ x ∈ X.region,
    ∀ v ∈ Ioc (X.mark s e x) (X.mark (e::s) false x),
      |X.interiorSlope s e x v| ≤ Sides.price s.length C

def GrowthLimits : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e,
    ContinuousOn (X.slope s e) X.region ∧
    ∀ x ∈ X.region, X.mark s e x < X.mark (e::s) false x ∧
      Tendsto (X.interiorSlope s e x) (𝓝[>] (X.mark s e x)) (𝓝 (X.slope s e x))

end Sample

def GrowthFramesStatement : Prop :=
  PhysicalNormalizationStatement → StrictExpansionStatement →
    ∀ (P : Parameters) (g : ℕ) (X : Sample P), X.Geo g → X.Charts → X.GrowthFrames g

def GrowthPolynomialStatement : Prop :=
  ∀ g : ℕ, ∃ p : ℕ, ∀ (P : Parameters) (X : Sample P),
    X.Charts → X.GrowthFrames g → X.GrowthPolynomial p

def GrowthSiteStatement : Prop :=
  JointProductStatement → ∀ (P : Parameters) (g p : ℕ), ∃ C : ℕ, ∀ X : Sample P,
    X.Geo g → X.Charts → X.GrowthFrames g → X.GrowthPolynomial p →
    2 * X.r^4 ≤ 1 → X.GrowthSiteBound C

def GrowthBudgetsStatement : Prop :=
  ∀ (P : Parameters) (g : ℕ), ∃ A : ℕ, Along P fun X =>
    X.Geo g → X.Charts → X.GrowthBudgets g A

def GrowthDominationStatement : Prop :=
  PhysicalNormalizationStatement → ∀ (P : Parameters) (g A p : ℕ) (X : Sample P),
    X.Charts → X.GrowthPolynomial p → X.GrowthDomination g A p

def GrowthBillsStatement : Prop :=
  ∀ (P : Parameters) (g A : ℕ), ∃ C : ℕ, ∀ X : Sample P,
    X.Geo g → X.GrowthBudgets g A → X.GrowthBills g A C

def GrowthFrameCostsStatement : Prop :=
  ∀ g A p b : ℕ, ∃ C : ℕ, ∀ (P : Parameters) (X : Sample P),
    X.Geo g → X.GrowthBills g A b → X.GrowthFrameCosts g A p C

def GrowthSinglesStatement : Prop :=
  PhysicalNormalizationStatement → ∀ (P : Parameters) (g A p C : ℕ) (X : Sample P),
    X.Geo g → X.GrowthFrames g → X.GrowthBudgets g A → X.GrowthDomination g A p →
    X.GrowthFrameCosts g A p C → X.GrowthSingles C

def GrowthReadoutStatement : Prop :=
  PhysicalNormalizationStatement → StrictExpansionStatement → OrderedTraceStatement →
    JointGrowthStatement → ∀ P : Parameters, ∃ C : ℕ, ∀ (g : ℕ) (X : Sample P),
      X.Geo g → X.Charts → X.GrowthReadout C

def GrowthContinuationStatement : Prop :=
  StrictExpansionStatement → SpineReadoutStatement →
    ∀ (P : Parameters) (g h : ℕ) (X : Sample P),
      X.Geo g → X.Charts → X.Moments h → X.GrowthContinuation h

def GrowthInteriorStatement : Prop :=
  PhysicalNormalizationStatement → ∀ (P : Parameters) (h : ℕ), ∃ C : ℕ,
    ∀ X : Sample P, X.GrowthContinuation h → X.GrowthInterior C

def GrowthLimitsStatement : Prop :=
  SplitIntegralStatement → WeakSplitIntegralStatement →
    ∀ (P : Parameters) (X : Sample P), X.Charts → X.GrowthLimits

end
end SKSharp.Low
