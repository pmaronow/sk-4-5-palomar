module
public import SX.Short.Statements.TwigCore

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical InnerProductSpace

namespace SKSharp.Twig
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

variable {f : Fixed} (b : Band f)

def full (e : Arm 1) (z : PairZ) (U : Tree 1) : ℝ :=
  let w := CompactWeights.ofFree b.D.s (freeMeasure b.D)
  let a : JointName 1 := (none,false)
  let c : JointName 1 := (none,true)
  (CompactTree.twig (.inl a)).choose w e.left z.1 fun L =>
    (CompactTree.twig (.inl c)).choose w e.right z.1 fun R =>
      b.site.m b.D.profile.val (pair a c) true {e.i,e.j}
        (shortTwigTree (fun _ => z.2) e.slot e.side U z.1 L R)

abbrev allCoeff (e : Arm 1) (z : PairZ) (U : Tree 1) :=
  coeff b e (fun _ => z.2) z.1 U

def Full : Prop :=
  ∀ (e : Arm 1) (z : PairZ), z.2 < z.1 →
    |exterior b.D z.2 e (full b e z)| ≤ 4*cdf b.D z.2

def FullStatement : Prop := ShortTwigScalarStatement → ∀ (f : Fixed) (b : Band f), Full b

def Signed (C : ℝ) : Prop :=
  ∀ π, Ord b π → ∀ e : Arm 1, ∀ᵐ z ∂selected b π,
    |exterior b.D z.2 e (allCoeff b e z)| ≤ C*b.v

def DisconnectedStatement : Prop :=
  ∀ f, ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Band f, Full b → Signed b C

abbrev shiftedCut (z : PairZ) := level ((z.2:ℝ)+b.u)
abbrev frozen (z : PairZ) :=
  frozenExteriorPayoff b.D z.2 z.1 (shiftedCut b z) (clippedExteriorWeight b.D b.H z.2)
abbrev observed (e : Arm 1) (z : PairZ) (U : Tree 1) :=
  sameChildPhysical b.D z.2 z.1 (shiftedCut b z) e.old e.x e.y
    (clippedExteriorWeight b.D b.H z.2) U

def ClipIdentity : Prop :=
  ∀ (e : Arm 1) (z : PairZ), z.2 < z.1 →
    ordE b e z = exterior b.D z.2 e (fun U => allCoeff b e z U * observed b e z U)

def ClipIdentityStatement : Prop :=
  ∀ (f : Fixed) (b : Band f), Stencils b → Increment b → ClipIdentity b

def Replacement (C : ℝ) : Prop :=
  ∀ π, Ord b π → ∀ e : Arm 1, ∀ᵐ z ∂selected b π,
    |frozen b z| ≤ 2*b.H*b.T z.2 ∧
    |ordE b e z - frozen b z * exterior b.D z.2 e (allCoeff b e z)| ≤
      C*b.H*((b.u+b.Δ)*b.T z.2 + Real.sqrt b.R*Real.sqrt (b.T z.2))

def ReplacementStatement : Prop :=
  ∀ f, ∃ C : ℝ, 1 ≤ C ∧ Often f (fun b => ClipIdentity b → Replacement b C)

def OrdRaw : Prop :=
  ∀ (e : Arm 1) (q : Level) (U : Tree 1), e.valid q U →
    |raw b e (fun _ => q) (clipG b q) q U| ≤ 2*b.H*replicaMoment b.D q 1 2

def OrdRawStatement : Prop :=
  ∀ (f : Fixed) (b : Band f), Stencils b → Pruned b → OrdRaw b

def OrdScalar (C : ℝ) : Prop :=
  ∀ π, Ord b π → ∀ e : Arm 1,
    Pay (selected b π) (ordL b e) (C*b.L^2*(b.r^4*b.A^(-(3/100:ℝ))))

def OrdScalarStatement : Prop :=
  ∀ f, ∀ (k : ℕ) (C : ℝ), 1 ≤ C → ∃ G : ℝ, 1 ≤ G ∧
    Often f (fun b => Borel b → SumControl b → Slope b k → OrdRaw b → Cube b C → OrdScalar b G)

def OrdPhysical (C : ℝ) : Prop :=
  ∀ π, Ord b π → ∀ e : Arm 1,
    Pay (selected b π) (ordE b e) (C*b.L^2*(b.H/b.M))

def OrdPhysicalStatement : Prop :=
  ∀ f, ∀ (C J G : ℝ), 1 ≤ C → 1 ≤ J → 1 ≤ G → ∃ K : ℝ, 1 ≤ K ∧
    Often f (fun b => Borel b → Signed b C → Replacement b J → Therm b G → OrdPhysical b K)

def OrdEnd (C : ℝ) : Prop :=
  ∀ π, Ord b π → ∀ e : Arm 1,
    Pay (selected b π) (ordA b e)
      (C*b.L^2*(b.r^4*b.A^(-(3/100:ℝ)) + b.H/b.M))

def OrdEndStatement : Prop :=
  ∀ f, ∃ C : ℝ, 1 ≤ C ∧ Often f (fun b => OrdEnd b C)

end
end SKSharp.Twig
