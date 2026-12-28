module
public import SX.Short.Statements.OrderedSlope
public import UQRepeatedComb
public import UQMixedComb
public import UQMixedFresh
public import UQPrescribedScalar
public import UQArmCommute

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

namespace ShortOrderedFour
variable (e : ShortOrderedFour)
abbrev a : JointName 1 := (none,false)
abbrev b : JointName 1 := (none,true)
abbrev X := Name (JointName 1)
abbrev Tree := CompactTree X
abbrev args := Bool × Bool × Bool × Bool
abbrev arm (l : args) : Twig.Arm 1 := ⟨0,e.i,e.j,e.neq,l.1,l.2.1,l.2.2.1,l.2.2.2⟩

def same (l : args) (V : Tree) :=
  let A := e.arm l
  ∃ U L R : Tree, U.labels = A.old ::ₘ A.x ::ₘ A.y ::ₘ 0 ∧
    L.labels = A.left ::ₘ Sum.inl a ::ₘ 0 ∧ R.labels = A.right ::ₘ Sum.inl b ::ₘ 0 ∧
    V = shortTwigTree (fun _ => e.c.q) 0 A.side U e.c.p L R

def special (R : ShortOrderedRoute) := ∃ l, e.same l R.tree
def ordinary (R : ShortOrderedRoute) :=
  R ∈ e.c.panels ∧ e.c.active R (Finset.range 2) ∧ ¬e.special R

structure Fork (R : ShortOrderedRoute) where
  m : ℕ
  S : Spine X
  T : Fin m → Tree
  frame : Frame R.tree e.c.p (jointTree (![e.c.q],e.c.p)) (.inl a) (.inl b) S T

namespace Fork
variable {e : ShortOrderedFour} {R : ShortOrderedRoute} (f : e.Fork R)
def single := ¬∃ r s, TwoUsed f.T markLeft markRight e.i e.j r s
def both := ∃ r s, BothInside f.T e.i e.j r s
def either := ∃ r s, r ≠ s ∧
  ((∃ x, OutsideOne f.S f.T e.i r x ∧ Inside f.T e.j s) ∨
   (∃ y, Inside f.T e.i r ∧ OutsideOne f.S f.T e.j s y))
def earlier (P : Level → Level → Prop) := ∃ r s, r ≠ s ∧
  ∃ x y, OutsideOne f.S f.T e.i r x ∧ OutsideOne f.S f.T e.j s y ∧
    P (exteriorDeparture 0 f.S x) (exteriorDeparture 0 f.S y)
def separate := f.earlier (· ≠ ·)
def shared := f.earlier (fun x y => x = y ∧ x ∈ R.freeSlots)
def old := f.earlier (fun x y => x = e.c.q ∧ y = e.c.q)
end Fork

def split : Prop := ∀ R, e.ordinary R → ∃ f : e.Fork R,
  f.single ∨ f.both ∨ f.either ∨ f.separate ∨ f.shared ∨ f.old

end ShortOrderedFour

namespace ShortOrderedData
open ShortOrderedFour
variable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
variable (e : ShortOrderedFour) (R : ShortOrderedRoute)

abbrev zero := shortOrderedDiff (d.R 3)
abbrev raw := d.change e.c R (Finset.range 2) Prod.fst
abbrev paid (k : ℕ) := (d.W k)^10 *
  (d.H*(d.J k^2 + d.P k) + d.H^2*(ell d.D.N)^100/(d.x.M*d.D.s))
def regular (k : ℕ) : Prop := d.Cost (d.raw e R) (d.paid k)

def routeSum (b : Bool) (z : ShortOrderedZ) :=
  (e.c.panels.map fun R =>
    if e.c.active R (Finset.range 2) then
      d.panel e.c R (Finset.range 2) (shortOrderedEnd b) z else 0).sum

def fiber (l : args) (b : Bool) (z : ShortOrderedZ) :=
  (e.c.panels.map fun R =>
    if e.c.active R (Finset.range 2) ∧ e.same l R.tree then
      d.panel e.c R (Finset.range 2) (shortOrderedEnd b) z else 0).sum

def twig (l : args) (b : Bool) (z : ShortOrderedZ) :=
  let p := shortOrderedEnd b z
  shortTwigGroup d.D d.f.ht.1 d.Q (fun _ => z.2) (d.G z) 0 e.i e.j
    l.1 l.2.1 l.2.2.1 l.2.2.2 p p

def placed (l : args) (h : Bool) (z : ShortOrderedZ) :=
  let p := shortOrderedEnd h z
  let A := e.arm l
  (CompactTree.twig A.old).run d.weights z.2 [A.x,A.y] fun U =>
    (CompactTree.twig (.inl a)).choose d.weights A.left p fun L =>
      (CompactTree.twig (.inl b)).choose d.weights A.right p fun V =>
        let T := shortTwigTree (fun _ => z.2) 0 A.side U p L V
        scalarFactor d.Q d.D.profile.val (Heat.Sites.pair a b) (Finset.range 2) T *
          productMoment d.D d.f.ht.1 (d.G z) (Finset.range 2) T

def PlacedRows : Prop :=
  ∀ l b, d.fiber e l b =ᵐ[d.χ] d.placed e l b

def ordinarySum (z : ShortOrderedZ) :=
  (e.c.panels.map fun R =>
    if e.ordinary R then d.diff e.c R (Finset.range 2) Prod.fst z else 0).sum

def ZeroRows : Prop :=
  ∀ b, d.R 3 b =ᵐ[d.χ] fun z => d.Q.alpha^2/8 * d.routeSum e b z

def FiberRows : Prop :=
  ∀ l b, d.fiber e l b =ᵐ[d.χ] d.twig e l b

def ZeroIdentity : Prop :=
  d.zero =ᵐ[d.χ] fun z => d.Q.alpha^2/8 *
    (d.ordinarySum e z + ∑ l : args, shortOrderedDiff (d.twig e l) z)

def Twigs (k : ℕ) := ∀ l, d.Cost (shortOrderedDiff (d.twig e l))
  (k*d.L^2*(d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M))

def OldCoeff (k : ℕ) : Prop :=
  ∀ᵐ z ∂d.χ, ∀ σ, e.c.legal R z.2 z.1 σ →
    |d.coeff e.c R z.2 z.1 σ| ≤ k*d.x.v

def Cases (k : ℕ) (P : ∀ e R, ShortOrderedFour.Fork e R → Prop) :=
  ∀ (e : ShortOrderedFour) R, e.ordinary R → ∀ f : e.Fork R, P e R f → d.regular e R k

def Box (k : ℕ) : Prop :=
  ∀ (e : ShortOrderedFour) R, e.ordinary R → ∀ f : e.Fork R, f.both →
    ∃ u ∈ R.freeSlots, ∃ v ∈ R.freeSlots, u ≠ v ∧
      ∀ᵐ z ∂d.χ, ∀ σ, Regular (d.delta e.c R (Finset.range 2) Prod.fst z) ∧
        |integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u,v] σ| ≤
          (k:ℝ)^3*d.H*d.P k

def OneSlot (k : ℕ) : Prop :=
  ∀ (e : ShortOrderedFour) R, e.ordinary R → ∀ f : e.Fork R, f.either →
    ∃ u ∈ R.freeSlots, ∃ v, u ≠ v ∧ (v = e.c.q ∨ v ∈ R.freeSlots) ∧
      ∀ᵐ z ∂d.χ, ∀ σ, Regular (d.delta e.c R (Finset.range 2) Prod.fst z) ∧
        |integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u] σ| ≤
          (k:ℝ)^3*d.H*Real.sqrt (d.P k)*
            Real.sqrt (if v = e.c.q then d.T z.2 else earlierSquareEnvelope d.D (d.u k) (σ v))

def AllRegular (k : ℕ) := ∀ (e : ShortOrderedFour) R, e.ordinary R → d.regular e R k

end ShortOrderedData

def ShortOrderedSplitStatement : Prop := ∀ e : ShortOrderedFour, e.split

def ShortOrderedZeroRowsStatement : Prop :=
  NormalizeStatement → ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → ∀ e, d.ZeroRows e

def ShortOrderedPlacedRowsStatement : Prop :=
  NormalizeStatement → ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → ∀ e, d.PlacedRows e

def ShortOrderedFiberRowsStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → ∀ e, d.PlacedRows e → d.FiberRows e

def ShortOrderedZeroIdentityStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) e, d.ZeroRows e → d.FiberRows e → d.ZeroIdentity e

def ShortOrderedTwigsStatement : Prop :=
  ShortTwigOrderedStatement → ShortOrderedAlong (fun d k => ∀ e, d.Twigs e k)

def ShortOrderedSingleStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k →
    d.Cases k (fun _ _ f => f.single)

def ShortOrderedBoxStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Scalar k → d.Box k)

def ShortOrderedOneSlotStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Scalar k → d.OneSlot k)

def ShortOrderedBothStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k → d.Box k →
    d.Cases k (fun _ _ f => f.both)

def ShortOrderedEitherStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k → d.OneSlot k →
    d.Cases k (fun _ _ f => f.either)

def ShortOrderedSeparateStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k → d.Scalar k →
    d.Cases k (fun _ _ f => f.separate)

def ShortOrderedSharedStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k → d.Scalar k →
    d.Cases k (fun _ _ f => f.shared)

def ShortOrderedOldCoeffStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → ∀ (e : ShortOrderedFour) R, e.ordinary R →
    ∀ f : e.Fork R, f.old → d.OldCoeff e R k)

def ShortOrderedOldStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k →
    (∀ (e : ShortOrderedFour) R, e.ordinary R → ∀ f : e.Fork R, f.old → d.OldCoeff e R k) →
    d.Cases k (fun _ _ f => f.old)

def ShortOrderedZeroSumStatement : Prop :=
  NormalizeStatement → ShortOrderedAlong (fun d k => d.Good k → d.Panels k →
    d.AllRegular k → ∀ e, d.ZeroIdentity e → d.Twigs e k →
    d.Cost d.zero ((d.W k)^12*(d.err k 2 + d.paid k +
      d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M)))

def ShortOrderedZeroPayStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k →
    d.Cost d.zero ((d.W k)^12*(d.err k 2 + d.paid k +
      d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M)) → d.Pay d.zero k)

def ShortOrderedZeroStatement : Prop :=
  NormalizeStatement → ShortTwigOrderedStatement → ShortOrderedAlong (fun d k =>
    d.Good k → d.Panels k → d.Scalar k → d.Pay d.zero k)

end
end SKSharp
