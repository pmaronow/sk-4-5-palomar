module
public import SX.Short.Statements.ShiftPaths
public import UQArmCommute
public import UQScalarAssignments
public import UQMixedSlot

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

structure ShortShiftDiagram (h : ℕ) where
  c : ShortPanel h 2
  i : ℕ
  j : ℕ
  distinct : i ≠ j
  pool : Finset.range 2 = ({i,j} : Labels)
  order : c.tags.map Prod.fst = marks i ++ marks j

abbrev ShortShiftFlags (h : ℕ) := Fin h × Bool × Bool × Bool × Bool

namespace ShortShiftDiagram
variable {h : ℕ} (d : ShortShiftDiagram h)
abbrev a (h : ℕ) : JointName h := (none,false)
abbrev b (h : ℕ) : JointName h := (none,true)
abbrev arm (l : ShortShiftFlags h) : Twig.Arm h :=
  ⟨l.1,d.i,d.j,d.distinct,l.2.1,l.2.2.1,l.2.2.2.1,l.2.2.2.2⟩

def same (l : ShortShiftFlags h) (R : ShortRoute h) : Prop :=
  let A := d.arm l
  ∃ U L V : Twig.Tree h, U.labels = A.old ::ₘ A.x ::ₘ A.y ::ₘ 0 ∧
    L.labels = A.left ::ₘ Sum.inl (a h) ::ₘ 0 ∧ V.labels = A.right ::ₘ Sum.inl (b h) ::ₘ 0 ∧
    R.tree = shortTwigTree d.c.v A.slot A.side U d.c.p L V

def live (R : ShortRoute h) := R ∈ d.c.rs ∧ OffPair R.tree d.c.p (Finset.range 2)
def regular (R : ShortRoute h) := d.live R ∧ ¬∃ l, d.same l R

structure Fork (R : ShortRoute h) where
  m : ℕ
  S : Spine (Twig.Label h)
  T : Fin m → Twig.Tree h
  frame : Frame R.tree d.c.p (jointTree (d.c.v,d.c.p)) (.inl (a h)) (.inl (b h)) S T

namespace Fork
variable {h : ℕ} {d : ShortShiftDiagram h} {R : ShortRoute h} (e : d.Fork R)
def idle := ¬∃ r s, TwoUsed e.T markLeft markRight d.i d.j r s
def both := ∃ r s, BothInside e.T d.i d.j r s
def mixed := ∃ r s, r ≠ s ∧
  ((∃ x, OutsideOne e.S e.T d.i r x ∧ Inside e.T d.j s) ∨
   (∃ y, Inside e.T d.i r ∧ OutsideOne e.S e.T d.j s y))
def prior := ∃ r s, r ≠ s ∧ ∃ x y, OutsideOne e.S e.T d.i r x ∧ OutsideOne e.S e.T d.j s y
end Fork

end ShortShiftDiagram

def ShortShiftDiagramStatement : Prop :=
  ShortPanelExistStatement → ∀ h : ℕ, Nonempty (ShortShiftDiagram h)

def ShortShiftClassStatement : Prop :=
  ∀ h (d : ShortShiftDiagram h) R, d.regular R →
    ∃ e : d.Fork R, e.idle ∨ e.both ∨ e.mixed ∨ e.prior

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

variable (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))

abbrev piece (z : Z) (L : List Level) (σ : Times) :=
  integrateSlots (freeMeasure x.D) (u.frozen f w d.c R z) L σ

def joins (L : List Level) (σ : Times) (U : Z → ℝ) (z : Z) :=
  U z + ((R.freeSlots.diff L).map (fun y => u.early f w (σ y) z)).sum

def Slice (U : Z → ℝ) (k : ℕ) (L : List Level) :=
  L.Nodup ∧ (∀ t ∈ L, t ∈ R.freeSlots) ∧
  SlotsAE (freeMeasure x.D) (fun σ =>
    ∃ a b c e : Level, ∀ᵐ z ∂u.χ,
      |u.piece f w d R z L σ| ≤ Sides.price w.length k *
        (u.joins f w R L σ U z + u.late f w a b z + u.late f w c e z))
    (R.freeSlots.diff L) id

def Slices (k : ℕ) : Prop :=
  ∀ U, u.OldCover f w U → ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R →
    ∃ L, u.Slice f w d R U k L

def SlicesFor (k : ℕ) (P : ∀ {h} {d : ShortShiftDiagram h} {R}, d.Fork R → Prop) :=
  ∀ U, u.OldCover f w U → ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R →
    ∀ e : d.Fork R, P e → ∃ L, u.Slice f w d R U k L

def HoldCost (k : ℕ) :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R →
    u.Cost (u.hold f w d.c R)
      (Sides.price w.length k * shortPolynomial u.j * x.A^200/x.M)

end ShortRun

def shortShiftSlices : ShortRule := fun u f w k => u.Slices f w k
def shortShiftCase (P : ∀ {h} {d : ShortShiftDiagram h} {R}, d.Fork R → Prop) : ShortRule :=
  fun u f w k => u.SlicesFor f w k P
def shortShiftHoldCost : ShortRule := fun u f w k => u.HoldCost f w k

def ShortShiftIdleStatement : Prop :=
  ShortThen shortLocalRule (shortShiftCase (fun e => e.idle))

def ShortShiftSlotPayStatement : Prop :=
  ShortThen (shortAnd shortShiftPrices shortShiftSlices) shortShiftHoldCost

end
end SKSharp
