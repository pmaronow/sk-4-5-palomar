module
public import SX.Short.Statements.MovingKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

namespace MovingPlacement

abbrev N (h : ℕ) := Name (JointName h)
abbrev Tree (h : ℕ) := CompactTree (N h)
abbrev Pay (h : ℕ) := Option Bool → Spine (N h) → ℝ

def old {h} : N h → Prop
  | .inl (some _,_) => True
  | _ => False

def marks (D : Trial) := freeMeasure D + Measure.dirac 0
def ren {h : ℕ} (g : Level → Level) : Spine (N h) → Spine (N h)
  | .hole => .hole
  | .fork t L S R => .fork (g t) (L.retimeClocks g) (ren g S) (R.retimeClocks g)

def liftTwo (D : Trial) (r y : Level) (q : Level) :=
  if q = 0 then varianceMap D r else if q = 1 then varianceMap D y else q

def ok {h} (F : Spine (N h) → ℝ) :=
  SpineTestMeasurable (fun _ : Unit => F) ∧ ∃ B : ℝ, ∀ P, |F P| ≤ B

def cellMass (m : ℕ) : ℝ := 16*(m+1:ℝ)^2

def Single (D : Trial) (h : ℕ) (x : N h) (S : Spine (N h)) : Prop :=
  ∃ m : ℕ, m ≤ 4*(S.size+1) ∧
    ∃ (P : Fin m → Spine (N h)) (a : Fin m → Level × Level → ℝ),
      (∀ i, Measurable (a i) ∧ (∀ z, |a i z| ≤ cellMass S.size) ∧ (P i).size ≤ S.size+2) ∧
      ∀ r : Level, ∀ F : Spine (N h) → ℝ, ok F →
        (ren (liftTwo D r 1) S).outside (nativeScalarWeights (imageProfile D) D.s) x 0 F =
          ∑ i, ∫ y, a i (r,y)*F (ren (liftTwo D r y) (P i)) ∂marks D

def MovingSingleStatement : Prop :=
  ∀ (s : ShortScope) (n : ℕ) (x : ShortCase s n) (_ : ShortFrame x) (h : ℕ)
    (a : N h) (S : Spine (N h)), 1 ∉ (S.plug (.leaf 0)).forkNodes → Single x.D h a S

mutual
  def forks {h} : Tree h → Multiset Level
    | .leaf _ => 0
    | .fork q cs => q ::ₘ forest cs
  def forest {h} : CompactForest (N h) → Multiset Level
    | .nil => 0
    | .cons T ts => forks T + forest ts
end

variable {s n} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h)

def view (_ : MovingProbe f h) (e : Option Bool) (P : Spine (N h)) :=
  (P.plug (exteriorLeaf 0 e)).retimeClocks (trialClockEquiv x.D f.hc).symm

def level (U : Tree h) := U.sharedLevel (mark 0 false) (mark 0 true)

structure Regular (U : Tree h) : Prop where
  ordered : U.orderedForks
  names : U.labels.Nodup
  exactNames : ∀ z, z ∈ U.labels ↔ old z ∨ z = mark 0 false ∨ z = mark 0 true
  oldChart : U.trimKeep old = (jointTree (d.v,d.t)).trimKeep old
  live : ¬U.shareLeaf (mark 0 false) (mark 0 true)
  nodup : (forks U).Nodup
  interior : ∀ q ∈ forks U, q ∈ Ioo (0:Level) 1

def Good (o : N h) (V U : Tree h) : Prop :=
  Regular d U ∧ o ∈ U.labels ∧ level U ≤ U.sharedLevel (mark 0 false) o ∧
    U.trimKeep (fun z => old z ∨ z = o) = some V

def outside (F : Pay h) :=
  let w := nativeScalarWeights (imageProfile x.D) x.D.s
  d.spine.outside w (mark 0 false) 0
      (fun P => P.outside w (mark 0 true) 0 (F none)) +
    d.spine.outside w (mark 0 false) 0 (F (some true)) +
    d.spine.outside w (mark 0 true) 0 (F (some false))

def live (F : Pay h) : Prop :=
  (∀ e, ok (F e)) ∧ ∀ e P, (view d e P).shareLeaf (mark 0 false) (mark 0 true) → F e P = 0

def gate (F : Pay h) : Pay h :=
  fun e P => if Regular d (view d e P) then F e P else 0

def support : MovingRule := fun d _ => d.strict →
  ∀ F, live d F → live d (gate d F) ∧ outside d F = outside d (gate d F)

def rho (D : Trial) (fresh : Bool) := if fresh then freeMeasure D else marks D

structure Grid (h : ℕ) where
  m : ℕ
  e : Fin m → Option Bool
  P : Fin m → Spine (N h)
  a : Fin m → Level × Level → ℝ
  fresh : Fin m → Bool

namespace Grid
variable (c : Grid h)
def slot (D : Trial) (i : Fin c.m) (r y : Level) := ren (liftTwo D r y) (c.P i)
def U (i : Fin c.m) (r y : Level) := view d (c.e i) (c.slot x.D i r y)
def sum (D : Trial) (F : Pay h) :=
  ∑ i, ∫ r, ∫ y, c.a i (r,y)*F (c.e i) (c.slot D i r y)
        ∂rho D (c.fresh i) ∂marks D

def Covers (k : ℕ) :=
  (c.m:ℝ) ≤ Sides.price h k ∧
  (∀ i, Measurable (c.a i) ∧ (∀ z, |c.a i z| ≤ Sides.price h k)) ∧
  (∀ F, live d F → outside d F = c.sum x.D F) ∧
  ∀ i, ∀ᵐ r ∂marks x.D, ∀ᵐ y ∂rho x.D (c.fresh i), c.a i (r,y) ≠ 0 →
    Regular d (c.U d i r y) ∧
    if c.fresh i then level (c.U d i r y) = y ∧ y ∉ range d.v
    else level (c.U d i r y) ∈ range d.v

def Anchored :=
  ∀ i, c.fresh i = true → ∀ᵐ r ∂marks x.D, ∃ o V,
    ∀ᵐ y ∂freeMeasure x.D, c.a i (r,y) ≠ 0 → Good d o V (c.U d i r y)
end Grid

def covered : MovingRule := fun d k => d.strict → ∃ c, Grid.Covers d c k
def anchored : MovingRule := fun d k =>
  d.strict → ∃ c, Grid.Covers d c k ∧ Grid.Anchored d c

def MovingSupportStatement : Prop := MovingUniform support
def MovingCoverStatement : Prop :=
  MovingSingleStatement → MovingAfter support covered
def MovingAnchorStatement : Prop := MovingAfter covered anchored

end MovingPlacement
end
end SKSharp
