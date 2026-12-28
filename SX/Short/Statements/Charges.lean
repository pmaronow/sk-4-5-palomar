module
public import SX.Short.Statements.Rows
public import SX.Short.Statements.Twig
public import UShortTrialVariance

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open QuantitativePaper QuantitativeFollowup Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity History
open scoped Topology

def ShortFrequently (P : ∀ {s : ShortScope} {n : ℕ} (x : ShortCase s n),
    ShortFrame x → ℕ → Prop) : Prop :=
  ∀ s : ShortScope, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n,
    (k:ℝ) ≤ x.A → ∀ f : ShortFrame x, P x f k

def ShortBill {Z : Type} [MeasurableSpace Z] (χ : Measure Z) (G : Z → ℝ) (L : ℝ) :=
  Integrable G χ ∧ listAbs χ G ≤ L

namespace ShortFrame
variable {s n} {x : ShortCase s n} (f : ShortFrame x)
abbrev Q := CompactRow.ofTrial x.D f.hm f.ht f.hc
def meanEntry (p : Level) := jointTerms x.D f.ht.1 f.Q shortTiePool 4
  ((fun _ : Fin 0 => p),p) (fun _ => 1)
def meanValue (p : Level) :=
  f.T.slope 1 ((![p],p),fun y =>
    (overlap x.D.N (y (some 0,false)) (y (some 0,true))-expectedSelfOverlap x.D p)/x.W)
def meanMixed (p : Level) := f.meanEntry p 4 - blend x.D*x.W*f.meanValue p
def meanRest (p : Level) := expectedSelfOverlap x.D p - ∑ i, f.meanEntry p i
def meanFree (a : ℕ) (p : Level) := shortFreshTerm x.D f.ht.1 f.Q
  ((fun _ : Fin 0 => p),p) (fun _ => 1) a
def meanHigh (a : ℕ) (p : Level) := f.meanEntry p (if a = 3 then 6 else 7)-f.meanFree a p
def meanL (p : Level) := -f.meanEntry p 4
def meanU (p : Level) := -f.meanEntry p 5
def meanC (p : Level) := -(f.meanHigh 3 p+f.meanHigh 4 p+f.meanRest p)
def matchesP (P : Level → ℝ) : Prop :=
  ∀ p ∈ physicalInterior ∩ freeSupport x.D,
    P (varianceMap x.D p) = -∑ a ∈ Finset.Icc 2 4, f.meanFree a p
end ShortFrame

inductive ShortLocation where
  | prescribed | freshBefore | added | after

def shortClass {h : ℕ} (t : JointTimes h) (y : Level) : ShortLocation :=
  if y = t.2 then .added else if y ∈ List.ofFn t.1 then .prescribed
  else if y < t.2 then .freshBefore else .after

def shortReplacement {s n} {x : ShortCase s n} (f : ShortFrame x) {h : ℕ}
    (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ)
    (aug : Bool) (c : ShortLocation) (r : Level) : ℝ :=
  let e := jointInclusion (JointName h)
  let a := e (none,false)
  let b := e (none,true)
  let P := jointPast t.1
  let M := projectedNames e (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i
  let H := fun y : JointName h ⊕ Bool → Configuration x.D.N => G (y ∘ e)
  let V := if aug then augmentedMixedTest x.D H t.2 (.inr false) (.inr true) else H
  let I : Labels := if aug then {i} else {i,j}
  let B := if aug then jointAugment P t.2 else renameObservations (renameObserved e) P
  let T := combTree (.inl a) (.inl b) r B
  T.run (.ofFree x.D.s (freeMeasure x.D)) 0 (marks i ++ marks j) fun U =>
    if shortClass t (U.sharedLevel (mark i false) (mark i true)) = c then
      clockGateProduct (hardClockGate r) (mixedSplitGates i j) U *
        (mixedRowCharge x.D f.ht.1 V a b i j I U -
          mixedProjectedCharge x.D f.ht.1 H t.2 a b i j M U)
    else 0

def shortResidual {s n} {x : ShortCase s n} (f : ShortFrame x) {h : ℕ}
    (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ)
    (aug : Bool) (c : ShortLocation) : ℝ :=
  let R := shortReplacement f t G i j aug c
  if aug then limUnder (𝓝[>] t.2) R else R t.2

def shortResidualSum (g : ShortLocation → ℝ) :=
  g .prescribed + g .freshBefore + g .added + g .after

def shortPoolResidual (α : ℝ) (g : ℕ → ℕ → Bool → ShortLocation → ℝ) :=
  let e := fun i j => shortResidualSum (g i j false) - shortResidualSum (g i j true)
  α^2/8 * poolAverage shortTiePool 2 fun A =>
    let i := combMark A
    let j := combMark (A.erase i)
    e i j + e j i

def ShortResidualLimit {s n} {x : ShortCase s n} (f : ShortFrame x) {h : ℕ}
    (t : JointTimes h) (G : JointTest h x.D.N) : Prop :=
  ∀ i ∈ shortTiePool, ∀ j ∈ shortTiePool, i ≠ j → ∀ c,
    Tendsto (shortReplacement f t G i j true c) (𝓝[>] t.2) (𝓝 (shortResidual f t G i j true c))

def ShortReplacementLimitStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (h : ℕ)
    (t : JointTimes h), t ∈ jointDomain x.D h (· ≤ ·) →
    (∀ i, t.1 i < t.2) → ∀ G, shortTieIgnores x.D G → ShortResidualLimit f t G

def ShortReplacementIdentityStatement : Prop :=
  MoveStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (h : ℕ)
    (t : JointTimes h), t ∈ jointDomain x.D h (· < ·) →
    ∀ G, shortTieIgnores x.D G → ShortResidualLimit f t G →
    let A := shortTieChild x.D G t.2 x.W
    let y := (shortTieAppend t,t.2)
    jointTerms x.D f.ht.1 f.Q shortTiePool 4 t G 4 =
    blend x.D*x.W*f.T.slope (h+1) (y,A) +
      shortPoolResidual f.Q.alpha (shortResidual f t G)

def ShortReplacementWeakStatement : Prop :=
  ShortReplacementLimitStatement → ShortReplacementIdentityStatement →
    MoveStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (h : ℕ), 0 < h →
    ∀ t ∈ jointDomain x.D h (· ≤ ·), (∀ i, t.1 i < t.2) →
    ∀ G, shortTieIgnores x.D G →
    shortTieError x.D f.T h (t,G) = shortPoolResidual f.Q.alpha (shortResidual f t G)

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z)
def rate (w : Word) (k : ℕ) (a : ℕ) :=
  (2:ℝ)^(k*(w.length+1)^2)*((u.j:ℝ)+1)^120*x.A^a/x.M

def Residual (f : ShortFrame x) (w : Word) (k : ℕ) (c : ShortLocation) : Prop :=
  ∀ b, ∀ i ∈ shortTiePool, ∀ j ∈ shortTiePool, i ≠ j → ∀ aug,
    u.Cost (fun z => shortResidual f (u.upper w b z) (u.centered f w z) i j aug c)
      (u.rate w k 850)
end ShortRun

namespace ShortCase
variable {s n} (x : ShortCase s n)
def small (k : ℕ) := (k:ℝ)*x.A^(9/10:ℝ)/x.M
def Residual (f : ShortFrame x) (k : ℕ) (c : ShortLocation) : Prop :=
  ∀ i ∈ shortTiePool, ∀ j ∈ shortTiePool, i ≠ j → ∀ aug,
    ShortBill x.η₀ (fun q => shortResidual f ((fun _ : Fin 0 => q),q) (fun _ => 1) i j aug c)
      (x.small k)
end ShortCase

def ShortLane (c : ShortLocation) : Prop :=
  ShortAlong (fun u f w k => u.Residual f w k c) ∧
  ShortFrequently (fun x f k => x.Residual f k c)

def ShortReplacementStatement : Prop :=
  ShortInputs → ShortMixedStatement ∧
    ShortFrequently (fun x f k => ShortBill x.η₀ f.meanMixed ((k:ℝ)*x.r^3*x.A^(-(1/20:ℝ))))

end
end SKSharp
