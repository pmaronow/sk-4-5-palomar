module
public import SX.Lower.Statements.Start

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical ENNReal
namespace SKSharp.Low
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Cavity Heat.CompactShape Heat.CompactRow Heat.Placement LowerFork

namespace Sample
variable {P : Parameters} (X : Sample P)

def fresh (s : History.Word) (e : Bool) (x : ℝ) :=
  let T := jointTree (X.times s e x)
  let g := X.test s x
  poolAverage (Finset.range 4) 3 (fun A =>
    (X.Q.alpha/2)^A.card *
    T.run (.ofFree X.D.s (freeMeasure X.D)) 0 (tags marks A) fun U =>
      if ∀ i ∈ A, U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
          ∉ T.forkNodes then
        scalarFactor X.Q X.D.profile.val (pair (none,false) (none,true)) A U *
          productMoment X.D X.ht.1 g A U
      else 0) / (Nat.factorial 3 : ℝ)

def delta (f : ℝ → ℝ) (z : ℝ × ℝ) := f z.2 - f z.1

def prescribed (s : History.Word) (e : Bool) (x : ℝ) :=
  X.slot s 6 e x - X.fresh s e x

def quick (s : History.Word) (e : Bool) (x : ℝ) :=
  X.prescribed s e x + X.mixed s e x + X.slot s 5 e x + X.rest s e x

def total (s : History.Word) (e : Bool) (x : ℝ) :=
  X.slot s 3 e x + X.fresh s e x + X.quick s e x

structure Square : Prop where
  finite : IsFiniteMeasure X.square
  supported : ∀ᵐ z ∂X.square, z.1 ∈ X.region ∧ z.2 ∈ X.region ∧ |z.2-z.1| ≤ X.L
  fst : X.square.map Prod.fst = X.χ
  snd : X.square.map Prod.snd = X.χ
  cross : ∀ q : ℝ, X.square.real {z | q ∈ Set.uIcc z.1 z.2} ≤ 2*X.L
  shift : ∀ (u q : ℝ), 0 ≤ u → X.χ.real {x | q ∈ Icc x (x+u)} ≤ u
  twice : ∀ f K, Bill X.χ f K → Bill X.square (delta f) (K+K)

end Sample

def SquareStatement : Prop :=
  ∀ (P : Parameters) (X : Sample P), Tiling P.J X.t X.L → X.Square

def JensenStatement : Prop :=
  ∀ (P : Parameters) (X : Sample P), Tiling P.J X.t X.L → X.Square →
    ∀ (f : ℝ → ℝ) (K : ℝ), Integrable f X.χ → Bill X.square (Sample.delta f) K →
      ∃ a : Fin X.m → ℝ,
        (∀ i ∈ X.S, IntegrableOn (fun x => f x - a i) (X.cell i)) ∧
        (∑ i ∈ X.S, cellAbs (X.t i) X.L (fun x => f x - a i)) ≤ K

def QuickStatement : Prop := Uniform fun X C => X.Absolute X.quick C
def TotalDeltaStatement : Prop := Uniform fun X C => X.Difference X.total C
def TotalSquareStatement : Prop := Uniform fun X C =>
  Bill X.square (Sample.delta (X.total [] false)) (2^C * X.r^3)

end
end SKSharp.Low
