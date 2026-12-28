module
public import SX.Short.Statements.PrimitivePanels

@[expose] public section
open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Primitive
noncomputable section
open UpperFlank Heat Heat.Sites BudgetScale

variable {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (d : Family o Z)

abbrev moving := {z | (d.x z).2 ≠ d.t z}

def Approximation : Prop :=
  ∃ u : ℕ → Family o Z,
    (∀ i, (u i).Strict ∧ (u i).χ = d.χ.restrict (moving d) ∧ (u i).e = d.e) ∧
    ∀ᵐ z ∂d.χ.restrict (moving d),
      (∀ i, (u i).G z = d.G z) ∧
      Tendsto (fun i => (u i).x z) atTop (𝓝 (d.x z)) ∧
      Tendsto (fun i => (u i).other z) atTop (𝓝 (d.other z))

def ApproximationStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (d : Family o Z), Approximation d

def WeakTransferStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (d : Family o Z), Limit o → Approximation d → ∀ k, StrictPrice o k → d.Paid k

def FullPrice (o : Order r) (k : ℕ) : Prop :=
  StrictPrice o k ∧ ∀ {Z : Type} [MeasurableSpace Z] (d : Family o Z), d.Paid k

def FullPriceStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∃ k, ∀ {r : Row β} (o : Order r), FullPrice o k

abbrev zeroChart (p : Level) : JointTimes 0 := ((fun _ => p),p)
abbrev zeroOrder (r : Row β) (a : ℕ) (ha : a ∈ Finset.Icc 2 4) : Order r :=
  ⟨0,a,ha,2,by norm_num,le_rfl,1,zero_le_one⟩

abbrev fresh (r : Row β) (a : ℕ) (p : Level) :=
  shortFreshTerm r.D r.ht.1 r.Q (zeroChart p) (fun _ => 1) a

def unclipped (r : Row β) (a : ℕ) (ha : a ∈ Finset.Icc 2 4) : Prop :=
  ∀ p, fresh r a p = value (zeroOrder r a ha) (zeroChart p) (fun _ => 1)

abbrev step (m : ℕ) (x : ℕ → Level) (i : Fin m) :=
  x i ∈ physicalInterior ∧ x (i.val+1) ∈ physicalInterior ∧ x i < x (i.val+1)

abbrev sample (m : ℕ) (x : ℕ → Level) : Measure (Fin m) :=
  Measure.count.restrict {i | step m x i}

def Counting (m : ℕ) (x : ℕ → Level) : Prop :=
  (∀ q, (sample m x).real {i | q ∈ Icc (x i) (x (i.val+1))} ≤ 2) ∧
    (∀ f : Fin m → ℝ, listAbs (sample m x) f =
      ∑ i : Fin m, if step m x i then |f i| else 0)

abbrev cap (r : Row β) (k : ℕ) := 4*(2:ℝ)^k*r.V

def PartitionBound (f : Level → ℝ) (B : ℝ) : Prop :=
  (∀ p ∈ physicalInterior, |f p| ≤ B) ∧
    ∀ (m : ℕ) (x : ℕ → Level), Monotone x →
      (∑ i : Fin m, if step m x i then |f (x (i.val+1)) - f (x i)| else 0) ≤ 2*B

abbrev extend (f : Level → ℝ) := physicalInterior.indicator f

def ClosedBound (f : Level → ℝ) (B : ℝ) : Prop :=
  (∀ p, |extend f p| ≤ B) ∧ eVariationOn (extend f) univ ≤ ENNReal.ofReal (4*B)

def PrimitiveBound (r : Row β) (B : ℝ) : Prop :=
  ∃ P : Level → ℝ, Measurable P ∧ BddAbove (range fun q => |P q|) ∧
    eVariationOn P univ < ⊤ ∧ scalarPrimitiveBV P ≤ 15*B ∧
    ∀ p ∈ physicalInterior, P (varianceMap r.D p) = -∑ a ∈ Finset.Icc 2 4, fresh r a p

def UnclipStatement : Prop :=
  ∀ {β : ℝ} (r : Row β) (a : ℕ) (ha : a ∈ Finset.Icc 2 4), unclipped r a ha

def CountingStatement : Prop :=
  ∀ (m : ℕ) (x : ℕ → Level), Monotone x → Counting m x

def PartitionStatement : Prop :=
  ∀ {β : ℝ} (r : Row β) (a : ℕ) (ha : a ∈ Finset.Icc 2 4), unclipped r a ha →
    CountingStatement → ∀ k, FullPrice (zeroOrder r a ha) k → PartitionBound (fresh r a) (cap r k)

def EndJumpsStatement : Prop :=
  ∀ (f : Level → ℝ) (B : ℝ), 0 ≤ B → PartitionBound f B → ClosedBound f B

def PullbackStatement : Prop :=
  ∀ {β : ℝ} (r : Row β) (B : ℝ), 0 ≤ B →
    (∀ a ∈ Finset.Icc 2 4, ClosedBound (fresh r a) B) → PrimitiveBound r B

def VarianceRateStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∃ H : ℝ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      shortFreeVariance D ≤ H*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))

def PrimitiveBoundStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∃ k, ∀ r : Row β, PrimitiveBound r (cap r k)

end
end SKSharp.Primitive
