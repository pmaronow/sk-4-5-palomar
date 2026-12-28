module
public import SX.Long.Statements.SpineThermal
public import ShortThermalPrefixOverlap

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

namespace SKSharp.Long.Spine
noncomputable section
open Heat Heat.MarkedNames UpperFlank

abbrev TimeChoice := Option (LongList → Level)
def permitted (w : TimeChoice) : Prop :=
  w = none ∨ w = some Prod.fst ∨ w = some Prod.snd ∨ (∃ t, w = some (fun _ => t))

def amplitude (d : Row) (b : Mode) : ℝ := if b then d.B else 1

def LipschitzTestStatement : Prop :=
  ∀ d, Data d → ∀ b,
    let f := test d b
    Measurable (fun u : LongList × ℝ × ℝ => f u.1 u.2.1 u.2.2) ∧
    (∀ z, f z 0 0 = 0) ∧
    ∀ z x y x' y', |f z x y - f z x' y'| ≤ 5*amplitude d b*(|x-x'|+|y-y'|)

abbrev Version (d : Row) := LongList → Path.Point d.D → ℝ

def response (d : Row) (P : Version d) (j : Bool) (z : LongList) (y : Level) : ℝ :=
  ∫ ω, P z ω * longFreshObservation d.D j y ω ∂Path.law d.D

def TimePrice (d : Row) (t : ℝ) : Prop :=
  ∀ s b w, permitted w →
    let μ := law d s
    ∃ P, LongVersion d.D μ (test d b) w P ∧ ∀ j,
      let H := response d P j
      Integrable (Function.uncurry H) (μ.prod (freeMeasure d.D)) ∧
        ∀ l u : LongList → Level, Measurable l → Measurable u →
          Paid μ (fun z => ∫ y in Icc (l z) (u z), H z y ∂freeMeasure d.D)
            (t*amplitude d b/d.M)

def TimePriceStatement : Prop :=
  LongFreshStatement → LipschitzTestStatement → Across fun d t => Data d → TimePrice d t

def clockSum (d : Row) (y : Level) := (varianceMap d.D y : ℝ)+cdf d.D y

def Window (d : Row) (t : ℝ) (c : LongList → Level → ℝ) : Prop :=
  Measurable (Function.uncurry c) ∧
  ∃ (l u : LongList → Level) (a : LongList → Level → ℝ),
    Measurable l ∧ Measurable u ∧ Measurable (Function.uncurry a) ∧
    (∀ z y, |a z y| ≤ t) ∧
    (∀ z x y, x ≤ y → |a z y - a z x| ≤ t*(clockSum d y-clockSum d x)) ∧
    ∀ z, Good d z → ∀ᵐ y ∂freeMeasure d.D, c z y = (Icc (l z) (u z)).indicator (a z) y

def Windows (d : Row) (t : ℝ) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, ¬old r →
    ∀ᵐ u ∂auxLaw d r, Window d t (weight d b h r u)

def WindowStatement : Prop :=
  NormalizeStatement → Across fun d t => Data d → Windows d t

def Weighted (d : Row) (t : ℝ) : Prop :=
  ∀ s b w, permitted w →
    let μ := law d s
    ∃ P, LongVersion d.D μ (test d b) w P ∧ ∀ j c, Window d t c →
      let H := fun z y => c z y * response d P j z y
      Integrable (Function.uncurry H) (μ.prod (freeMeasure d.D)) ∧
      Paid μ (fun z => ∫ y, H z y ∂freeMeasure d.D) (3*t^2*amplitude d b/d.M)

def WeightedStatement : Prop :=
  ∀ d t, Data d → Band d t → TimePrice d t → Weighted d t

def onPath (r : Rte) : Prop :=
  ∃ flag : Bool, r.tree.sharedLevel (mark 0 flag) (.inl left) = split r

def Pruned (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r) (s : Bool) : Prop :=
  let μ := law d s
  ∃ (w v : TimeChoice) (a : ℝ), permitted w ∧ permitted v ∧ (a = 0 ∨ a = 1) ∧
    ∀ P Q, LongVersion d.D μ (test d b) w P → LongVersion d.D μ (test d b) v Q →
      ∀ᵐ z ∂μ, ∀ᵐ y ∂freeMeasure d.D,
        integrand d b h r u .reduced z y =
          weight d b h r u z y * (response d P false z y + a*response d Q true z y)

def Prune (cl : Rte → Prop) : Prop :=
  NormalizeStatement → JointErrorsStatement → ∀ d, Data d →
    ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, ¬old r → cl r →
      ∀ s, ∀ᵐ u ∂auxLaw d r, Pruned d b h r u s

def OnPathStatement : Prop := Prune onPath
def OffPathStatement : Prop := Prune fun r => ¬onPath r

def ReducedPrice (d : Row) (t : ℝ) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, ¬old r → ∀ s,
    ∀ᵐ u ∂auxLaw d r, Paid (law d s) (slice d b h r u .reduced)
      (6*t^2*amplitude d b/d.M)

def ReducedPriceStatement : Prop :=
  ∀ d t, Data d → Band d t → Regular d → Weighted d t → Windows d t →
    (∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, ¬old r →
      ∀ s, ∀ᵐ u ∂auxLaw d r, Pruned d b h r u s) → ReducedPrice d t

end
end SKSharp.Long.Spine
