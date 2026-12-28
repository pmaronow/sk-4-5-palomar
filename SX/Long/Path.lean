module
public import SX.Long.Interface
public import ShortThermalEarlyRead

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

abbrev LongList := Level × Level
abbrev LongTest := LongList → ℝ → ℝ → ℝ

def longCenteredTest (D : Trial) (f : LongTest) (z : LongList) (ω : Path.Point D) : ℝ :=
  let F := fun u : Path.Point D => f z (centeredSelf D z.2 u) (centeredSelf D z.1 u)
  F ω - ∫ u, F u ∂Path.law D

def longProjection (D : Trial) (f : LongTest) (w : Option (LongList → Level))
    (z : LongList) : Path.Point D → ℝ :=
  match w with
  | none => longCenteredTest D f z
  | some t => (Path.law D)[longCenteredTest D f z | Path.past D (t z)]

def LongVersion (D : Trial) (χ : Measure LongList) (f : LongTest)
    (w : Option (LongList → Level)) (P : LongList → Path.Point D → ℝ) : Prop :=
  Measurable (Function.uncurry P) ∧ Integrable (Function.uncurry P) (χ.prod (Path.law D)) ∧
    ∀ᵐ z ∂χ, P z =ᵐ[Path.law D] longProjection D f w z

def LongPathUniform (result : Trial → ℝ → ℝ → Measure LongList → ℝ → LongTest →
    Option (LongList → Level) → Prop) : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (K : Constants β) (R : ℝ), 1 ≤ R →
    ∃ C k : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Trial), D.N = n → ∀ (hDB : D.β = β) (i : ℕ),
      (∃ η S Qp W, LongSource K D hDB i η S Qp W) →
      hardStart D.N ≤ D.ρ → D.ρ ≤ stableStart D.N → D.ρ ≤ 1/2 →
      D.s = scheduledFloor D.N β → VarianceClockGeometry D → VarianceClockMassTransport D →
      let A := D.ρ/hardStart D.N
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      let F := R*logSize D.N^R
      logSize D.N ≤ A → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      paddedDefect D ≤ F*M^(-(2/3:ℝ)) →
      (∃ Δ : ℝ, MomentComparison D R Δ ∧ Δ^2/D.s ≤ F ∧ Δ ≤ F*M^(-(2/15:ℝ))) →
      ∀ (χ : Measure LongList) [IsFiniteMeasure χ], χ.real univ ≤ v →
      χ.map Prod.fst ≤ (freeMeasure D).restrict (cdfBand D i) →
      χ.map Prod.snd ≤ (freeMeasure D).restrict (cdfBand D i) →
      (∀ᵐ z ∂χ, z.2 ≤ z.1) →
      ∀ (L : ℝ) (f : LongTest), 0 ≤ L →
      Measurable (fun u : LongList × ℝ × ℝ => f u.1 u.2.1 u.2.2) →
      (∀ z, f z 0 0 = 0) →
      (∀ z x y x' y', |f z x y - f z x' y'| ≤ L*(|x-x'|+|y-y'|)) →
      ∀ w : Option (LongList → Level),
        w = none ∨ w = some Prod.fst ∨ w = some Prod.snd ∨ (∃ t, w = some (fun _ => t)) →
        result D v (C*logSize D.N^k) χ L f w

def LongProjectionStatement : Prop :=
  LongPathUniform fun D v C χ L f w =>
    ∃ P : LongList → Path.Point D → ℝ, LongVersion D χ f w P ∧
      let H := fun ω => ∫ z, P z ω ∂χ
      Integrable (fun ω => (H ω)^2) (Path.law D) ∧
      (∫ ω, (H ω)^2 ∂Path.law D) ≤ (C*L)^2 * χ.real univ / (clockMass D.N D.β D.ρ*v)

def longFreshObservation (D : Trial) (b : Bool) (y : Level) (ω : Path.Point D) : ℝ :=
  if b then Thermal.longitudinalResidual D y ω else centeredSelf D y ω

def LongFreshStatement : Prop :=
  LongPathUniform fun D _ C χ L f w =>
    (∃ P, LongVersion D χ f w P) ∧
    ∀ P, LongVersion D χ f w P →
    ∀ (b : Bool) (l u : LongList → Level), Measurable l → Measurable u →
      let H := fun z y => ∫ ω, P z ω * longFreshObservation D b y ω ∂Path.law D
      let J := fun z => ∫ y in Icc (l z) (u z), H z y ∂freeMeasure D
      Integrable (Function.uncurry H) (χ.prod (freeMeasure D)) ∧ Integrable J χ ∧
        (∫ z, |J z| ∂χ) ≤ C*L / clockMass D.N D.β D.ρ

end
end SKSharp
