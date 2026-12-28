module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKPortable

abbrev RankLevel := Icc (0 : ℝ) 1

def rankCDF (η : Measure RankLevel) (q : RankLevel) : ℝ :=
  η.real (Iic q)

def rankLeftCDF (η : Measure RankLevel) (q : RankLevel) : ℝ :=
  η.real (Iio q)

def restrictedQuantile (η : Measure RankLevel) (w : ℝ) : RankLevel :=
  projIcc 0 1 zero_le_one
    (sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ η.real {q | (q : ℝ) ≤ x}})

def rankSlice (η : Measure RankLevel) (a b : ℝ) : Measure RankLevel :=
  (volume.restrict (Ioo a b)).map (restrictedQuantile η)

def windowLaw (η : Measure RankLevel) (a b : ℝ) : Measure RankLevel :=
  (ENNReal.ofReal (b - a))⁻¹ • rankSlice η a b

def QuantileSublevelStatement : Prop :=
  ∀ (η : Measure RankLevel), η univ < ⊤ →
    ∀ (w : ℝ) (q : RankLevel), 0 < w → w ≤ η.real univ →
      (restrictedQuantile η w ≤ q ↔ w ≤ rankCDF η q)

def QuantileMeasurabilityStatement : Prop :=
  ∀ η : Measure RankLevel, η univ < ⊤ →
    MonotoneOn (restrictedQuantile η) (Ioo 0 (η.real univ)) ∧
    Measurable (restrictedQuantile η)

def QuantilePushforwardStatement : Prop :=
  ∀ η : Measure RankLevel, η univ < ⊤ →
    rankSlice η 0 (η.real univ) = η

def QuantileBracketSupportStatement : Prop :=
  ∀ (η : Measure RankLevel), η univ < ⊤ →
    ∀ w ∈ Ioo 0 (η.real univ),
      let q := restrictedQuantile η w
      rankLeftCDF η q ≤ w ∧ w ≤ rankCDF η q ∧ q ∈ η.support

def QuantileFiberStatement : Prop :=
  ∀ (η : Measure RankLevel), η univ < ⊤ → ∀ q : RankLevel,
    ∀ᵐ w ∂volume.restrict (Ioo 0 (η.real univ)),
      (restrictedQuantile η w = q ↔ rankLeftCDF η q < w ∧ w ≤ rankCDF η q)

def AtomlessQuantileOrderStatement : Prop :=
  ∀ η : Measure RankLevel, η univ < ⊤ → (∀ q : RankLevel, η {q} = 0) →
    (∀ w ∈ Ioo 0 (η.real univ), rankCDF η (restrictedQuantile η w) = w) ∧
    StrictMonoOn (restrictedQuantile η) (Ioo 0 (η.real univ))

def RankSliceCumulativeStatement : Prop :=
  ∀ (η : Measure RankLevel), η univ < ⊤ →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ η.real univ →
      ∀ q : RankLevel, (rankSlice η a b) (Iic q) =
        ENNReal.ofReal (min b (rankCDF η q) - a)

def RankWindowLawStatement : Prop :=
  ∀ (η : Measure RankLevel), η univ < ⊤ →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ η.real univ →
      (rankSlice η a b) univ = ENNReal.ofReal (b - a) ∧
      rankSlice η a b ≤ η ∧
      (a < b → IsProbabilityMeasure (windowLaw η a b) ∧
        windowLaw η a b ≤ (ENNReal.ofReal (b - a))⁻¹ • η ∧
        (windowLaw η a b).support ⊆ η.support)

def OrderedRankWindowSupportStatement : Prop :=
  ∀ (η : Measure RankLevel) (a b c d : ℝ), η univ < ⊤ →
    0 ≤ a → a < b → b ≤ c → c < d → d ≤ η.real univ →
    ∀ x ∈ (rankSlice η a b).support, ∀ y ∈ (rankSlice η c d).support, x ≤ y

def RankSelectionStatement : Prop :=
  ∀ (η : Measure RankLevel) (R : Set ℝ) (A : Set RankLevel),
    η univ < ⊤ → MeasurableSet R → MeasurableSet A →
    let L := volume.restrict (Ioo 0 (η.real univ))
    let Q := restrictedQuantile η
    let selected := (L.restrict (R ∩ Q ⁻¹' A)).map Q
    selected = ((L.restrict R).map Q).restrict A ∧
    selected ≤ (L.restrict R).map Q ∧ selected ≤ η.restrict A

def HoledWindowSupportStatement : Prop :=
  ∀ (η : Measure RankLevel) (A : Set RankLevel), η univ < ⊤ → MeasurableSet A →
    let γ := η.restrict A
    (∀ᵐ w ∂volume.restrict (Ioo 0 (γ.real univ)), restrictedQuantile γ w ∈ A) ∧
    ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ γ.real univ →
      let ν := windowLaw γ a b
      ν.restrict A = ν ∧ ν.support ⊆ closure A ∩ η.support

def IntervalRestrictionRanksStatement : Prop :=
  ∀ (η : Measure RankLevel) (A : Set RankLevel), η univ < ⊤ →
    MeasurableSet A → OrdConnected A → 0 < (η.restrict A).real univ →
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ η.real univ ∧
      b - a = (η.restrict A).real univ ∧
      (volume.restrict (Ioo 0 (η.real univ))).restrict
        (restrictedQuantile η ⁻¹' A) = volume.restrict (Ioo a b)

def IntervalRestrictionSliceStatement : Prop :=
  ∀ (η : Measure RankLevel) (A : Set RankLevel) (a b : ℝ),
    η univ < ⊤ → MeasurableSet A → 0 ≤ a → a < b → b ≤ η.real univ →
    (volume.restrict (Ioo 0 (η.real univ))).restrict
      (restrictedQuantile η ⁻¹' A) = volume.restrict (Ioo a b) →
    ∀ (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ b - a →
      rankSlice (η.restrict A) u v = rankSlice η (a + u) (a + v)

def EndWindowCutterStatement : Prop :=
  ∀ (γ : Measure RankLevel) (k : ℝ), γ univ < ⊤ →
    (∀ q : RankLevel, γ {q} = 0) → 0 < k → 2 * k < γ.real univ →
    let b := γ.real univ
    let earlier := windowLaw γ 0 k
    let later := windowLaw γ (b - k) b
    ∃ l r : RankLevel,
      IsGreatest earlier.support l ∧ IsLeast later.support r ∧
      (l : ℝ) = essSup (fun z : RankLevel => (z : ℝ)) earlier ∧
      (r : ℝ) = essInf (fun z : RankLevel => (z : ℝ)) later ∧ l < r ∧
      γ.restrict (Iio l) = rankSlice γ 0 k ∧
      γ.restrict (Ioi r) = rankSlice γ (b - k) b ∧
      γ.real (Icc l r) = b - 2 * k

def OccupiedHullBandStatement : Prop :=
  ∀ (η : Measure RankLevel) (f : RankLevel → ℝ) (a b : RankLevel) (A : Set ℝ),
    Monotone f → OrdConnected A → (∀ᵐ q ∂η, f q ∈ A) →
    IsLeast η.support a → IsGreatest η.support b →
    MapsTo f (Ioo a b) A

def RestrictedRankStatement : Prop :=
  ∀ η : Measure RankLevel, η univ < ⊤ → 0 < η.real univ →
    Measurable (restrictedQuantile η) ∧ rankSlice η 0 (η.real univ) = η ∧
    ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ η.real univ →
      IsProbabilityMeasure (windowLaw η a b)

end SKPortable
