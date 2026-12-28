module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace SKPortable

noncomputable def rankCellMean (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in Ioo a b, f x) / (b - a)

def RankChildContrastStatement : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b → IntegrableOn f (Ioo a b) →
    let m := (a + b) / 2
    let left := rankCellMean f a m
    let right := rankCellMean f m b
    let parent := rankCellMean f a b
    let coeff := (left - right) / 2
    left - parent = coeff ∧ right - parent = -coeff

def RankContrastVariationSumStatement : Prop :=
  ∀ (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (a b : Fin n → ℝ),
    BoundedVariationOn f D →
    (∀ i, a i < b i ∧ Ioo (a i) (b i) ⊆ D ∧ IntegrableOn f (Ioo (a i) (b i))) →
    (∀ i j, i < j → b i ≤ a j) →
    (∑ i, |(rankCellMean f (a i) ((a i + b i) / 2) -
      rankCellMean f ((a i + b i) / 2) (b i)) / 2|) ≤ (eVariationOn f D).toReal

noncomputable def equalRankCut (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (b - a) * i / n

def RankAverageApproximationStatement : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ) (n : ℕ), a ≤ b → 0 < n →
    BoundedVariationOn f (Icc a b) → IntegrableOn f (Icc a b) →
    let part := fun i : ℕ => Ioo (equalRankCut a b n i) (equalRankCut a b n (i + 1))
    let averages := fun x => ∑ i ∈ Finset.range n,
      (part i).indicator (fun _ => rankCellMean f (equalRankCut a b n i)
        (equalRankCut a b n (i + 1))) x
    IntegrableOn averages (Icc a b) ∧
      (∫ x in Icc a b, |f x - averages x|) ≤ (b - a) / n * (eVariationOn f (Icc a b)).toReal

end SKPortable
