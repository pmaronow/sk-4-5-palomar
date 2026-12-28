module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

abbrev canonicalFreeRank (D : Trial) (w : ℝ) : ℝ := freeQuantile D w

abbrev canonicalTotalRank (μ : Paper.ParisiMeasure) (r : ℝ) : ℝ := totalQuantile μ r

def extendFreeRanks (s : ℝ) (Q : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo s 1).indicator (fun r => Q (r - s))

def rankDistanceSq (s : ℝ) (Q R : ℝ → ℝ) : ℝ :=
  ∫ w, (Q w - R w)^2 ∂freeRanks s

def freeRankVelocity (D : Trial) (μ : Profile D.s) (w : ℝ) : ℝ :=
  canonicalFreeRank (atProfile D μ) w - canonicalFreeRank D w

def centerRightTrace (s : ℝ) (C : ℝ → ℝ) (w : ℝ) : ℝ :=
  if w < 1 - s then sInf (C '' Ioo w (1 - s)) else sSup (C '' Ioo 0 (1 - s))

def centerLeftTrace (s : ℝ) (C : ℝ → ℝ) (w : ℝ) : ℝ :=
  if 0 < w then sSup (C '' Ioo 0 w) else sInf (C '' Ioo 0 (1 - s))

def trialValue (D : Trial) : ℝ := fieldFunctional D.N D.β D.ρ D.s D.profile.val

def trialObjectiveExcess (D : Trial) : ℝ :=
  trialValue D - fieldMinimum D.N D.β D.ρ D.s

def rankMismatch (D : Trial) (w : ℝ) : ℝ :=
  expectedSelfOverlap D (freeQuantile D w) - canonicalFreeRank D w

def levelLength : Measure Level := volume.comap (fun q : Level => (q : ℝ))

end SKUpper
