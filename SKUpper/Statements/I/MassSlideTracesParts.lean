module
public import SKUpper.Definitions.Local.I.FixedCenter
public import QuantitativeFollowup.VectorOverlapDeficit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

def physicalPrimitive (D : Trial) (q : Level) : ℝ :=
  QuantitativeFollowup.vectorOverlapDeficit (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

def slideVelocity (η : Measure Level) (y : Level) (x : ℝ) : ℝ :=
  (if (y : ℝ) ≤ x then η.real univ else 0) - η.real {q : Level | (q : ℝ) ≤ x}

def rankPenaltyFromCDF (s : ℝ) (C a : ℝ → ℝ) : ℝ :=
  (∫ w, (C w)^2 ∂freeRanks s) + ∫ x in (0 : ℝ)..1,
    ∫ w in (a x - s)..(1 - s), 2 * (x - C w)

def MassSlidePenaltyCDFStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ), IsCenter D.s C →
    rankDistanceSq D.s (canonicalFreeRank D) C = rankPenaltyFromCDF D.s C (cdf D)

def MassSlideFeasibleCDFStatement : Prop :=
  ∀ (D : Trial) (η : Measure Level) (y : Level), η ≤ freeMeasure D →
    ∃ path : ℝ → Profile D.s, path 0 = D.profile ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
        cdf (atProfile D (path ε)) x = cdf D x + ε * slideVelocity η y x

def MassSlideTracesRightSlideTraceStatement : Prop :=
  ∀ (s : ℝ) (C : ℝ → ℝ), s ∈ Ioc (0 : ℝ) (1 / 2) → IsCenter s C →
    ∀ (x a v : ℝ), x ∈ Icc 0 1 → a ∈ Icc 0 (1 - s) → 0 ≤ v → a + v ≤ 1 - s →
      HasDerivWithinAt (fun ε => ∫ w in (a + ε * v)..(1 - s), 2 * (x - C w))
        (-2 * (x - centerRightTrace s C a) * v) (Icc (0 : ℝ) 1) 0

def MassSlideTracesLeftSlideTraceStatement : Prop :=
  ∀ (s : ℝ) (C : ℝ → ℝ), s ∈ Ioc (0 : ℝ) (1 / 2) → IsCenter s C →
    ∀ (x a v : ℝ), x ∈ Icc 0 1 → a ∈ Icc 0 (1 - s) → v ≤ 0 → 0 ≤ a + v →
      HasDerivWithinAt (fun ε => ∫ w in (a + ε * v)..(1 - s), 2 * (x - C w))
        (-2 * (x - centerLeftTrace s C a) * v) (Icc (0 : ℝ) 1) 0

def MassSlideObjectiveVariationStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ) (η : Measure Level) (y : Level), Penalized D C →
    η ≤ freeMeasure D →
    0 ≤ ∫ x in (0 : ℝ)..1,
      (expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - 2 * x +
        (if (y : ℝ) ≤ x then centerRightTrace D.s C (cdf D x - D.s)
          else centerLeftTrace D.s C (cdf D x - D.s))) * slideVelocity η y x

end SKUpper
