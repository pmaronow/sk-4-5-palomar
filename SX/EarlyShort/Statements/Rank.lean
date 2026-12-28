module
public import SX.EarlyShort.Statements.Band
public import UOrderedPin
public import URankScope

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

def ESCoarse (D : Trial) (i : ℕ) (r A : ℝ) (U : Finset (ℝ × ℝ)) : Prop :=
  ∀ y ∉ coarseDiscard U, ∀ a b : ℝ, y ∈ Icc a b →
    (((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar)).real
      (Icc a b) ≤ upperSlope A (bandValue D.s i)*(b-a+rankWidth r A)

structure ESRankData (D : Trial) (top A : ℝ) (i : ℕ) (far : ℝ)
    (U : Finset (ℝ × ℝ)) (ζ : Measure Level) : Prop where
  finite : IsFiniteMeasure ζ
  density : ζ ≤ ENNReal.ofReal (fineDensity A (bandValue D.s i)) • levelLength
  band : ζ ≤ (freeMeasure D).restrict (cdfBand D i)
  near : ∀ᵐ q ∂ζ, q ∈ hardNear D i far
  carrier : ∀ᵐ q ∂ζ, q ∈ pinCarrier D (bandValue D.s i)
  closed : ∀ᵐ q ∂ζ, q ∈ closedBand D top A (bandValue D.s i)
  good : ∀ᵐ q ∂ζ, BandIntervalAxis.coordinate D .scalar q ∉ coarseDiscard U

def ESSubmeasureStatement : Prop :=
  ∀ (O D : Trial) (top : ℝ) (i : ℕ) (far : ℝ) (U : Finset (ℝ × ℝ)),
    ESBandData O D top i far U →
    ∀ ζ : Measure Level, ζ ≤ earlyLongOriginal O D top i far U →
      ESRankData D top (D.ρ/hardStart D.N) i far U ζ

def ESStage (D : Trial) (ζ : Measure Level) (r A v : ℝ) (j m : ℕ) (x : ℝ) : Prop :=
  let l := upperRankShift r A m
  let h := upperShift r A m
  let P := upperGrowth A j*(2:ℝ)^m
  ∀ s ∈ Icc 0 (l/2),
    let q := rankMark ζ s x
    let p := rankMark ζ l x
    let p' := rankMark ζ (2*l) x
    h ≤ fineDensity A v*((p:ℝ)-(q:ℝ)) ∧
    h ≤ (varianceMap D p':ℝ)-(varianceMap D p:ℝ) ∧
    (p':ℝ)-(q:ℝ) ≤ 2*P*l ∧
    (varianceMap D p':ℝ)-(varianceMap D q:ℝ) ≤ 8*P*l

structure ESOrigin (D : Trial) (ζ : Measure Level) (r A v : ℝ) (d j : ℕ) : Prop where
  domain : ∀ᵐ x ∂scheduledRankLaw ζ r A d j,
    ∀ u ∈ Icc 0 (2*upperRankShift r A d), x+u ∈ Ioo 0 (ζ.real univ)
  marginal : ∀ u ∈ Icc 0 (2*upperRankShift r A d),
    (scheduledRankLaw ζ r A d j).map (rankMark ζ u) ≤ ζ
  stage : ∀ m ≤ d, ∀ᵐ x ∂scheduledRankLaw ζ r A d j, ESStage D ζ r A v j m x

def ESOriginStatement : Prop :=
  ∀ (D : Trial) (top r A : ℝ) (i : ℕ) (far : ℝ) (U : Finset (ℝ × ℝ))
    (ζ : Measure Level), VarianceClockGeometry D → 0 < r → 16 ≤ A →
    bandValue D.s i ≤ 1 → ESCoarse D i r A U → ESRankData D top A i far U ζ →
    ∀ d j : ℕ, ESOrigin D ζ r A (bandValue D.s i) d j

def ESScheduleStatement : Prop :=
  ∀ (B : ℕ) (top C Q Cv : ℝ), top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Q → 0 < Cv →
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      ∀ A v : ℝ, 16 ≤ A → A ≤ (radius n)^(-(7/20:ℝ)) → A ≤ (ell n)^B →
        A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        let r := radius n
        let d := shortResponseDepth n
        Q*(root n)^40 ≤ v ∧
        ∀ j : ℕ, (j:ℝ) ≤ 2*(Cv+1)*ell n →
          2*upperRankShift r A d ≤ v/upperGrowth A j ∧
          ∀ m ≤ d, upperTotalSpan r A j m ≤ r^(199/200:ℝ)

structure ESPrepared (O D : Trial) (top : ℝ) (i : ℕ) (far Cv : ℝ)
    (U : Finset (ℝ × ℝ)) : Prop where
  band : ESBandData O D top i far U
  start : hardStart D.N ≤ D.ρ
  large : 16 ≤ D.ρ/hardStart D.N
  unit : bandValue D.s i ≤ 1
  scalar : ScalarNearBandOn D i far Cv
  coarse : ESCoarse D i (radius D.N) (D.ρ/hardStart D.N) U
  data : ∀ ζ : Measure Level, ζ ≤ earlyLongOriginal O D top i far U →
    ESRankData D top (D.ρ/hardStart D.N) i far U ζ
  origin : ∀ ζ : Measure Level, ζ ≤ earlyLongOriginal O D top i far U →
    ∀ j : ℕ, ESOrigin D ζ (radius D.N) (D.ρ/hardStart D.N) (bandValue D.s i)
      (shortResponseDepth D.N) j
  schedule :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let d := shortResponseDepth D.N
    let v := bandValue D.s i
    ∀ j : ℕ, (j:ℝ) ≤ 2*(Cv+1)*ell D.N →
      2*upperRankShift r A d ≤ v/upperGrowth A j ∧
      ∀ m ≤ d, upperTotalSpan r A j m ≤ r^(199/200:ℝ)
  loss :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let d := shortResponseDepth D.N
    let v := bandValue D.s i
    ∀ (C Δ : ℝ), CDFControls D top C Δ → Δ ≤ v →
      ∀ j : ℕ, (j:ℝ) ≤ 2*(Cv+1)*ell D.N →
      ∀ ζ : Measure Level, ζ ≤ earlyLongOriginal O D top i far U →
        (volume.restrict (Ioo 0 (ζ.real univ))).real (scheduledRanks ζ r A d j)ᶜ ≤
          (1+6*C)*(v/upperGrowth A j)

def ESPreparedStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ShortBandFamily K B top C Cw Q Cv 16 fun O D i U =>
      ESPrepared O D top i K.far Cv U ∧ Cw*pressureWidth D ≤ bandValue D.s i

end
end SKSharp
