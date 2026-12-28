module
public import UEarlyCutActual
public import ULongBand
public import ULongConeEarlyActual
public import UHighNearSum
public import UShortNearBand
public import UWindowListDensity

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale

def earlyLongKeep (D : Trial) (i : ℕ) (far C : ℝ) : Set Level :=
  earlyNearKeep D i far ∩ {q : Level | (q:ℝ) ≤ 3*C*bandValue D.s i}

def earlyLongOriginal (O D : Trial) (top : ℝ) (i : ℕ) (far : ℝ) (U : Finset (ℝ×ℝ)) : Measure Level :=
  let A := D.ρ/hardStart D.N
  let W := width (radius D.N) A
  (coarseRetainedBand O D top A W i U).restrict (hardNear D i far)

def earlyLongBand (O D : Trial) (top C : ℝ) (i : ℕ) (far : ℝ) (U : Finset (ℝ×ℝ)) : Measure Level :=
  (earlyLongOriginal O D top i far U).restrict (earlyLongKeep D i far C)

structure EarlyLongBandRows (O D : Trial) (top C : ℝ) (i : ℕ) (far Cv Cm km Cr kr : ℝ)
    (U : Finset (ℝ×ℝ)) : Prop where
  mean : ∃ P : Level → ℝ, EarlyNearMeanInput D (earlyLongOriginal O D top i far U) i far false Cm km P
  covariance :
    let A := D.ρ/hardStart D.N
    let r := radius D.N
    let H := rankWidth r A
    let W := width r A
    let B := nativeNearHeight D
    let M := clockMass D.N D.β D.ρ
    let S := earlyLongKeep D i far C
    let η := earlyLongBand O D top C i far U
    let cells := actualCurvaturePairCell D i S (3*C) far Cv H W B
    ∀ j < recoveryDepth A,
      let π := orderedGeneration η cells j
      ActualOrderedGeometry D η S H W B π →
      B/M+H*Real.sqrt (bandValue D.s i*actualCone D B π/M) ≤
        (1+Real.sqrt 2)*(pressureBudget D.N*A^(-(1/100:ℝ))) →
      LongSignedPrice D η A H B Cr kr π

def EarlyLongRowsOn {β : ℝ} (K : Constants β)
    (top C Cw Q Cv Bmin Cm km Cr kr : ℝ) : Prop :=
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := D.ρ/hardStart D.N
      let H := rankWidth (radius D.N) A
      let Δ := Cw*pressureWidth D
      CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      logSize n^Bmin ≤ A → A ≤ (radius D.N)^(-(7/20:ℝ)) →
      ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
      ScalarNearBandOn D i K.far Cv →
      ∀ U : Finset (ℝ×ℝ),
      let K₀ := upperSlope A (bandValue D.s i)
      (∀ x ∉ coarseDiscard U, ∀ a b : ℝ, x ∈ Icc a b →
        (((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar)).real
          (Icc a b) ≤ K₀*(b-a+H)) →
      EarlyLongBandRows O D top C i K.far Cv Cm km Cr kr U

def EarlyLongHighNearVariance (β far Bmin : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ,
    hardStart n ≤ ρ → ρ < scheduledTilt n → logSize n^Bmin ≤ ρ/hardStart n →
    ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A far)) ≤
        C*pressureBudget n*A^(-(1/10000:ℝ))

end
end SKSharp.UpperFlank
