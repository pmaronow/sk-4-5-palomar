module
public import SX.Long.Interface

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

def EarlyLongStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β,
    ∀ top C Cw Q Cv : ℝ, top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
      ∃ Bmin Cm km Cr kr : ℝ, 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
        EarlyLongRowsOn K top C Cw Q Cv Bmin Cm km Cr kr

def EarlyLongPreparationStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β,
    ∀ top C Cw Q Cv : ℝ, top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ Bmin Cm km R : ℝ, 1 ≤ Cm ∧ 0 ≤ km ∧ 1 ≤ R ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, ∀ hO : AtTimeSumNode n β ρ O, Ordinary O →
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
      (∃ P : Level → ℝ, EarlyNearMeanInput D (earlyLongOriginal O D top i K.far U)
        i K.far false Cm km P) ∧
      let W := UpperFlank.width (radius D.N) A
      let B := nativeNearHeight D
      let M := clockMass D.N D.β D.ρ
      let S := earlyLongKeep D i K.far C
      let η := earlyLongBand O D top C i K.far U
      let cells := actualCurvaturePairCell D i S (3*C) K.far Cv H W B
      ∀ j < recoveryDepth A,
        let π := orderedGeneration η cells j
        ActualOrderedGeometry D η S H W B π →
        B/M+H*Real.sqrt (bandValue D.s i*actualCone D B π/M) ≤
          (1+Real.sqrt 2)*(pressureBudget D.N*A^(-(1/100:ℝ))) →
        LongGeometry K D hO.2.1 i R η π

theorem earlyLong_of_rows (long : LongStatement)
    (prep : EarlyLongPreparationStatement) : EarlyLongStatement := by
  intro β hβ K top C Cw Q Cv ht hC hw hQ hv
  obtain ⟨Bmin,Cm,km,R,hm,hk,hR,ready⟩ := prep β hβ K top C Cw Q Cv ht hC hw hQ hv
  obtain ⟨Cr,kr,hr,prices⟩ := long β hβ K R hR
  refine ⟨Bmin,Cm,km,Cr,kr,hm,hk,hr,?_⟩
  unfold EarlyLongRowsOn
  filter_upwards [ready, prices] with n hReady hPrices
  intro ρ hρ hρ' O hO ho μ hp D A H Δ hF hΔ hLog hA i hi hi' hs U K₀ hU
  obtain ⟨mean,geom⟩ := hReady ρ hρ hρ' O hO ho μ hp hF hΔ hLog hA i hi hi' hs U hU
  refine ⟨mean,?_⟩
  intro A' r H' W B M S η cells j hj π hGeom hCone
  exact hPrices D hO.1 hO.2.1 i η π (geom j hj hGeom hCone)

end
end SKSharp
