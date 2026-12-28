module
public import UEarlyLongRows
public import UNativeLongRecovery
public import ULongConeScale

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

def LongSource {β : ℝ} (K : Constants β) (D : Trial) (hDB : D.β = β)
    (i : ℕ) (η : Measure Level) (S : Set Level) (Qp W : ℝ) : Prop :=
  let A := D.ρ/hardStart D.N
  let r := radius D.N
  (∃ (O : Trial) (μ : Profile O.s) (top C : ℝ) (U : Finset (ℝ × ℝ)),
    D = atProfile O μ ∧ Ordinary O ∧ Penalized D (trialCenter O) ∧
    A ≤ r^(-(7/20:ℝ)) ∧ S = earlyLongKeep D i K.far C ∧
    η = earlyLongBand O D top C i K.far U ∧ Qp = 3*C ∧ W = UpperFlank.width r A) ∨
  (SectionFive D (hDB.symm ▸ K) .middle ∧ lateNativeTime D ∧
    S = nativeLongKeep D i K.far ∧ η = (freeMeasure D).restrict S ∧
    Qp = 3*K.far+1 ∧ W = rankWidth r A)

structure LongGeometry {β : ℝ} (K : Constants β) (D : Trial) (hDB : D.β = β)
    (i : ℕ) (R : ℝ) (η : Measure Level) (π : Measure (Level × Level)) : Prop where
  time : hardStart D.N ≤ D.ρ ∧ D.ρ ≤ stableStart D.N ∧ D.ρ ≤ 1/2
  floor_eq : D.s = scheduledFloor D.N β
  clock : VarianceClockGeometry D
  mass : VarianceClockMassTransport D
  scales :
    let A := D.ρ/hardStart D.N
    let v := bandValue D.s i
    logSize D.N ≤ A ∧ A^(-(501/500:ℝ)) ≤ v ∧ v ≤ 1
  comparison :
    let M := clockMass D.N D.β D.ρ
    let F := R*logSize D.N^R
    paddedDefect D ≤ F*M^(-(2/3:ℝ)) ∧
      ∃ Δ : ℝ, MomentComparison D R Δ ∧ Δ^2/D.s ≤ F ∧ Δ ≤ F*M^(-(2/15:ℝ))
  band : η ≤ (freeMeasure D).restrict (cdfBand D i)
  generation :
    let A := D.ρ/hardStart D.N
    let H := rankWidth (radius D.N) A
    let B := nativeNearHeight D
    ∃ (S : Set Level) (Qp W Cv : ℝ) (j : ℕ),
      LongSource K D hDB i η S Qp W ∧
      0 ≤ Qp ∧ H ≤ W ∧ 0 < Cv ∧ j < recoveryDepth A ∧
      (∀ᵐ q ∂η, q ∈ S) ∧
      (∀ q ∈ S, q ∈ (hardNear D i K.far ∩ freeSupport D) ∩ physicalInterior ∧
        |rightCurvature D (varianceMap D q)| ≤ 2*B ∧
        |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4) ∧
      π = orderedGeneration η (actualCurvaturePairCell D i S Qp K.far Cv H W B) j ∧
      ActualOrderedGeometry D η S H W B π
  cone :
    let A := D.ρ/hardStart D.N
    let H := rankWidth (radius D.N) A
    let B := nativeNearHeight D
    let M := clockMass D.N D.β D.ρ
    B/M+H*Real.sqrt (bandValue D.s i*actualCone D B π/M) ≤
      R*logSize D.N^R*(pressureBudget D.N*A^(-(1/100:ℝ)))

def LongUniform (P : Trial → Measure Level → ℝ → ℝ → ℝ → ℝ → ℝ →
    Measure (Level × Level) → Prop) : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (K : Constants β) (R : ℝ), 1 ≤ R →
    ∃ C k : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Trial), D.N = n → ∀ (hDB : D.β = β) (i : ℕ)
        (η : Measure Level) (π : Measure (Level × Level)),
        LongGeometry K D hDB i R η π →
        let A := D.ρ/hardStart D.N
        P D η A (rankWidth (radius D.N) A) (nativeNearHeight D) C k π

def LongPricesStatement : Prop :=
  LongUniform fun D η A H B C k π =>
    ∃ linear quadratic remaining : Level × Level → ℝ,
      Integrable linear π ∧ Integrable quadratic π ∧ Integrable remaining π ∧
      LongSignedPrices D η A H B C k π linear quadratic remaining

def LongStatement : Prop := LongUniform LongSignedPrice

theorem long_of_prices (h : LongPricesStatement) : LongStatement := by
  intro β hβ K R hR
  obtain ⟨C,k,hC,rows⟩ := h β hβ K R hR
  refine ⟨C,k,hC,?_⟩
  filter_upwards [rows] with n hn
  intro D hN hDB i η π hGeo
  obtain ⟨_,_,_,_,_,_,hPrices⟩ := hn D hN hDB i η π hGeo
  exact hPrices.price

end
end SKSharp
