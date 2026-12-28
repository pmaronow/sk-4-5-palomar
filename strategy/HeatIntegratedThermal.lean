module
public import WeakClock
public import HeatTrialThermal
public import EnergyReplacementPrice

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter SKUpper
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} {O : Type} [Fintype O]

def firstOrderError (Q : CompactRow n) (μ : Paper.ParisiMeasure) (v : CompactWeights)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (T : CompactTree (Name O)) : ℝ :=
  |Q.W μ F L true ∅ ∅ T - ∑ j ∈ Finset.range 2,
    poolAverage (Finset.range 2) j (Q.coefficient μ v F L T) / (j ! : ℝ)|

theorem firstOrderThermal_majorant {Y : Type*} [MeasurableSpace Y] {χ : Measure Y}
    (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (H R : Y → (O → Configuration n) → ℝ) (L : Y → (O → Bool) → ℝ)
    (hH₀ : ∀ x w, 0≤H x w) {C E : ℝ} (hC : 0≤C) (hE : 0≤E)
    (hH : ∀ x w, |H x w|≤C) (hR : ∀ x w, |R x w|≤E) (hL : ∀ x w, |L x w|≤1)
    (T : Y → CompactTree (Name O)) (ℓ : ℕ)
    (hT : ∀ᵐ x ∂χ, (T x).labels=(active (O := O) ∅).val ∧ (T x).orderedForks ∧ (T x).occupied ∧ (T x).leafCount=ℓ)
    {A B : ℝ}
    (hA : Moving.Majorant χ (fun x => (ofTrial D hn hρ clock).originalThermal D.profile.val (H x) (R x) (T x)) A)
    (hB : Moving.Majorant χ (fun x => ∑ i ∈ Finset.range 2,
      (ofTrial D hn hρ clock).jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) (H x)
        (Finset.range 2) (singlePower i 4) (T x)) B) :
    Moving.Majorant χ
      (fun x => (ofTrial D hn hρ clock).firstOrderError D.profile.val (.ofFree D.s (freeMeasure D))
        (fun w => H x w*R x w) (L x) (T x))
      (jointRemainderFactor (scalarSpeed D) 1 ℓ * (Real.sqrt (jointRowMass 1 ℓ*A)*Real.sqrt B)) := by
  have hMass : 0≤jointRowMass 1 ℓ := by unfold jointRowMass; positivity
  have hK : 0≤jointRemainderFactor (scalarSpeed D) 1 ℓ := by unfold jointRemainderFactor partitionLoss; positivity
  refine ((SKSharp.Energy.sqrtProduct_majorant (hA.scale hMass) hB).scale hK).mono ?_
  filter_upwards [hT] with x hx
  have h := trialFirstOrderThermal D hn hN hρ clock hν (H x) (R x) (L x) (hH₀ x) hC hE (hH x) (hR x) (hL x)
    (T x) hx.1 hx.2.1 hx.2.2.1
  dsimp only at h
  rw [hx.2.2.2] at h
  exact h

end
end SKSharp.Heat.CompactRow
