module
public import WeakClock
public import HeatThermalExpansion
public import HeatJointFourth

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} {O : Type} [Fintype O]

theorem trialThermalExpansion (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (H R : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hH₀ : ∀ w, 0≤H w) {C E : ℝ} (hC : 0≤C) (hE : 0≤E)
    (hH : ∀ w, |H w|≤C) (hR : ∀ w, |R w|≤E) (hL : ∀ w, |L w|≤1)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (pool : Labels) (r : ℕ) (hr : r+1 ≤ pool.card) :
    let Q := ofTrial D hn hρ clock
    let v := CompactWeights.ofFree D.s (freeMeasure D)
    let F := fun w => H w*R w
    |Q.W D.profile.val F L true ∅ ∅ T - ∑ j ∈ Finset.range (r+1),
      poolAverage pool j (Q.coefficient D.profile.val v F L T) / (j ! : ℝ)| ≤
      jointRemainderFactor (scalarSpeed D) r T.leafCount *
        (Real.sqrt (jointRowMass r T.leafCount*Q.originalThermal D.profile.val H R T) *
          Real.sqrt (Q.jointMomentSum D.profile.val v H T pool r)) := by
  let Q := ofTrial D hn hρ clock
  have h := Q.thermalCompactExpansion D.profile.val D.profile.property hν H R L hH₀ hC hE hH hR hL T hT ho hLive pool r hr
  rw [show Q.scalarRate=scalarSpeed D from ofTrial_scalarRate D hn hN hρ clock] at h
  exact h

theorem trialFirstOrderThermal (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (H R : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hH₀ : ∀ w, 0≤H w) {C E : ℝ} (hC : 0≤C) (hE : 0≤E)
    (hH : ∀ w, |H w|≤C) (hR : ∀ w, |R w|≤E) (hL : ∀ w, |L w|≤1)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied) :
    let Q := ofTrial D hn hρ clock
    let v := CompactWeights.ofFree D.s (freeMeasure D)
    let F := fun w => H w*R w
    let A := Finset.range 2
    |Q.W D.profile.val F L true ∅ ∅ T - ∑ j ∈ Finset.range 2,
      poolAverage A j (Q.coefficient D.profile.val v F L T) / (j ! : ℝ)| ≤
      jointRemainderFactor (scalarSpeed D) 1 T.leafCount *
        (Real.sqrt (jointRowMass 1 T.leafCount*Q.originalThermal D.profile.val H R T) *
          Real.sqrt (∑ i ∈ A, Q.jointWeight D.profile.val v H A (singlePower i 4) T)) := by
  let Q := ofTrial D hn hρ clock
  let A := Finset.range 2
  let v := CompactWeights.ofFree D.s (freeMeasure D)
  have hA : A.card=2 := Finset.card_range _
  have hA₀ : A.Nonempty := ⟨0,by decide⟩
  have h := trialThermalExpansion D hn hN hρ clock hν H R L hH₀ hC hE hH hR hL T hT ho hLive A 1 (by decide)
  have hw := Q.jointWeight_squares_le D.profile.val D.profile.property hν H hH₀ hC hH hA₀ T hT ho hLive
  change Q.jointWeight D.profile.val v H A (fun _ => 2) T ≤ _ at hw
  rw [hA] at hw
  have he : Q.jointMomentSum D.profile.val v H T A 1 = Q.jointWeight D.profile.val v H A (fun _ => 2) T := by
    change (∑ B ∈ A.powersetCard 2, Q.jointWeight D.profile.val v H B (fun _ => 2) T) = _
    rw [← hA,Finset.powersetCard_self,Finset.sum_singleton]
  change |Q.W D.profile.val (fun w => H w*R w) L true ∅ ∅ T - ∑ j ∈ Finset.range 2,
      poolAverage A j (Q.coefficient D.profile.val v (fun w => H w*R w) L T) / (j ! : ℝ)| ≤
      jointRemainderFactor (scalarSpeed D) 1 T.leafCount *
        (Real.sqrt (jointRowMass 1 T.leafCount*Q.originalThermal D.profile.val H R T) *
          Real.sqrt (Q.jointMomentSum D.profile.val v H T A 1)) at h
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _))
    (by unfold jointRemainderFactor partitionLoss; positivity))

end
end SKSharp.Heat.CompactRow
