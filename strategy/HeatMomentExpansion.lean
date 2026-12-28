module
public import WeakClock
public import HeatPhysicalPrice

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames Cavity SKRow.Schedule Signed

def momentConstant (d C : ℝ) (r ℓ : ℕ) : ℝ :=
  C*(r+1:ℝ)*partitionLoss d (ℓ+2*(r+1))

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

theorem momentCompactExpansion (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ 1)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (pool : Labels) (r : ℕ) (hr : r+1 ≤ pool.card) :
    |Q.W μ F L true ∅ ∅ T - ∑ j ∈ Finset.range (r+1),
      poolAverage pool j (Q.coefficient μ (.ofFree Q.floor (parisiFreeMeasure μ Q.floor)) F L T) / (j ! : ℝ)| ≤
      weightedRemainder r T.leafCount (momentConstant Q.scalarRate C r T.leafCount)
        (T.charge (Q.pairCost μ (r+1)) + ∫ q, Q.pairCost μ (r+1) q ∂parisiFreeMeasure μ Q.floor) := by
  let S := prescribed T
  let μj := FRSB.preservingMeasure μ S
  let f := fun j => Q.pairCost (μj j) (r+1)
  let fLim := Q.pairCost μ (r+1)
  have hμj : Tendsto μj atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  apply Q.weightedCompactExpansion μ hμ hν F L hC hF hL T hT ho hLive pool r hr f fLim
    (B := momentConstant Q.scalarRate C r T.leafCount) (C₀ := Q.scalarRate^(r+1))
  · unfold momentConstant partitionLoss
    positivity
  · exact pow_nonneg Q.scalarRate_pos.le _
  · exact fun _ => (Q.pairCost_continuous _ _).measurable
  · exact fun _ => Q.pairCost_nonneg _ _
  · intro j q
    rw [Real.norm_eq_abs,abs_of_nonneg (Q.pairCost_nonneg (μj j) _ q)]
    exact Q.pairCost_le _ _ _
  · exact fun q => Q.pairCost_tendsto hμj (r+1) (tendsto_const_nhds (x := q))
  · exact fun q => Q.pairCost_tendsto hμj (r+1) (FRSB.tendsto_preservingRound S q)
  · apply Eventually.of_forall
    intro j
    let G := Q.priceGrid μ hμ hν T j
    let A := Q.priceGridTree μ hμ hν T ho j
    have hA : A.compact G.clock = T := Q.priceGridTree_compact μ hμ hν T ho j
    have hvalid : valid (Q.schedule G).rootIndex ∅ A.expand := by
      unfold valid
      rw [← GridTree.labels_compact G.clock A,hA,hT]
    have live : Live (Q.schedule G).rootIndex A.expand :=
      (GridTree.live_compact G.clock A).mpr (by rwa [hA])
    have hLeaf : leaves (Q.schedule G).rootIndex A.expand = T.leafCount := by
      rw [GridTree.leaves_compact G.clock A,hA]
    have h := Q.finitePhysicalPrice G rfl F L hC hF hL A.expand hvalid live r
    change (Q.schedule G).FinitePrice F L A.expand r (fun k => f j (G.clock (k+1))) _
    change (Q.schedule G).FinitePrice F L A.expand r (fun k => f j (G.clock (k+1)))
      (momentConstant Q.scalarRate C r (leaves (Q.schedule G).rootIndex A.expand)) at h
    rw [hLeaf] at h
    exact h

theorem trialMomentExpansion (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ 1)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (pool : Labels) (r : ℕ) (hr : r+1 ≤ pool.card) :
    let Q := ofTrial D hn hρ clock
    let f := Q.pairCost D.profile.val (r+1)
    |Q.W D.profile.val F L true ∅ ∅ T - ∑ j ∈ Finset.range (r+1),
      poolAverage pool j (Q.coefficient D.profile.val (.ofFree D.s (freeMeasure D)) F L T) / (j ! : ℝ)| ≤
      weightedRemainder r T.leafCount (momentConstant (scalarSpeed D) C r T.leafCount)
        (T.charge f + ∫ q, f q ∂freeMeasure D) := by
  let Q := ofTrial D hn hρ clock
  have h := Q.momentCompactExpansion D.profile.val D.profile.property hν F L hC hF hL T hT ho hLive pool r hr
  rw [show Q.scalarRate = scalarSpeed D from ofTrial_scalarRate D hn hN hρ clock] at h
  exact h

end
end SKSharp.Heat.CompactRow
