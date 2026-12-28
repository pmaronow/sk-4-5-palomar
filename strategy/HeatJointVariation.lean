module
public import HeatJointPower

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type}

abbrev jointWeight (μ : Paper.ParisiMeasure) (v : CompactWeights) (H : (O → Configuration n) → ℝ)
    (A : Labels) (e : ℕ → ℕ) (T : CompactTree (Name O)) : ℝ :=
  T.variation v (tags marks A) (Q.powerMoment μ H A e)

theorem jointWeight_tendsto {L : Type*} {l : Filter L} [l.IsCountablyGenerated]
    {μ : L → Paper.ParisiMeasure} {μ₀ : Paper.ParisiMeasure} (hμ : Tendsto μ l (𝓝 μ₀))
    {ν : Measure ClockLevel} [IsFiniteMeasure ν] (hν : ∀ q, ν {q}=0)
    (round : L → ClockLevel → ClockLevel) (hr : ∀ k, Measurable (round k))
    (hr' : ∀ q, Tendsto (fun k => round k q) l (𝓝 q)) (H : (O → Configuration n) → ℝ)
    {C : ℝ} (hC : 0≤C) (hH : ∀ w, |H w|≤C) (A : Labels) (e : ℕ → ℕ) (T : CompactTree (Name O)) :
    Tendsto (fun k => Q.jointWeight (μ k) (.ofFree Q.floor (ν.map (round k))) H A e T) l
      (𝓝 (Q.jointWeight μ₀ (.ofFree Q.floor ν) H A e T)) :=
  (Q.powerTests hμ H hC hH A e).variation_converge hν round hr hr' Q.floor (tags marks A) T

variable [Fintype O]

theorem grid_jointWeight (G : GridLaw) (hFloor : G.floor=Q.floor)
    (H : (O → Configuration n) → ℝ) (A : Labels) (e : ℕ → ℕ) (T : GridTree (Name O) (G.steps+2))
    (hT : valid (G.steps+2) ∅ T.expand) :
    let P := Q.schedule G
    variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) T.expand
      (P.normalizedPower H A e) = Q.jointWeight G.profile G.weight H A e (T.compact G.clock) := by
  let P := Q.schedule G
  have hMass : P.mass = G.mass := funext (G.rowSchedule_mass _ _ _ _ _ _ _ _ _)
  change variationSum P.mass (G.steps+2) (P.mass (G.steps+2)) _ _ _ = _
  rw [hMass]
  apply GridTree.variation_compact
  intro U hU
  have hU' : valid (G.steps+2) A U.expand := by
    change GridTree.expLabels U = (active A).val
    change GridTree.expLabels T = (active (O := O) ∅).val at hT
    rw [hU,hT,tags_labels]
  exact Q.grid_powerMoment G hFloor H A e U hU'

theorem jointWeight_nonneg (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (H : (O → Configuration n) → ℝ)
    (hH : ∀ w, 0≤H w) {C : ℝ} (hC : 0≤C) (hH' : ∀ w, |H w|≤C)
    (A : Labels) (e : ℕ → ℕ) (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val)
    (ho : T.orderedForks) (hLive : T.occupied) :
    0≤Q.jointWeight μ (.ofFree Q.floor (parisiFreeMeasure μ Q.floor)) H A e T := by
  let S := prescribed T
  have h := Q.jointWeight_tendsto (FRSB.tendsto_preservingMeasure μ S) hν (FRSB.preservingRound S)
    (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S) H hC hH' A e T
  apply ge_of_tendsto h
  apply Eventually.of_forall
  intro j
  let G := Q.priceGrid μ hμ hν T j
  let B := Q.priceGridTree μ hμ hν T ho j
  let P := Q.schedule G
  have hB : B.compact G.clock = T := Q.priceGridTree_compact μ hμ hν T ho j
  have hBv : valid P.rootIndex ∅ B.expand := by
    unfold valid
    rw [← GridTree.labels_compact G.clock B,hB,hT]
  have hBl : Live P.rootIndex B.expand := (GridTree.live_compact G.clock B).mpr (by rwa [hB])
  change 0≤Q.jointWeight G.profile G.weight H A e T
  rw [← hB,← Q.grid_jointWeight G rfl H A e B hBv]
  exact P.signedGrid.nonneg (tags marks A) hBl _ (P.normalizedPower_nonneg H hH A e)

end
end SKSharp.Heat.CompactRow
