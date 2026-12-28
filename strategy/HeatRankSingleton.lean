module
public import HeatRankDummy

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

abbrev singleRankFourth (μ : Paper.ParisiMeasure) (v : CompactWeights) (H : (O → Configuration n) → ℝ)
    (r : ClockLevel → ℝ) (T : CompactTree (Name O)) (i : ℕ) :=
  Q.rankedVariation μ v H {i} (fun j => singlePower j 4) r T

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem rankedFourth_single_retain (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q,parisiFreeMeasure μ Q.floor {q}=0) (H : (O → Configuration n) → ℝ) (hH : ∀ w,0≤H w)
    {C : ℝ} (hC : 0≤C) (hH' : ∀ w, |H w|≤C) {c : ClockLevel → ℝ} (hc : Continuous c) (hc₀ : ∀ q,1≤c q)
    (T : CompactTree (Name O)) (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (hSize : T.leafCount≤6) :
    let v := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
    Q.rankedFourth μ v H c T ≤ 400*∑ i ∈ Finset.range 2,Q.singleRankFourth μ v H (fun q => (c q)⁻¹) T i := by
  let S := prescribed T
  let M := FRSB.preservingMeasure μ S
  let Rnd := FRSB.preservingRound S
  let ν := parisiFreeMeasure μ Q.floor
  let v (j : ℕ) := CompactWeights.ofFree Q.floor (ν.map (Rnd j))
  let v₀ := CompactWeights.ofFree Q.floor ν
  let r (q : ClockLevel) := (c q)⁻¹
  let A := Finset.range 2
  let V (j : ℕ) := Q.rankedFourth (M j) (v j) H c T
  let V₀ := Q.rankedFourth μ v₀ H c T
  let U (i j : ℕ) := Q.singleRankFourth (M j) (v j) H r T i
  let U₀ (i : ℕ) := Q.singleRankFourth μ v₀ H r T i
  have hr (q : ClockLevel) : 0≤r q := inv_nonneg.mpr (zero_le_one.trans (hc₀ q))
  have hCdf : Continuous r := hc.inv₀ fun q => (zero_lt_one.trans_le (hc₀ q)).ne'
  have hB (q : ClockLevel) : ‖r q‖≤1 := by
    rw [Real.norm_of_nonneg (hr q)]
    exact inv_le_one_of_one_le₀ (hc₀ q)
  have hFinite (j : ℕ) : V j≤400*∑ i ∈ A,U i j := by
    let G := Q.priceGrid μ hμ hν T j
    let B := Q.priceGridTree μ hμ hν T ho j
    let P := Q.schedule G
    let rG (q : ℕ) := r (G.clock q)
    have hB : B.compact G.clock=T := Q.priceGridTree_compact μ hμ hν T ho j
    have hBv : valid P.rootIndex ∅ B.expand := by
      unfold valid
      rw [← GridTree.labels_compact G.clock B,hB,hT]
    have hBl : Live P.rootIndex B.expand := (GridTree.live_compact G.clock B).mpr (by rwa [hB])
    have hLeaf : leaves P.rootIndex B.expand≤6 :=
      ((GridTree.leaves_compact G.clock B).trans (congrArg CompactTree.leafCount hB)).trans_le hSize
    have h := P.rankedFourth_finite_le H hH rG (fun _ => hr _) B.expand hBv hBl hLeaf
    have hLeft := (Q.grid_rankedVariation G rfl H A (fun i => singlePower i 4) r B hBv).trans
      (congrArg (Q.rankedFourth (M j) (v j) H c) hB)
    have hRight (i : ℕ) := (Q.grid_rankedVariation G rfl H {i} (fun i => singlePower i 4) r B hBv).trans
      (congrArg (fun T => Q.singleRankFourth (M j) (v j) H r T i) hB)
    change P.rankVariation A B.expand (fun U => ∑ i ∈ A,r (G.clock (P.markHeight U i))*
        P.normalizedPower H A (singlePower i 4) U) ≤
      400*∑ i ∈ A,P.rankVariation {i} B.expand (fun U => ∑ j ∈ ({i}:Labels),r (G.clock (P.markHeight U j))*
        P.normalizedPower H {i} (singlePower j 4) U) at h
    change P.rankVariation A B.expand (fun U => ∑ i ∈ A,r (G.clock (P.markHeight U i))*
      P.normalizedPower H A (singlePower i 4) U)=V j at hLeft
    have hRight' (i : ℕ) : P.rankVariation {i} B.expand (fun U => ∑ j ∈ ({i}:Labels),r (G.clock (P.markHeight U j))*
      P.normalizedPower H {i} (singlePower j 4) U)=U i j := hRight i
    rw [hLeft] at h
    simp_rw [hRight'] at h
    exact h
  have hM : Tendsto M atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  have hLim (B : Labels) := Q.rankedVariation_tendsto hM hν Rnd (FRSB.measurable_preservingRound S)
    (FRSB.tendsto_preservingRound S) hCdf zero_le_one hB H hC hH' B (fun i => singlePower i 4) T
  have hV : Tendsto V atTop (𝓝 V₀) := hLim A
  have hU (i : ℕ) : Tendsto (U i) atTop (𝓝 (U₀ i)) := hLim {i}
  exact le_of_tendsto_of_tendsto hV ((tendsto_finsetSum A (fun i _ => hU i)).const_mul _)
    (.of_forall hFinite)

end
end SKSharp.Heat.CompactRow
