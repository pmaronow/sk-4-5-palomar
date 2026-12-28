module
public import HeatCompactCoefficients

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology BigOperators Classical Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

theorem compactExpansion (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q} = 0)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (pool : Labels) (r : ℕ) (hr : r+1 ≤ pool.card) :
    |Q.W μ F L true ∅ ∅ T - ∑ j ∈ Finset.range (r+1),
      poolAverage pool j (Q.coefficient μ (.ofFree Q.floor (parisiFreeMeasure μ Q.floor)) F L T) / (j ! : ℝ)| ≤
      uniformRemainder r T.leafCount Q.scalarRate C G := by
  let S : Finset ClockLevel := insert 0 (insert 1 T.forkNodes)
  have h0 : 0 ∈ S := by simp [S]
  have h1 : 1 ∈ S := by simp [S]
  let ν := parisiFreeMeasure μ Q.floor
  let R := FRSB.preservingRound S
  let profiles := FRSB.preservingMeasure μ S
  let grid j := GridLaw.preserving μ Q.floor Q.floor_range hμ (hν 0) (hν 1) S h0 h1 j
  let w j := CompactWeights.ofFree Q.floor (ν.map (R j))
  let W := Q.W μ F L true ∅ ∅ T
  let Wj j := Q.W (profiles j) F L true ∅ ∅ T
  let coeff := Q.coefficient μ (.ofFree Q.floor ν) F L T
  let coeffj j := Q.coefficient (profiles j) (w j) F L T
  let E := uniformRemainder r T.leafCount Q.scalarRate C G
  have hS (j : ℕ) : T.forkNodes ⊆ (grid j).nodes := by
    intro q hq
    apply GridLaw.mem_preservingNodes S h0 h1 j
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
  have hEmb (j : ℕ) : ∃ t : GridTree (Name O) ((grid j).steps+2),
      t.compact (grid j).clock = T := by
    obtain ⟨B,hB⟩ := CompactTree.GridNodes.embed_root (grid j).toGridNodes T (hS j) ho
    refine ⟨cast (congrArg (GridTree (Name O)) (grid j).steps_add_two.symm) B,?_⟩
    exact (GridTree.compact_cast (grid j).clock (grid j).steps_add_two.symm B).trans hB
  choose t ht using hEmb
  have hfinite (j : ℕ) : |Wj j - ∑ i ∈ Finset.range (r+1),
      poolAverage pool i (coeffj j) / (i ! : ℝ)| ≤ E := by
    let Gj := grid j
    let P := Q.schedule Gj
    let B := t j
    have hB₀ : B.compact Gj.clock = T := ht j
    have hV : valid P.rootIndex ∅ B.expand := by
      unfold valid
      rw [← GridTree.labels_compact Gj.clock B,hB₀,hT]
    have hBLive : Live P.rootIndex B.expand := (GridTree.live_compact Gj.clock B).mpr (by rw [hB₀]; exact hLive)
    have hLeaf := GridTree.leaves_compact Gj.clock B
    rw [hB₀] at hLeaf
    let D := P.finiteMarkedNormalized F L Q.n_pos Q.alpha_pos.ne' B.expand hV
    have h := P.finiteNormalizedExpansion F L hC hG hF hL Q.n_pos Q.alpha_pos.ne' B.expand hV hBLive pool r hr
    change |D.W true ∅ ∅ B.expand 1 - ∑ i ∈ Finset.range (r+1),
        poolAverage pool i (fun A => D.K.apply A B.expand (fun u => cumulant (D.m u) A * D.W false A ∅ u 1)) / (i ! : ℝ)| ≤
        uniformRemainder r (leaves P.rootIndex B.expand) Q.scalarRate C G at h
    have hW : D.W true ∅ ∅ B.expand 1 = Wj j := by
      change _ = Q.W (profiles j) F L true ∅ ∅ T
      rw [← hB₀]
      exact Q.grid_W Gj rfl F L true (Finset.empty_subset _) B hV
    have hcoeff (A : Labels) :
        D.K.apply A B.expand (fun u => cumulant (D.m u) A * D.W false A ∅ u 1) = coeffj j A := by
      change _ = Q.coefficient (profiles j) (w j) F L T A
      rw [← hB₀]
      exact Q.grid_coefficient Gj rfl F L A B hV
    rw [hW] at h
    simp_rw [hcoeff] at h
    have hLeaf' : leaves P.rootIndex B.expand = T.leafCount := hLeaf
    rw [hLeaf'] at h
    exact h
  have hμj : Tendsto profiles atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  have hW := Q.W_tendsto hμj F L true ∅ ∅ T
  have hcoef (A : Labels) : Tendsto (fun j => coeffj j A) atTop (𝓝 (coeff A)) :=
    Q.coefficient_tendsto hμj hν R (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
      F L hC hG hF hL T A
  have hsum : Tendsto (fun j => ∑ i ∈ Finset.range (r+1), poolAverage pool i (coeffj j) / (i ! : ℝ)) atTop
      (𝓝 (∑ i ∈ Finset.range (r+1), poolAverage pool i coeff / (i ! : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    unfold poolAverage
    exact ((tendsto_finsetSum _ (fun A _ => hcoef A)).const_mul _).div_const _
  change |W - (∑ j ∈ Finset.range (r+1), poolAverage pool j coeff / (j ! : ℝ))| ≤ E
  exact le_of_tendsto ((show Tendsto Wj atTop (𝓝 W) from hW).sub hsum).abs (.of_forall hfinite)

end
end SKSharp.Heat.CompactRow
