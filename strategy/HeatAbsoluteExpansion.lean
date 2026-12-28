module
public import HeatJointVariation
public import HeatAbsoluteFinite

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type}

abbrev absoluteMomentSum (μ : Paper.ParisiMeasure) (w : CompactWeights) (H : (O → Configuration n) → ℝ)
    (T : CompactTree (Name O)) (pool : Labels) (r : ℕ) : ℝ :=
  ∑ A ∈ pool.powersetCard (r+1), Q.jointWeight μ w H A (fun _ => 1) T

variable [Fintype O]

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
theorem absoluteCompactExpansion (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C : ℝ} (hC : 0≤C) (hF : ∀ w, |F w|≤C) (hL : ∀ w, |L w|≤1)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (pool : Labels) (r : ℕ) (hr : r+1 ≤ pool.card) :
    let v := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
    |Q.W μ F L true ∅ ∅ T - ∑ j ∈ Finset.range (r+1),
      poolAverage pool j (Q.coefficient μ v F L T) / (j ! : ℝ)| ≤
      jointRemainderFactor Q.scalarRate r T.leafCount *
        Q.absoluteMomentSum μ v (fun w => |F w|) T pool r := by
  let S := prescribed T
  let M := FRSB.preservingMeasure μ S
  let Rnd := FRSB.preservingRound S
  let ν := parisiFreeMeasure μ Q.floor
  let v (j : ℕ) := CompactWeights.ofFree Q.floor (ν.map (Rnd j))
  let v₀ := CompactWeights.ofFree Q.floor ν
  let H w := |F w|
  have hH (w : O → Configuration n) : |H w| ≤ C := by
    unfold H
    rw [abs_abs]
    exact hF w
  let W (j : ℕ) := Q.W (M j) F L true ∅ ∅ T
  let W₀ := Q.W μ F L true ∅ ∅ T
  let coef (j : ℕ) := Q.coefficient (M j) (v j) F L T
  let coef₀ := Q.coefficient μ v₀ F L T
  let Jt (j : ℕ) := Q.absoluteMomentSum (M j) (v j) H T pool r
  let J₀ := Q.absoluteMomentSum μ v₀ H T pool r
  let Bnd := jointRemainderFactor Q.scalarRate r T.leafCount
  have hfinite : ∀ᶠ j in atTop, |W j - ∑ i ∈ Finset.range (r+1), poolAverage pool i (coef j) / (i ! : ℝ)| ≤
      Bnd*Jt j := by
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
    have hLeaf : leaves P.rootIndex B.expand = T.leafCount :=
      (GridTree.leaves_compact G.clock B).trans (congrArg CompactTree.leafCount hB)
    let Df := P.finiteMarkedNormalized F L Q.n_pos Q.alpha_pos.ne' B.expand hBv
    have hX : Df.W true ∅ ∅ B.expand 1 = W j := by
      exact (Q.grid_W G rfl F L true (Finset.empty_subset _) B hBv).trans
        (congrArg (Q.W (M j) F L true ∅ ∅) hB)
    have hCoef (A : Labels) : Df.K.apply A B.expand
        (fun t => cumulant (Df.m t) A * Df.W false A ∅ t 1) = coef j A := by
      exact (Q.grid_coefficient G rfl F L A B hBv).trans
        (congrArg (fun t => Q.coefficient (M j) (v j) F L t A) hB)
    have hJ (A : Labels) :
        variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags (marks (O := O)) A) B.expand
            (P.normalizedPower H A (fun _ => 1)) =
          Q.jointWeight (M j) (v j) H A (fun _ => 1) T :=
      (Q.grid_jointWeight G rfl H A (fun _ => 1) B hBv).trans
        (congrArg (Q.jointWeight (M j) (v j) H A (fun _ => 1)) hB)
    have h := P.finiteAbsoluteExpansion F L hL Q.n_pos Q.alpha_pos.ne' B.expand hBv hBl pool r hr
    change |Df.W true ∅ ∅ B.expand 1 - ∑ i ∈ Finset.range (r+1),
      poolAverage pool i (fun A => Df.K.apply A B.expand (fun t => cumulant (Df.m t) A * Df.W false A ∅ t 1)) / (i ! : ℝ)| ≤
      jointRemainderFactor Q.scalarRate r (leaves P.rootIndex B.expand) *
        (∑ A ∈ pool.powersetCard (r+1), variationSum P.mass P.rootIndex (P.mass P.rootIndex)
            (tags (marks (O := O)) A) B.expand (P.normalizedPower H A (fun _ => 1))) at h
    rw [hX,hLeaf] at h
    simp_rw [hCoef,hJ] at h
    exact h
  have hM : Tendsto M atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  have hW : Tendsto W atTop (𝓝 W₀) := Q.W_tendsto hM F L true ∅ ∅ T
  have hc (A : Labels) : Tendsto (fun j => coef j A) atTop (𝓝 (coef₀ A)) :=
    Q.coefficient_tendsto hM hν Rnd (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
      F L hC le_rfl hF hL T A
  have hcSum : Tendsto (fun j => ∑ i ∈ Finset.range (r+1), poolAverage pool i (coef j) / (i ! : ℝ)) atTop
      (𝓝 (∑ i ∈ Finset.range (r+1), poolAverage pool i coef₀ / (i ! : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    unfold poolAverage
    exact ((tendsto_finsetSum _ (fun A _ => hc A)).const_mul _).div_const _
  have hJ : Tendsto Jt atTop (𝓝 J₀) := by
    unfold Jt J₀
    apply tendsto_finsetSum
    intro A _
    exact Q.jointWeight_tendsto hM hν Rnd (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
      H hC hH A (fun _ => 1) T
  have hBound := hJ.const_mul Bnd
  exact le_of_tendsto_of_tendsto (hW.sub hcSum).abs hBound hfinite

end
end SKSharp.Heat.CompactRow
