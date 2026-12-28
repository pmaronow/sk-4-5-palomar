module
public import HeatRankGrid
public import HeatIntegratedThermal

@[expose] public section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

abbrev rankedMass (μ : Paper.ParisiMeasure) (v : CompactWeights) (c : ClockLevel → ℝ) (T : CompactTree (Name O)) :=
  Q.rankedVariation μ v (fun _ => 1) (Finset.range 2) (fun _ _ => 0) c T

abbrev rankedFourth (μ : Paper.ParisiMeasure) (v : CompactWeights) (H : (O → Configuration n) → ℝ)
    (c : ClockLevel → ℝ) (T : CompactTree (Name O)) :=
  Q.rankedVariation μ v H (Finset.range 2) (fun i => singlePower i 4) (fun q => (c q)⁻¹) T

private theorem norm_rankInv_le_one {c : ClockLevel → ℝ} (hc : ∀ q,1≤c q) (q : ClockLevel) :
    ‖(c q)⁻¹‖≤1 := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hc q)))]
  exact inv_le_one_of_one_le₀ (hc q)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem rankYoungCompactExpansion (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (H R : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hH₀ : ∀ w, 0≤H w) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hH : ∀ w, |H w|≤C) (hR : ∀ w, |R w|≤D) (hL : ∀ w, |L w|≤1)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    {c : ClockLevel → ℝ} (hc : Continuous c) (hc₀ : ∀ q,1≤c q) {K : ℝ} (hK : 0≤K) (hcK : ∀ q,‖c q‖≤K)
    {u : ℝ} (hu : 0<u) :
    let v := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
    Q.firstOrderError μ v (fun w => H w*R w) L T ≤ jointRemainderFactor Q.scalarRate 1 T.leafCount*
      ((u/2)*(Q.rankedMass μ v c T*Q.originalThermal μ H R T)+(1/(2*u))*Q.rankedFourth μ v H c T) := by
  let S := prescribed T
  let M := FRSB.preservingMeasure μ S
  let Rnd := FRSB.preservingRound S
  let ν := parisiFreeMeasure μ Q.floor
  let v (j : ℕ) := CompactWeights.ofFree Q.floor (ν.map (Rnd j))
  let v₀ := CompactWeights.ofFree Q.floor ν
  let F := fun w => H w*R w
  let W (j : ℕ) := Q.W (M j) F L true ∅ ∅ T
  let W₀ := Q.W μ F L true ∅ ∅ T
  let coef (j : ℕ) := Q.coefficient (M j) (v j) F L T
  let coef₀ := Q.coefficient μ v₀ F L T
  let U (j : ℕ) := Q.originalThermal (M j) H R T
  let U₀ := Q.originalThermal μ H R T
  let Pm (j : ℕ) := Q.rankedMass (M j) (v j) c T
  let Pm₀ := Q.rankedMass μ v₀ c T
  let Pj (j : ℕ) := Q.rankedFourth (M j) (v j) H c T
  let Pj₀ := Q.rankedFourth μ v₀ H c T
  let Bnd := jointRemainderFactor Q.scalarRate 1 T.leafCount
  let A := Finset.range 2
  have hfinite : ∀ᶠ j in atTop, |W j-∑ i ∈ Finset.range 2,poolAverage A i (coef j)/(i !:ℝ)|≤
      Bnd*((u/2)*(Pm j*U j)+(1/(2*u))*Pj j) := by
    apply Eventually.of_forall
    intro j
    let G := Q.priceGrid μ hμ hν T j
    let B := Q.priceGridTree μ hμ hν T ho j
    let P := Q.schedule G
    let cG (i : ℕ) (U : P.MarkTree O) := c (G.clock (P.markHeight U i))
    have hcG (i : ℕ) (U : P.MarkTree O) : 0<cG i U := zero_lt_one.trans_le (hc₀ _)
    have hB : B.compact G.clock=T := Q.priceGridTree_compact μ hμ hν T ho j
    have hBv : valid P.rootIndex ∅ B.expand := by
      unfold valid
      rw [← GridTree.labels_compact G.clock B,hB,hT]
    have hBl : Live P.rootIndex B.expand := (GridTree.live_compact G.clock B).mpr (by rwa [hB])
    have hLeaf : leaves P.rootIndex B.expand=T.leafCount :=
      (GridTree.leaves_compact G.clock B).trans (congrArg CompactTree.leafCount hB)
    let Df := P.finiteMarkedNormalized F L Q.n_pos Q.alpha_pos.ne' B.expand hBv
    have hX : Df.W true ∅ ∅ B.expand 1 = W j :=
      (Q.grid_W G rfl F L true (Finset.empty_subset _) B hBv).trans
        (congrArg (Q.W (M j) F L true ∅ ∅) hB)
    have hU : P.originalSquare (base := B.expand) H R = U j :=
      (Q.grid_W G rfl (fun w => H w*(R w)^2) (fun _ => 1) false (Finset.empty_subset _) B hBv).trans
        (congrArg (Q.originalThermal (M j) H R) hB)
    have hCoef (V : Labels) : Df.K.apply V B.expand
        (fun t => cumulant (Df.m t) V * Df.W false V ∅ t 1) = coef j V :=
      (Q.grid_coefficient G rfl F L V B hBv).trans
        (congrArg (fun t => Q.coefficient (M j) (v j) F L t V) hB)
    have hm' : P.rankVariation A B.expand (P.rankMassTest cG A)=Pm j :=
      (Q.grid_rankedMass G rfl A c B hBv).trans (congrArg (Q.rankedMass (M j) (v j) c) hB)
    have hj' : P.rankVariation A B.expand (P.rankFourthTest cG H A)=Pj j :=
      (Q.grid_rankedVariation G rfl H A (fun i => singlePower i 4) (fun q => (c q)⁻¹) B hBv).trans
        (congrArg (Q.rankedFourth (M j) (v j) H c) hB)
    have h := P.finiteRankYoungExpansion H R hH₀ L hL Q.n_pos Q.alpha_pos.ne' B.expand hBv hBl cG hcG hu
    change |Df.W true ∅ ∅ B.expand 1-∑ i ∈ Finset.range 2,
      poolAverage A i (fun V => Df.K.apply V B.expand (fun t => cumulant (Df.m t) V*Df.W false V ∅ t 1))/(i !:ℝ)|≤
      jointRemainderFactor Q.scalarRate 1 (leaves P.rootIndex B.expand)*
        ((u/2)*(P.rankVariation A B.expand (P.rankMassTest cG A)*P.originalSquare (base := B.expand) H R)+
          (1/(2*u))*P.rankVariation A B.expand (P.rankFourthTest cG H A)) at h
    rw [hX,hLeaf,hU,hm',hj'] at h
    simp_rw [hCoef] at h
    exact h
  have hM : Tendsto M atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  have hW : Tendsto W atTop (𝓝 W₀) := Q.W_tendsto hM F L true ∅ ∅ T
  have hF (w : O → Configuration n) : |F w|≤C*D := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hH w) (hR w) (abs_nonneg _) hC
  have hc' (V : Labels) : Tendsto (fun j => coef j V) atTop (𝓝 (coef₀ V)) :=
    Q.coefficient_tendsto hM hν Rnd (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
      F L (mul_nonneg hC hD) le_rfl hF hL T V
  have hcSum : Tendsto (fun j => ∑ i ∈ Finset.range 2,poolAverage A i (coef j)/(i !:ℝ)) atTop
      (𝓝 (∑ i ∈ Finset.range 2,poolAverage A i coef₀/(i !:ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    unfold poolAverage
    exact ((tendsto_finsetSum _ (fun A _ => hc' A)).const_mul _).div_const _
  have ht : Tendsto U atTop (𝓝 U₀) := Q.W_tendsto hM (fun w => H w*(R w)^2) (fun _ => 1) false ∅ ∅ T
  have hm' : Tendsto Pm atTop (𝓝 Pm₀) :=
    Q.rankedVariation_tendsto hM hν Rnd (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
      hc hK hcK (fun _ => 1) zero_le_one (fun _ => abs_one.le) A (fun _ _ => 0) T
  have hcInv : Continuous (fun q => (c q)⁻¹) := hc.inv₀ fun q => (zero_lt_one.trans_le (hc₀ q)).ne'
  have hj' : Tendsto Pj atTop (𝓝 Pj₀) :=
    Q.rankedVariation_tendsto hM hν Rnd (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
      hcInv zero_le_one (norm_rankInv_le_one hc₀) H hC hH A (fun i => singlePower i 4) T
  have hBound := (((hm'.mul ht).const_mul (u/2)).add (hj'.const_mul (1/(2*u)))).const_mul Bnd
  exact le_of_tendsto_of_tendsto (hW.sub hcSum).abs hBound hfinite

end
end SKSharp.Heat.CompactRow
