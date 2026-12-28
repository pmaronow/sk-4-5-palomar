module
public import HeatCompactExpansion
public import HeatChargeTransport

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology BigOperators Classical Nat

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

def FinitePrice (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (base : P.MarkTree O) (r : ℕ) (f : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ A : Labels, A.card = r+1 → ∀ t, Reach P.rootIndex (tags marks A) base t →
    ∀ b U, U ⊆ A → ∀ x ∈ I,
      |(P.normalizer (O := O) 1)⁻¹*P.W F L b A U t x| ≤
        B*(charge f P.rootIndex t + gridIntegral P.mass f P.rootIndex (P.mass P.rootIndex))

end SKRow.Schedule

namespace CompactRow

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

abbrev prescribed (T : CompactTree (Name O)) : Finset ClockLevel := insert 0 (insert 1 T.forkNodes)

def priceGrid (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (T : CompactTree (Name O)) (j : ℕ) : GridLaw :=
  GridLaw.preserving μ Q.floor Q.floor_range hμ (hν 0) (hν 1) (prescribed T) (by simp) (by simp) j

omit [Fintype O] in
theorem priceGridTree_exists (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (T : CompactTree (Name O)) (ho : T.orderedForks) (j : ℕ) :
    ∃ B : GridTree (Name O) ((Q.priceGrid μ hμ hν T j).steps+2),
      B.compact (Q.priceGrid μ hμ hν T j).clock = T := by
  let G := Q.priceGrid μ hμ hν T j
  have hS : T.forkNodes ⊆ G.nodes := by
    intro q hq
    exact GridLaw.mem_preservingNodes (prescribed T) (by simp) (by simp) j (by simp [prescribed,hq])
  obtain ⟨B,hB⟩ := CompactTree.GridNodes.embed_root G.toGridNodes T hS ho
  refine ⟨cast (congrArg (GridTree (Name O)) G.steps_add_two.symm) B,?_⟩
  exact (GridTree.compact_cast G.clock G.steps_add_two.symm B).trans hB

def priceGridTree (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (T : CompactTree (Name O)) (ho : T.orderedForks) (j : ℕ) :
    GridTree (Name O) ((Q.priceGrid μ hμ hν T j).steps+2) :=
  Classical.choose (Q.priceGridTree_exists μ hμ hν T ho j)

omit [Fintype O] in
theorem priceGridTree_compact (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (T : CompactTree (Name O)) (ho : T.orderedForks) (j : ℕ) :
    (Q.priceGridTree μ hμ hν T ho j).compact (Q.priceGrid μ hμ hν T j).clock = T :=
  Classical.choose_spec (Q.priceGridTree_exists μ hμ hν T ho j)

def weightedRemainder (r ℓ : ℕ) (B H : ℝ) : ℝ :=
  (r+2:ℝ) * ((2^((r+2)^2)*B) * (3*((ℓ:ℝ)+2*(r+1:ℝ)))^(2*(r+1)) * H)

theorem weightedCompactExpansion (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ 1)
    (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (pool : Labels) (r : ℕ) (hr : r+1 ≤ pool.card)
    (f : ℕ → ClockLevel → ℝ) (fLim : ClockLevel → ℝ) {B C₀ : ℝ} (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hf : ∀ j, Measurable (f j)) (hf₀ : ∀ j q, 0 ≤ f j q) (hfb : ∀ j q, ‖f j q‖ ≤ C₀)
    (hfix : ∀ q, Tendsto (fun j => f j q) atTop (𝓝 (fLim q)))
    (hround : ∀ q, Tendsto (fun j => f j (FRSB.preservingRound (prescribed T) j q)) atTop (𝓝 (fLim q)))
    (hPrice : ∀ᶠ j in atTop,
      let G := Q.priceGrid μ hμ hν T j
      let A := Q.priceGridTree μ hμ hν T ho j
      (Q.schedule G).FinitePrice F L A.expand r (fun k => f j (G.clock (k+1))) B) :
    |Q.W μ F L true ∅ ∅ T - ∑ j ∈ Finset.range (r+1),
      poolAverage pool j (Q.coefficient μ (.ofFree Q.floor (parisiFreeMeasure μ Q.floor)) F L T) / (j ! : ℝ)| ≤
      weightedRemainder r T.leafCount B (T.charge fLim + ∫ q, fLim q ∂parisiFreeMeasure μ Q.floor) := by
  let S := prescribed T
  let ν := parisiFreeMeasure μ Q.floor
  let R := FRSB.preservingRound S
  let profiles := FRSB.preservingMeasure μ S
  let weight j := CompactWeights.ofFree Q.floor (ν.map (R j))
  let W := Q.W μ F L true ∅ ∅ T
  let Wj j := Q.W (profiles j) F L true ∅ ∅ T
  let coef := Q.coefficient μ (.ofFree Q.floor ν) F L T
  let coefj j := Q.coefficient (profiles j) (weight j) F L T
  let bound j := weightedRemainder r T.leafCount B (T.charge (f j) + ∫ q in Ioc 0 1, f j q ∂ν.map (R j))
  have hfin : ∀ᶠ j in atTop, |Wj j - ∑ i ∈ Finset.range (r+1),
      poolAverage pool i (coefj j) / (i ! : ℝ)| ≤ bound j := by
    filter_upwards [hPrice] with j hp
    let Gj := Q.priceGrid μ hμ hν T j
    let A := Q.priceGridTree μ hμ hν T ho j
    let P := Q.schedule Gj
    let fj := fun k => f j (Gj.clock (k+1))
    have hT' : A.compact Gj.clock = T := Q.priceGridTree_compact μ hμ hν T ho j
    have hA : valid P.rootIndex ∅ A.expand := by
      unfold valid
      rw [← GridTree.labels_compact Gj.clock A,hT',hT]
    have hDLive : Live P.rootIndex A.expand := (GridTree.live_compact Gj.clock A).mpr (by rwa [hT'])
    have hLeaf : leaves P.rootIndex A.expand = T.leafCount :=
      (GridTree.leaves_compact Gj.clock A).trans (congrArg CompactTree.leafCount hT')
    let D := P.finiteMarkedNormalized F L Q.n_pos Q.alpha_pos.ne' A.expand hA
    let R₀ : ℝ := 3*((T.leafCount:ℝ)+2*(r+1:ℝ))
    have hK : D.K = Cavity.Kernel.ofChoices P.mass P.rootIndex (P.mass P.rootIndex) (marks (O := O)) := rfl
    have hRad : 3*((leaves P.rootIndex D.base:ℝ)+2*(r+1:ℝ)) ≤ R₀ := by
      change 3*((leaves P.rootIndex A.expand:ℝ)+2*(r+1:ℝ)) ≤ R₀
      rw [hLeaf]
    have hm : ∀ V : Labels, V.card=r+1 → ∀ t, Reach P.rootIndex (tags marks V) D.base t →
        ∀ b U, U ⊆ V → |D.m t b U| ≤ 1 := by
      intro V _ t ht b U hU
      exact P.abs_scalarMoment_bound L le_rfl hL b (reach_valid hA ht)
    have hPrice' : ∀ V : Labels, V.card=r+1 → ∀ t, Reach P.rootIndex (tags marks V) D.base t →
       ∀ b U, U ⊆ V → ∀ x ∈ I, |D.W b V U t x| ≤
         B*(charge fj P.rootIndex t + gridIntegral P.mass fj P.rootIndex (P.mass P.rootIndex)) := hp
    have h := D.grid_expansion P.signedGrid hDLive (fun _ => rfl) hK pool r hr hRad hB fj
      (fun k => hf₀ j _) hm hPrice'
    have hW : D.W true ∅ ∅ A.expand 1 = Wj j := by
      exact (Q.grid_W Gj rfl F L true (Finset.empty_subset _) A hA).trans
        (congrArg (Q.W (profiles j) F L true ∅ ∅) hT')
    have hCoef (V : Labels) : D.K.apply V A.expand
        (fun t => cumulant (D.m t) V * D.W false V ∅ t 1) = coefj j V := by
      exact (Q.grid_coefficient Gj rfl F L V A hA).trans
        (congrArg (fun t => Q.coefficient (profiles j) (weight j) F L t V) hT')
    have hch : charge fj P.rootIndex D.base = T.charge (f j) :=
      (GridTree.charge_compact Gj.clock (f j) A).trans (congrArg (CompactTree.charge (f j)) hT')
    have hmass : P.mass = Gj.mass := funext (Gj.rowSchedule_mass _ _ _ _ _ _ _ _ _)
    have hInt : gridIntegral P.mass fj P.rootIndex (P.mass P.rootIndex) =
        ∫ p in Ioc 0 1, f j p ∂ν.map (R j) := by
      rw [hmass]
      change gridIntegral Gj.mass fj (Gj.steps+2) (Gj.mass (Gj.steps+2)) = _
      rw [Gj.steps_add_two]
      exact Gj.compactGrid.gridIntegral_root (f j)
    change |D.W true ∅ ∅ A.expand 1 - ∑ i ∈ Finset.range (r+1),
      poolAverage pool i (fun V => D.K.apply V A.expand (fun u => cumulant (D.m u) V * D.W false V ∅ u 1)) / (i ! : ℝ)| ≤ _ at h
    rw [hW,hch,hInt] at h
    simp_rw [hCoef] at h
    simpa only [bound,weightedRemainder,R₀,mul_assoc] using h
  have hμj : Tendsto profiles atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  have hW := Q.W_tendsto hμj F L true ∅ ∅ T
  have hCoef (A : Labels) : Tendsto (fun j => coefj j A) atTop (𝓝 (coef A)) :=
    Q.coefficient_tendsto hμj hν R (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
      F L hC le_rfl hF hL T A
  have hsum : Tendsto (fun j => ∑ i ∈ Finset.range (r+1), poolAverage pool i (coefj j) / (i ! : ℝ)) atTop
      (𝓝 (∑ i ∈ Finset.range (r+1), poolAverage pool i coef / (i ! : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    unfold poolAverage
    exact ((tendsto_finsetSum _ (fun A _ => hCoef A)).const_mul _).div_const _
  have hfree := tendsto_integral_map_free hν R (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
    f fLim hf C₀ hC₀ hfb hround
  have hBound : Tendsto bound atTop (𝓝 (weightedRemainder r T.leafCount B (T.charge fLim+∫ q, fLim q∂ν))) := by
    unfold bound weightedRemainder
    exact (((CompactTree.charge_tendsto hfix T).add hfree).const_mul _).const_mul _
  change |W - ∑ i ∈ Finset.range (r+1), poolAverage pool i coef / (i ! : ℝ)| ≤
    weightedRemainder r T.leafCount B (T.charge fLim + ∫ q, fLim q∂ν)
  exact le_of_tendsto_of_tendsto ((show Tendsto Wj atTop (𝓝 W) from hW).sub hsum).abs hBound hfin

end CompactRow
end
end SKSharp.Heat
