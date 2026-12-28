module
public import HeatWeightDom

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type}

variable [Fintype O] {ι : Type} [Fintype ι]

theorem jointWeight_dom (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (H : (O → Configuration n) → ℝ)
    (F : ι → (O → Configuration n) → ℝ) (c : ι → ℝ)
    (hH : ∀ w, 0≤H w) (h : ∀ w, H w ≤ ∑ i, c i * F i w)
    (A : Labels) (e : ℕ → ℕ) (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val)
    (ho : T.orderedForks) (hLive : T.occupied) :
    let v := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
    Q.jointWeight μ v H A e T ≤ ∑ i, c i * Q.jointWeight μ v (F i) A e T := by
  let S := prescribed T
  let profiles := FRSB.preservingMeasure μ S
  let v j := CompactWeights.ofFree Q.floor ((parisiFreeMeasure μ Q.floor).map (FRSB.preservingRound S j))
  let v₀ := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
  have hlim (U : (O → Configuration n) → ℝ) :
      Tendsto (fun j => Q.jointWeight (profiles j) (v j) U A e T) atTop (𝓝 (Q.jointWeight μ v₀ U A e T)) := by
    obtain ⟨B,hB,hU⟩ := Sites.finite_bound U
    exact Q.jointWeight_tendsto (FRSB.tendsto_preservingMeasure μ S) hν (FRSB.preservingRound S)
      (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S) U hB hU A e T
  refine le_of_tendsto_of_tendsto (hlim H)
    (tendsto_finsetSum _ (fun i _ => (hlim (F i)).const_mul (c i))) (.of_forall fun j => ?_)
  let G := Q.priceGrid μ hμ hν T j
  let B := Q.priceGridTree μ hμ hν T ho j
  let P := Q.schedule G
  have hB : B.compact G.clock = T := Q.priceGridTree_compact μ hμ hν T ho j
  have hBv : valid P.rootIndex ∅ B.expand := by
    unfold valid
    rw [← GridTree.labels_compact G.clock B,hB,hT]
  have hBl : Live P.rootIndex B.expand := (GridTree.live_compact G.clock B).mpr (by rwa [hB])
  have he (U : (O → Configuration n) → ℝ) :
      variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) B.expand
        (P.normalizedPower U A e) = Q.jointWeight (profiles j) (v j) U A e T :=
    (Q.grid_jointWeight G rfl U A e B hBv).trans
      (congrArg (Q.jointWeight (profiles j) (v j) U A e) hB)
  have hh := P.variation_dom H F c hH h A e B.expand hBl
  dsimp only at hh
  simp_rw [he] at hh
  exact hh

end
end SKSharp.Heat.CompactRow
