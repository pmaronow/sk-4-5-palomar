module
public import HeatJointVariation

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

def singlePower (i m : ℕ) (j : ℕ) : ℕ := if j=i then m else 0

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

theorem powerTest_single (H : (O → Configuration n) → ℝ) {A : Labels} {i : ℕ} (hi : i∈A) (m : ℕ)
    (B : P.MarkTree O) (a : Assignment (Configuration (n+1)) (active (O := O) A)) :
    P.powerTest H A (singlePower i m) B a = H (oldReadOn _ a) *
      |P.restPair B i (fun x => restConfiguration (readAssignment a x))|^m := by
  unfold powerTest
  congr 1
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [singlePower,hj])
    (fun h => (h hi).elim)]
  simp [singlePower]

theorem normalizedPower_squares_le (H : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    {A : Labels} (hA : A.Nonempty) (B : P.MarkTree O) :
    P.normalizedPower H A (fun _ => 2) B ≤
      ∑ i ∈ A, P.normalizedPower H A (singlePower i (2*A.card)) B := by
  let M : Finset (Name O) := active A
  let Z := P.normalizer (O := O) 1
  let F (a : Assignment (Configuration (n+1)) M) := P.powerTest H A (fun _ => 2) B a
  let G (i : ℕ) (a : Assignment (Configuration (n+1)) M) := P.powerTest H A (singlePower i (2*A.card)) B a
  have h (a : Assignment (Configuration (n+1)) M) : |F a| ≤ ∑ i ∈ A, G i a := by
    rw [abs_of_nonneg (P.powerTest_nonneg H hH A (fun _ => 2) B a)]
    have hSame (i : ℕ) (hi : i∈A) : G i a = H (oldReadOn _ a) *
        (|P.restPair B i (fun x => restConfiguration (readAssignment a x))|^2)^A.card := by
      unfold G
      rw [P.powerTest_single H hi, pow_mul]
    rw [Finset.sum_congr rfl hSame,← Finset.mul_sum]
    unfold powerTest
    exact mul_le_mul_of_nonneg_left (prod_le_sum_powers A hA (fun _ _ => pow_nonneg (abs_nonneg _) _)) (hH _)
  have h₁ := P.one_jointValue_abs_le h 1 B
  rw [P.jointValue_finsetSum,abs_of_nonneg (P.one_jointValue_nonneg (P.powerTest_nonneg H hH A _ B) 1 B)] at h₁
  unfold normalizedPower
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (Cascade.rootNormalizer_pos _ _).le)

theorem variation_squares_le (H : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    {A : Labels} (hA : A.Nonempty) (B : P.MarkTree O) (hLive : Live P.rootIndex B) :
    let l := tags (marks (O := O)) A
    let S := variationSum P.mass P.rootIndex (P.mass P.rootIndex) l B
    S (P.normalizedPower H A (fun _ => 2)) ≤ ∑ i ∈ A, S (P.normalizedPower H A (singlePower i (2*A.card))) := by
  let l := tags (marks (O := O)) A
  let S := variationSum P.mass P.rootIndex (P.mass P.rootIndex) l B
  have hFin : FiniteSum S := finite_variationSum ..
  have hPos : Positive S := P.signedGrid.nonneg l hLive
  have hSupp : Supported S (fun _ => True) := fun f g h => congrArg S (funext fun t => h t trivial)
  have h := hPos.mono hFin hSupp (fun t _ => P.normalizedPower_squares_le H hH hA t)
  rw [hFin.sum] at h
  exact h

end SKRow.Schedule

namespace CompactRow

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

theorem jointWeight_squares_le (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (H : (O → Configuration n) → ℝ)
    (hH : ∀ w, 0≤H w) {C : ℝ} (hC : 0≤C) (hH' : ∀ w, |H w|≤C)
    {A : Labels} (hA : A.Nonempty) (T : CompactTree (Name O)) (hT : T.labels = (active (O := O) ∅).val)
    (ho : T.orderedForks) (hLive : T.occupied) :
    let w := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
    Q.jointWeight μ w H A (fun _ => 2) T ≤ ∑ i ∈ A, Q.jointWeight μ w H A (singlePower i (2*A.card)) T := by
  let S := prescribed T
  let profiles := FRSB.preservingMeasure μ S
  let v j := CompactWeights.ofFree Q.floor ((parisiFreeMeasure μ Q.floor).map (FRSB.preservingRound S j))
  let v₀ := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
  have hlim (e : ℕ → ℕ) : Tendsto (fun j => Q.jointWeight (profiles j) (v j) H A e T) atTop
      (𝓝 (Q.jointWeight μ v₀ H A e T)) :=
    Q.jointWeight_tendsto (FRSB.tendsto_preservingMeasure μ S) hν (FRSB.preservingRound S)
      (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S) H hC hH' A e T
  refine le_of_tendsto_of_tendsto (hlim (fun _ => 2))
    (tendsto_finsetSum _ (fun i _ => hlim (singlePower i (2*A.card)))) (.of_forall fun j => ?_)
  let G := Q.priceGrid μ hμ hν T j
  let B := Q.priceGridTree μ hμ hν T ho j
  let P := Q.schedule G
  have hB : B.compact G.clock = T := Q.priceGridTree_compact μ hμ hν T ho j
  have hBv : valid P.rootIndex ∅ B.expand := by
    unfold valid
    rw [← GridTree.labels_compact G.clock B,hB,hT]
  have hBl : Live P.rootIndex B.expand := (GridTree.live_compact G.clock B).mpr (by rwa [hB])
  have h := P.variation_squares_le H hH hA B.expand hBl
  change variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) B.expand
      (P.normalizedPower H A (fun _ => 2)) ≤
    ∑ i ∈ A, variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) B.expand
      (P.normalizedPower H A (singlePower i (2*A.card))) at h
  have hG (e : ℕ → ℕ) : variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) B.expand
      (P.normalizedPower H A e) = Q.jointWeight (profiles j) (v j) H A e T :=
    (Q.grid_jointWeight G rfl H A e B hBv).trans (congrArg (Q.jointWeight (profiles j) (v j) H A e) hB)
  simp_rw [hG] at h
  exact h

end CompactRow
end
end SKSharp.Heat
