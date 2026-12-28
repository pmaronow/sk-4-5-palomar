module
public import HeatRankTaylor
public import HeatDummyVariation
public import HeatPhysicalPrice

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames Signed Cavity
open SKSharp.Heat.CompactRow

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

theorem markHeight_ranked_prune {A : Labels} {i : ℕ} (hi : i∈A)
    {B U : P.MarkTree O} (hB : valid P.rootIndex {i} B) (hU : valid P.rootIndex A U)
    (hp : prune (fun x => x∈active (O := O) {i}) P.rootIndex U =
      prune (fun x => x∈active (O := O) {i}) P.rootIndex B) :
    P.markHeight U i=P.markHeight B i := by
  let M := active (O := O) {i}
  have h : M⊆active A := active_mono (Finset.singleton_subset_iff.mpr hi)
  have hx : mark (O := O) i false∈M := (active_mark {i} i false).mpr (Finset.mem_singleton_self i)
  have hy : mark (O := O) i true∈M := (active_mark {i} i true).mpr (Finset.mem_singleton_self i)
  exact pairHeight_invariant_prune (fun x => x∈M) hx hy hp (count_valid hU (h hx)) (count_valid hU (h hy))
    (count_valid hB hx) (count_valid hB hy)

set_option backward.isDefEq.respectTransparency false in
theorem variation_ranked_single_retain (H : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    (c : ℕ → ℝ) (hc : ∀ q,0≤c q)
    {A : Labels} {i : ℕ} (hi : i∈A) (m : ℕ) (T : P.MarkTree O) (hT : valid P.rootIndex ∅ T)
    (hLive : Live P.rootIndex T) {R : ℝ}
    (hR : 2*(leaves P.rootIndex T+((tags (marks (O := O)) A).length:ℝ))≤R) :
    variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) T
      (fun U => c (P.markHeight U i)*P.normalizedPower H A (singlePower i m) U) ≤
    R^(tags (marks (O := O)) (A.erase i)).length *
      variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks {i}) T
        (fun U => c (P.markHeight U i)*P.normalizedPower H {i} (singlePower i m) U) := by
  let l := tags (marks (O := O)) {i}
  let d := tags (marks (O := O)) (A.erase i)
  let L := variationSum P.mass P.rootIndex (P.mass P.rootIndex) l T
  let S (B : P.MarkTree O) := variationSum P.mass P.rootIndex (P.mass P.rootIndex) d B
  let F (U : P.MarkTree O) := c (P.markHeight U i)*P.normalizedPower H A (singlePower i m) U
  let F₀ (U : P.MarkTree O) := c (P.markHeight U i)*P.normalizedPower H {i} (singlePower i m) U
  have hp : (tags (marks (O := O)) A).Perm (l++d) := tags_erase_perm hi
  rw [variation_perm hp,variation_append]
  change L (fun B => S B F) ≤ R^d.length * L F₀
  rw [← (finite_variationSum ..).mul]
  refine (P.signedGrid.nonneg l hLive).mono (finite_variationSum ..)
    (supported_turn _ _ (many_supported P.mass P.rootIndex (P.mass P.rootIndex) l T)) fun B hB => ?_
  have hBv : valid P.rootIndex {i} B := reach_valid hT hB
  have hBl := hB.live hLive
  have he : S B F = S B (fun _ => F₀ B * 1) := by
    apply supported_turn _ _ (many_supported P.mass P.rootIndex (P.mass P.rootIndex) d B)
    intro U hU
    rw [mul_one]
    have hu : valid P.rootIndex A U := by
      unfold valid
      rw [reach_labels hU,reach_labels hB,← add_assoc,add_comm (↑d : Multiset (Name O)),Multiset.coe_add,← Multiset.coe_eq_coe.mpr hp,hT]
      exact tags_labels A
    have hKeep := hU.forget _ (fun x hx => tags_erase_avoid A i hx)
    have hHeight := P.markHeight_ranked_prune hi hBv hu hKeep
    unfold F F₀
    rw [hHeight,P.normalizedPower_single_prune H hi m hBv hu hKeep]
  have hs : 2 * (leaves P.rootIndex B+(d.length:ℝ)) ≤ R := by
    have hsize : (leaves P.rootIndex B : ℝ) ≤ (leaves P.rootIndex T:ℝ)+(l.length:ℝ) := by exact_mod_cast hB.leaves_le
    have hl := hp.length_eq
    rw [List.length_append] at hl
    rw [hl,Nat.cast_add] at hR
    linarith
  rw [he]
  unfold S
  rw [(finite_variationSum ..).mul,mul_comm (F₀ B)]
  exact mul_le_mul_of_nonneg_right (P.signedGrid.mass d hBl hs) (mul_nonneg (hc _) (P.normalizedPower_nonneg H hH _ _ B))

theorem rankedFourth_finite_le (H : (O → Configuration n) → ℝ) (hH : ∀ w,0≤H w) (c : ℕ → ℝ)
    (hc : ∀ q,0≤c q) (T : P.MarkTree O) (hT : valid P.rootIndex ∅ T) (hLive : Live P.rootIndex T)
    (hSize : leaves P.rootIndex T≤6) :
    let A := Finset.range 2
    P.rankVariation A T (fun U => ∑ i ∈ A,c (P.markHeight U i)*P.normalizedPower H A (singlePower i 4) U) ≤
      400*∑ i ∈ A,P.rankVariation {i} T (fun U =>
        ∑ j ∈ ({i}:Labels),c (P.markHeight U j)*P.normalizedPower H {i} (singlePower j 4) U) := by
  intro A
  have hS : FiniteSum (P.rankVariation A T) := finite_variationSum ..
  rw [hS.sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hR : 2*(leaves P.rootIndex T+((tags (marks (O := O)) A).length:ℝ))≤20 := by
    have h : (leaves P.rootIndex T:ℝ)≤6 := by exact_mod_cast hSize
    rw [tags_card,show A.card=2 from Finset.card_range 2]
    norm_num
    linarith only [h]
  have hh := P.variation_ranked_single_retain H hH c hc hi 4 T hT hLive hR
  have hc' : (tags (marks (O := O)) (A.erase i)).length=2 := by
    rw [tags_card,Finset.card_erase_of_mem hi,show A.card=2 from Finset.card_range 2]
  rw [hc'] at hh
  simp only [Finset.sum_singleton]
  exact hh.trans_eq (by norm_num)

end
end SKSharp.Heat.SKRow.Schedule
