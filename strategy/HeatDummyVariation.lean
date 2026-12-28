module
public import HeatJointFourth
public import HeatOriginalMarginal

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open Signed MarkedNames Cavity QuantitativePaper QuantitativeFollowup SKRow.Schedule

namespace MarkedNames

theorem tags_erase_perm {O : Type} {A : Labels} {i : ℕ} (hi : i∈A) :
    (tags (marks (O := O)) A).Perm (tags marks {i} ++ tags marks (A.erase i)) := by
  have hp : A.toList.Perm (({i} : Labels).toList ++ (A.erase i).toList) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add,Finset.coe_toList,Finset.coe_toList,Finset.coe_toList]
    conv_lhs => rw [← Finset.insert_erase hi]
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase i A)]
    rfl
  simpa only [tags,List.flatMap_append] using hp.flatMap (fun a _ => List.Perm.refl (marks (O := O) a))

theorem tags_erase_avoid {O : Type} [Fintype O] (A : Labels) (i : ℕ) {x : Name O}
    (h : x∈tags marks (A.erase i)) : x∉active (O := O) {i} := by
  simp only [tags,List.mem_flatMap,marks,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain ⟨j,hj,rfl|rfl⟩ := h
  all_goals
    have hij := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
    simpa only [active_mark,Finset.mem_singleton] using hij

end MarkedNames

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

set_option backward.isDefEq.respectTransparency false in
theorem normalizedPower_single_prune (H : (O → Configuration n) → ℝ) {A : Labels} {i : ℕ} (hi : i∈A)
    (m : ℕ) {B U : P.MarkTree O} (hB : valid P.rootIndex {i} B) (hU : valid P.rootIndex A U)
    (hp : prune (fun x => x∈active (O := O) {i}) P.rootIndex U =
      prune (fun x => x∈active (O := O) {i}) P.rootIndex B) :
    P.normalizedPower H A (singlePower i m) U = P.normalizedPower H {i} (singlePower i m) B := by
  let M := active (O := O) {i}
  let MM := active (O := O) A
  let h : M ⊆ MM := active_mono (Finset.singleton_subset_iff.mpr hi)
  let F := P.powerTest H {i} (singlePower i m) B
  have hx : mark (O := O) i false∈M := (active_mark {i} i false).mpr (Finset.mem_singleton_self i)
  have hy : mark (O := O) i true∈M := (active_mark {i} i true).mpr (Finset.mem_singleton_self i)
  have hg := pairHeight_invariant_prune (fun x => x∈M) hx hy hp (count_valid hU (h hx)) (count_valid hU (h hy))
    (count_valid hB hx) (count_valid hB hy)
  have he : P.powerTest H A (singlePower i m) U = fun a => F (restrictAssignment h a) := by
    funext a
    unfold F
    rw [P.powerTest_single H hi,P.powerTest_single H (Finset.mem_singleton_self i)]
    have hOld : oldReadOn M (restrictAssignment h a) = oldReadOn MM a := by
      funext x
      unfold oldReadOn
      rw [read_restrict h a (active_original {i} x)]
    rw [hOld]
    unfold restPair markHeight
    rw [hg]
    dsimp only
    rw [read_restrict h a hx,read_restrict h a hy]
  unfold normalizedPower
  rw [he,P.jointValue_restrict h F U (fun _ hx' => count_valid hU hx'),P.jointValue_one_prune F 1 hp]

set_option backward.isDefEq.respectTransparency false in
theorem variation_single_retain (H : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    {A : Labels} {i : ℕ} (hi : i∈A) (m : ℕ) (T : P.MarkTree O) (hT : valid P.rootIndex ∅ T)
    (hLive : Live P.rootIndex T) {R : ℝ}
    (hR : 2*(leaves P.rootIndex T+((tags (marks (O := O)) A).length:ℝ))≤R) :
    variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) T
      (P.normalizedPower H A (singlePower i m)) ≤
    R^(tags (marks (O := O)) (A.erase i)).length *
      variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks {i}) T
        (P.normalizedPower H {i} (singlePower i m)) := by
  let l := tags (marks (O := O)) {i}
  let d := tags (marks (O := O)) (A.erase i)
  let L := variationSum P.mass P.rootIndex (P.mass P.rootIndex) l T
  let S (B : P.MarkTree O) := variationSum P.mass P.rootIndex (P.mass P.rootIndex) d B
  let F := P.normalizedPower H A (singlePower i m)
  let F₀ := P.normalizedPower H {i} (singlePower i m)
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
    exact P.normalizedPower_single_prune H hi m hBv hu (hU.forget _ (fun x hx => tags_erase_avoid A i hx))
  have hs : 2 * (leaves P.rootIndex B+(d.length:ℝ)) ≤ R := by
    have hsize : (leaves P.rootIndex B : ℝ) ≤ (leaves P.rootIndex T:ℝ)+(l.length:ℝ) := by exact_mod_cast hB.leaves_le
    have hl := hp.length_eq
    rw [List.length_append] at hl
    rw [hl,Nat.cast_add] at hR
    linarith
  rw [he]
  unfold S
  rw [(finite_variationSum ..).mul,mul_comm (F₀ B)]
  exact mul_le_mul_of_nonneg_right (P.signedGrid.mass d hBl hs) (P.normalizedPower_nonneg H hH _ _ B)

end SKRow.Schedule

namespace CompactRow

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

theorem jointWeight_single_retain (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (H : (O → Configuration n) → ℝ)
    (hH : ∀ w, 0≤H w) {C : ℝ} (hC : 0≤C) (hH' : ∀ w, |H w|≤C)
    {A : Labels} {i : ℕ} (hi : i∈A) (m : ℕ) (T : CompactTree (Name O))
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    {R : ℝ} (hR : 2*(T.leafCount+((tags (marks (O := O)) A).length:ℝ))≤R) :
    let v := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
    Q.jointWeight μ v H A (singlePower i m) T ≤ R^(tags (marks (O := O)) (A.erase i)).length *
      Q.jointWeight μ v H {i} (singlePower i m) T := by
  let S := prescribed T
  let profiles := FRSB.preservingMeasure μ S
  let v j := CompactWeights.ofFree Q.floor ((parisiFreeMeasure μ Q.floor).map (FRSB.preservingRound S j))
  let v₀ := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
  have hlim (B : Labels) : Tendsto (fun j => Q.jointWeight (profiles j) (v j) H B (singlePower i m) T) atTop
      (𝓝 (Q.jointWeight μ v₀ H B (singlePower i m) T)) :=
    Q.jointWeight_tendsto (FRSB.tendsto_preservingMeasure μ S) hν (FRSB.preservingRound S)
      (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S) H hC hH' B _ T
  refine le_of_tendsto_of_tendsto (hlim A)
    ((hlim {i}).const_mul (R^(tags (marks (O := O)) (A.erase i)).length)) (.of_forall fun j => ?_)
  let G := Q.priceGrid μ hμ hν T j
  let B := Q.priceGridTree μ hμ hν T ho j
  let P := Q.schedule G
  have hB : B.compact G.clock = T := Q.priceGridTree_compact μ hμ hν T ho j
  have hBv : valid P.rootIndex ∅ B.expand := by
    unfold valid
    rw [← GridTree.labels_compact G.clock B,hB,hT]
  have hBl : Live P.rootIndex B.expand := (GridTree.live_compact G.clock B).mpr (by rwa [hB])
  have hsize : leaves P.rootIndex B.expand = T.leafCount := (GridTree.leaves_compact G.clock B).trans (congrArg CompactTree.leafCount hB)
  have h := P.variation_single_retain H hH hi m B.expand hBv hBl (by rwa [hsize] : 2*(_ + _)≤R)
  have hG (A' : Labels) : variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A') B.expand
      (P.normalizedPower H A' (singlePower i m)) = Q.jointWeight (profiles j) (v j) H A' (singlePower i m) T :=
    (Q.grid_jointWeight G rfl H A' _ B hBv).trans (congrArg (Q.jointWeight (profiles j) (v j) H A' _) hB)
  simpa only [hG] using h

end CompactRow
end
end SKSharp.Heat
