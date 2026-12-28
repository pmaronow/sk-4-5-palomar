module

public import SKUpper.Geometry.Ownership

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace SKUpper.Geometry

theorem refinementCountDomain_of_frontier_subset {dom : Set Level} {cuts : Finset Level}
    (h : frontier dom ⊆ (cuts : Set Level)) : RefinementCountDomain dom cuts := by
  intro x hx y _ hxy hn
  have hc : Icc x y ⊆ interior dom ∪ interior domᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun z hz hz' => hn z hz (h hz')
  have hdisj : Disjoint (interior dom) (interior domᶜ) :=
    disjoint_left.2 fun _ ha hb => interior_subset hb (interior_subset ha)
  rcases isPreconnected_Icc.subset_or_subset isOpen_interior isOpen_interior hdisj hc with h₁ | h₂
  · exact h₁.trans interior_subset
  · exact (interior_subset (h₂ ⟨le_rfl,hxy⟩) hx).elim

private theorem rank_filter_lt {cuts : Finset Level} {x y z : Level} (hz : z ∈ cuts)
    (hx : x ≤ z) (hy : z < y) : cutRank cuts x < cutRank cuts y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨hwc, h⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hwc,h.trans_le (hx.trans hy.le)⟩
  · intro he
    have h : z ∈ cuts.filter (· < y) := Finset.mem_filter.2 ⟨hz,hy⟩
    rw [← he] at h
    exact (Finset.mem_filter.1 h).2.not_ge hx

private theorem rank_filter_of_gap {cuts : Finset Level} {x y : Level} (hxy : x < y)
    (h : ∀ z ∈ Ioo x y, z ∉ cuts) :
    cutRank cuts y = cutRank cuts x + if x ∈ cuts then 1 else 0 := by
  have he : cuts.filter (· < y) =
      if x ∈ cuts then insert x (cuts.filter (· < x)) else cuts.filter (· < x) := by
    ext z
    split_ifs with hx
    · simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz,hzy⟩
        rcases lt_trichotomy z x with hz_lt | rfl | hz_gt
        · exact Or.inr ⟨hz,hz_lt⟩
        · exact Or.inl rfl
        · exact (h z ⟨hz_gt,hzy⟩ hz).elim
      · rintro (rfl | ⟨hz,hzx⟩)
        · exact ⟨hx,hxy⟩
        · exact ⟨hz,hzx.trans hxy⟩
    · simp only [Finset.mem_filter]
      exact ⟨fun ⟨hz,hzy⟩ => ⟨hz,lt_of_not_ge fun hxz =>
        hxz.eq_or_lt.elim (fun e => hx (e.symm ▸ hz)) (fun hlt => h z ⟨hlt,hzy⟩ hz)⟩,
        fun ⟨hz,hzx⟩ => ⟨hz,hzx.trans hxy⟩⟩
  unfold cutRank
  rw [he]
  split_ifs
  · exact Finset.card_insert_of_notMem (by simp)
  · simp

private theorem cut_free_inside_equal_keys {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {x y : Level}
    (he : ownerKey dom gs cuts preferRight x = ownerKey dom gs cuts preferRight y) :
    ∀ z ∈ Ioo x y, z ∉ cuts := by
  intro z hz hzc
  have hy := rank_filter_lt hzc le_rfl hz.2
  have hyKey : 2 * cutRank cuts y ≤ ownerKey dom gs cuts preferRight y := by
    unfold ownerKey
    split_ifs <;> omega
  have hxKey : ownerKey dom gs cuts preferRight x ≤ 2 * cutRank cuts z := by
    by_cases hxc : x ∈ cuts
    · have hh := rank_filter_lt hxc le_rfl hz.1
      unfold ownerKey
      split_ifs <;> omega
    · have hh : cutRank cuts x ≤ cutRank cuts z := Finset.card_le_card fun w hw =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1,(Finset.mem_filter.1 hw).2.trans hz.1⟩
      simp only [ownerKey, ite_eq_right hxc]
      omega
  omega

private theorem gap_anchor_or_odd {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {q : Level} (hq : q ∈ dom) :
    (∃ x ∈ dom, x ∉ cuts ∧ uIcc q x ⊆ dom ∧
      ownerKey dom gs cuts preferRight q = ownerKey dom gs cuts preferRight x) ∨
    (q ∈ cuts ∧ ownerKey dom gs cuts preferRight q = 2 * cutRank cuts q + 1) := by
  by_cases hqc : q ∈ cuts
  · by_cases hr : rightNeighbor dom gs cuts q ∧ (preferRight q = true ∨ ¬ leftNeighbor dom gs cuts q)
    · obtain ⟨x,hqx,hx⟩ := hr.1
      have hn := hx.2.2.2.2.1
      rw [min_eq_left hqx.le, max_eq_right hqx.le] at hn
      exact Or.inl ⟨x,hx.1,hx.2.1,hx.2.2.2.1, by
        simp only [ownerKey, ite_eq_left hqc, ite_eq_left hr, ite_eq_right hx.2.1,
          rank_filter_of_gap hqx hn]⟩
    · by_cases hl : leftNeighbor dom gs cuts q
      · obtain ⟨x,hxq,hx⟩ := id hl
        have hn := hx.2.2.2.2.1
        rw [min_eq_right hxq.le, max_eq_left hxq.le] at hn
        exact Or.inl ⟨x,hx.1,hx.2.1,hx.2.2.2.1, by
          simp only [ownerKey, ite_eq_left hqc, ite_eq_right hr, ite_eq_left hl, ite_eq_right hx.2.1,
            rank_filter_of_gap hxq hn, Nat.add_zero]⟩
      · exact Or.inr ⟨hqc, by simp only [ownerKey, ite_eq_left hqc, ite_eq_right hr, ite_eq_right hl]⟩
  · exact Or.inl ⟨q,hq,hqc,by simpa using (singleton_subset_iff.2 hq),rfl⟩

private theorem equal_keys_of_odd {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {x y : Level}
    (hx : x ∈ cuts) (hy : ownerKey dom gs cuts preferRight y = 2 * cutRank cuts x + 1) : x = y := by
  have h : y ∈ cuts ∧ cutRank cuts y = cutRank cuts x := by
    unfold ownerKey at hy
    split_ifs at hy with hcut hr hl
    all_goals first | exact ⟨hcut, by omega⟩ | omega
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact ((rank_filter_lt hx le_rfl hxy).ne h.2.symm).elim
  · exact hxy
  · exact ((rank_filter_lt h.1 le_rfl hyx).ne h.2).elim

theorem ownerFiber_connected_of_count {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} (hdom : RefinementCountDomain dom cuts)
    (k : ℕ) : IsIntervalPart (ownerFiber dom gs cuts preferRight k) := by
  rintro x ⟨hx,hxk⟩ y ⟨hy,hyk⟩ z ⟨hxz,hzy⟩
  have he := hxk.trans hyk.symm
  have hseg : Icc x y ⊆ dom := by
    rcases gap_anchor_or_odd (gs := gs) (cuts := cuts) (preferRight := preferRight) hx with
      ⟨a,ha,hac,hxa,hak⟩ | ⟨hxc,hodd⟩
    · rcases gap_anchor_or_odd (gs := gs) (cuts := cuts) (preferRight := preferRight) hy with
        ⟨b,hb,hbc,hyb,hbk⟩ | ⟨hyc,hodd⟩
      · have hab : uIcc a b ⊆ dom := by
          have hEqual := hak.symm.trans (he.trans hbk)
          have one : ∀ {a b : Level}, a ∈ dom → b ∈ dom → a ∉ cuts → b ∉ cuts → a ≤ b →
              ownerKey dom gs cuts preferRight a = ownerKey dom gs cuts preferRight b → Icc a b ⊆ dom := by
            intro a b ha hb hac hbc hab heq
            apply hdom a ha b hb hab
            intro q hq
            rcases hq.1.eq_or_lt with rfl | h₁
            · exact hac
            rcases hq.2.eq_or_lt with rfl | h₂
            · exact hbc
            · exact cut_free_inside_equal_keys heq q ⟨h₁,h₂⟩
          rcases le_total a b with h | h
          · rw [uIcc_of_le h]
            exact one ha hb hac hbc h hEqual
          · rw [uIcc_comm, uIcc_of_le h]
            exact one hb ha hbc hac h hEqual.symm
        have hxb : uIcc x b ⊆ dom := uIcc_subset_uIcc_union_uIcc.trans (union_subset hxa hab)
        have hby : uIcc b y ⊆ dom := by rwa [uIcc_comm]
        exact Icc_subset_uIcc.trans (uIcc_subset_uIcc_union_uIcc.trans (union_subset hxb hby))
      · have h := equal_keys_of_odd hyc (he.trans hodd)
        subst x
        exact fun _ h => (le_antisymm h.1 h.2) ▸ hy
    · have h := equal_keys_of_odd hxc (he.symm.trans hodd)
      subst y
      exact fun _ h => (le_antisymm h.1 h.2) ▸ hx
  exact ⟨hseg ⟨hxz,hzy⟩, le_antisymm
    ((ownerKey_mono dom gs cuts preferRight hzy).trans_eq hyk)
    (hxk.symm.trans_le (ownerKey_mono dom gs cuts preferRight hxz))⟩

theorem ownedParts_borel_of_count {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} (hdom : RefinementCountDomain dom cuts) :
    ∀ p ∈ ownedParts dom gs cuts preferRight, MeasurableSet p := by
  intro p hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
  exact Set.OrdConnected.measurableSet ⟨ownerFiber_connected_of_count hdom k⟩

def DisconnectedOwnedRefinementStatement : Prop :=
  ∀ (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level) (preferRight : Level → Bool),
    (∀ p ∈ gs, IsIntervalPart p) → generatorPositions gs ⊆ cuts → RefinementCountDomain dom cuts →
    OwnedRefinementV2 dom gs cuts (ownedParts dom gs cuts preferRight)
      (ownedOwner dom gs cuts preferRight) preferRight

theorem disconnectedOwnedRefinement : DisconnectedOwnedRefinementStatement := by
  intro dom gs cuts preferRight hG hEnds hdom
  exact ownedRefinement_v2
    (ownedRefinement_of_fibers (ownerFiber_connected_of_count hdom)
      (cutMembershipOn_of_ends hG hEnds))

end SKUpper.Geometry
