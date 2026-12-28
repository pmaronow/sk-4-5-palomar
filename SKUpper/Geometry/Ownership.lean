module
public import SKUpper.Definitions.Selection

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace SKUpper.Geometry

def cutRank (cuts : Finset Level) (q : Level) : ℕ :=
  (cuts.filter (· < q)).card

private theorem cutRank_le_card (cuts : Finset Level) (q : Level) :
    cutRank cuts q ≤ cuts.card :=
  Finset.card_filter_le _ _

private theorem cutRank_mono (cuts : Finset Level) : Monotone (cutRank cuts) := by
  intro x y h
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzc, hzx⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzc, hzx.trans_le h⟩

private theorem cutRank_lt {cuts : Finset Level} {x y z : Level} (hz : z ∈ cuts)
    (hx : x ≤ z) (hy : z < y) : cutRank cuts x < cutRank cuts y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨hwc, hwx⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwc, hwx.trans_le (hx.trans hy.le)⟩
  · intro h
    have hzy : z ∈ cuts.filter (· < y) := by simp [hz, hy]
    have hzx : z ∈ cuts.filter (· < x) := h.symm ▸ hzy
    exact (Finset.mem_filter.mp hzx).2.not_ge hx

private theorem cutRank_eq_of_no_cut {cuts : Finset Level} {x y : Level} (h : x ≤ y)
    (hn : ∀ z ∈ Ico x y, z ∉ cuts) : cutRank cuts x = cutRank cuts y := by
  unfold cutRank
  congr 1
  ext z
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hz, hzx⟩ => ⟨hz, hzx.trans_le h⟩, fun ⟨hz, hzy⟩ =>
    ⟨hz, lt_of_not_ge fun hxz => hn z ⟨hxz, hzy⟩ hz⟩⟩

def leftNeighbor (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (q : Level) : Prop :=
  ∃ x, x < q ∧ BoundaryNeighbor dom gs cuts q x

def rightNeighbor (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (q : Level) : Prop :=
  ∃ x, q < x ∧ BoundaryNeighbor dom gs cuts q x

def ownerKey (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) (q : Level) : ℕ :=
  if q ∈ cuts then
    if rightNeighbor dom gs cuts q ∧ (preferRight q = true ∨ ¬ leftNeighbor dom gs cuts q) then
      2 * (cutRank cuts q + 1)
    else if leftNeighbor dom gs cuts q then 2 * cutRank cuts q
    else 2 * cutRank cuts q + 1
  else 2 * cutRank cuts q

private theorem ownerKey_ge (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) (q : Level) :
    2 * cutRank cuts q ≤ ownerKey dom gs cuts preferRight q := by
  unfold ownerKey
  split_ifs <;> omega

private theorem ownerKey_le (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) (q : Level) :
    ownerKey dom gs cuts preferRight q ≤ 2 * (cutRank cuts q + 1) := by
  unfold ownerKey
  split_ifs <;> omega

private theorem ownerKey_lt_bound (dom : Set Level) (gs : List (Set Level))
    (cuts : Finset Level) (preferRight : Level → Bool) (q : Level) :
    ownerKey dom gs cuts preferRight q < 2 * cuts.card + 1 := by
  by_cases hq : q ∈ cuts
  · have h : cutRank cuts q < cuts.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro he
      have hm : q ∈ cuts.filter (· < q) := he.symm ▸ hq
      exact (Finset.mem_filter.mp hm).2.false
    have := ownerKey_le dom gs cuts preferRight q
    omega
  · have := cutRank_le_card cuts q
    simp only [ownerKey, ite_eq_right hq]
    omega

theorem ownerKey_mono (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) : Monotone (ownerKey dom gs cuts preferRight) := by
  intro x y h
  rcases h.eq_or_lt with rfl | hxy
  · exact le_rfl
  · have hy := ownerKey_ge dom gs cuts preferRight y
    by_cases hx : x ∈ cuts
    · have hxy' := cutRank_lt hx le_rfl hxy
      have hxx := ownerKey_le dom gs cuts preferRight x
      omega
    · have hxy' := cutRank_mono cuts hxy.le
      rw [ownerKey, ite_eq_right hx]
      omega

private theorem ownerKey_left_of_cut {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {x z : Level}
    (h : x < z) : ownerKey dom gs cuts preferRight x ≤ 2 * cutRank cuts z := by
  by_cases hx : x ∈ cuts
  · have hlt := cutRank_lt hx le_rfl h
    have hub := ownerKey_le dom gs cuts preferRight x
    omega
  · have hle := cutRank_mono cuts h.le
    simp only [ownerKey, ite_eq_right hx]
    omega

private theorem ownerKey_right_of_cut {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {y z : Level}
    (hz : z ∈ cuts) (h : z < y) :
    2 * (cutRank cuts z + 1) ≤ ownerKey dom gs cuts preferRight y := by
  have hlt := cutRank_lt hz le_rfl h
  have hlb := ownerKey_ge dom gs cuts preferRight y
  omega

private theorem no_cut_between_equal_keys {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {x y : Level}
    (hxy : ownerKey dom gs cuts preferRight x = ownerKey dom gs cuts preferRight y) :
    ∀ z ∈ Ioo x y, z ∉ cuts := by
  intro z hz hcut
  have hl := ownerKey_left_of_cut (dom := dom) (gs := gs) (cuts := cuts)
    (preferRight := preferRight) hz.1
  have hr := ownerKey_right_of_cut (dom := dom) (gs := gs) (preferRight := preferRight) hcut hz.2
  omega

private theorem ownerKey_eq_if_no_cut {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {x y : Level}
    (hxy : x ≤ y) (hn : ∀ z ∈ Icc x y, z ∉ cuts) :
    ownerKey dom gs cuts preferRight x = ownerKey dom gs cuts preferRight y := by
  have hx := hn x ⟨le_rfl, hxy⟩
  have hy := hn y ⟨hxy, le_rfl⟩
  have hr := cutRank_eq_of_no_cut hxy fun z hz => hn z ⟨hz.1, hz.2.le⟩
  simp [ownerKey, hx, hy, hr]

private theorem leftNeighbor_rank {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {x q : Level} (hxq : x < q) (h : BoundaryNeighbor dom gs cuts q x) :
    cutRank cuts x = cutRank cuts q := by
  rcases h with ⟨_, hn, _, _, hinter, _⟩
  rw [min_eq_right hxq.le, max_eq_left hxq.le] at hinter
  apply cutRank_eq_of_no_cut hxq.le
  intro z hz
  rcases hz.1.eq_or_lt with rfl | hlt
  · exact hn
  · exact hinter z ⟨hlt, hz.2⟩

private theorem rightNeighbor_rank {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {x q : Level} (hq : q ∈ cuts) (hqx : q < x)
    (h : BoundaryNeighbor dom gs cuts q x) : cutRank cuts x = cutRank cuts q + 1 := by
  rcases h with ⟨_, _, _, _, hinter, _⟩
  rw [min_eq_left hqx.le, max_eq_right hqx.le] at hinter
  have he : cuts.filter (· < x) = insert q (cuts.filter (· < q)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hz, hzx⟩
      rcases lt_trichotomy z q with hlt | rfl | hgt
      · exact Or.inr ⟨hz, hlt⟩
      · exact Or.inl rfl
      · exact (hinter z ⟨hgt, hzx⟩ hz).elim
    · rintro (rfl | ⟨hz, hzq⟩)
      · exact ⟨hq, hqx⟩
      · exact ⟨hz, hzq.trans hqx⟩
  unfold cutRank
  rw [he, Finset.card_insert_of_notMem (by simp)]

def ownerFiber (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) (k : ℕ) : Set Level :=
  {q ∈ dom | ownerKey dom gs cuts preferRight q = k}

def ownerKeys (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) : List ℕ :=
  (List.range (2 * cuts.card + 1)).filter fun k =>
    decide (ownerFiber dom gs cuts preferRight k).Nonempty

def ownedParts (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) : List (Set Level) :=
  (ownerKeys dom gs cuts preferRight).map (ownerFiber dom gs cuts preferRight)

def ownedOwner (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) (q : Level) : Option ℕ :=
  if q ∈ dom then (ownerKeys dom gs cuts preferRight).idxOf? (ownerKey dom gs cuts preferRight q)
  else none

theorem ownedParts_count (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) :
    (ownedParts dom gs cuts preferRight).length ≤ 2 * cuts.card + 1 := by
  simpa [ownedParts, ownerKeys] using
    (List.length_filter_le (fun k => decide (ownerFiber dom gs cuts preferRight k).Nonempty)
      (List.range (2 * cuts.card + 1)))

private theorem mem_ownerKeys {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {q : Level} (hq : q ∈ dom) :
    ownerKey dom gs cuts preferRight q ∈ ownerKeys dom gs cuts preferRight := by
  simp only [ownerKeys, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨ownerKey_lt_bound dom gs cuts preferRight q, q, hq, rfl⟩

private theorem ownerKeys_sorted (dom : Set Level) (gs : List (Set Level))
    (cuts : Finset Level) (preferRight : Level → Bool) :
    (ownerKeys dom gs cuts preferRight).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem ownerFiber_connected {dom : Set Level} (hc : IsIntervalPart dom)
    (gs : List (Set Level)) (cuts : Finset Level) (preferRight : Level → Bool) (k : ℕ) :
    IsIntervalPart (ownerFiber dom gs cuts preferRight k) := by
  rintro x ⟨hx, hxk⟩ y ⟨hy, hyk⟩ z ⟨hxz, hzy⟩
  refine ⟨hc x hx y hy ⟨hxz, hzy⟩, ?_⟩
  have hm := ownerKey_mono dom gs cuts preferRight
  exact le_antisymm ((hm hzy).trans_eq hyk) (hxk.symm.trans_le (hm hxz))

theorem ownedParts_borel {dom : Set Level} (hc : IsIntervalPart dom)
    {gs : List (Set Level)} {cuts : Finset Level} {preferRight : Level → Bool} :
    ∀ p ∈ ownedParts dom gs cuts preferRight, MeasurableSet p := by
  intro p hp
  rw [ownedParts, List.mem_map] at hp
  obtain ⟨k, _, rfl⟩ := hp
  exact Set.OrdConnected.measurableSet ⟨ownerFiber_connected hc gs cuts preferRight k⟩

theorem ownedParts_cover (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level)
    (preferRight : Level → Bool) : listedParts (ownedParts dom gs cuts preferRight) = dom := by
  ext q
  simp only [listedParts, mem_iUnion]
  constructor
  · rintro ⟨part, hpart, hq⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hpart
    exact hq.1
  · intro hq
    exact ⟨_, List.mem_map_of_mem (mem_ownerKeys hq), hq, rfl⟩

private theorem same_part_of_key {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {x y : Level}
    (hx : x ∈ dom) (hy : y ∈ dom)
    (he : ownerKey dom gs cuts preferRight x = ownerKey dom gs cuts preferRight y) :
    ∃ p ∈ ownedParts dom gs cuts preferRight, x ∈ p ∧ y ∈ p := by
  refine ⟨ownerFiber dom gs cuts preferRight (ownerKey dom gs cuts preferRight x), ?_, ?_, ?_⟩
  · exact List.mem_map_of_mem (mem_ownerKeys hx)
  · exact ⟨hx, rfl⟩
  · exact ⟨hy, he.symm⟩

private theorem ownerKey_neighbor_or_single {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {q : Level} :
    (∃ x ∈ dom, x ∉ cuts ∧ SameMembership gs q x ∧
      ownerKey dom gs cuts preferRight q = ownerKey dom gs cuts preferRight x) ∨
    (q ∈ cuts ∧ ownerKey dom gs cuts preferRight q = 2 * cutRank cuts q + 1) ∨ q ∉ dom := by
  by_cases hq : q ∈ cuts
  · by_cases ht : rightNeighbor dom gs cuts q ∧ (preferRight q = true ∨ ¬ leftNeighbor dom gs cuts q)
    · left
      obtain ⟨x, hxq, hx⟩ := ht.1
      exact ⟨x, hx.1, hx.2.1, hx.2.2.2.2.2, by
        simp only [ownerKey, ite_eq_left hq, ite_eq_left ht, ite_eq_right hx.2.1,
          rightNeighbor_rank hq hxq hx]⟩
    · by_cases hl : leftNeighbor dom gs cuts q
      · left
        obtain ⟨x, hxq, hx⟩ := id hl
        exact ⟨x, hx.1, hx.2.1, hx.2.2.2.2.2, by
          simp only [ownerKey, ite_eq_left hq, ite_eq_right ht, ite_eq_left hl,
            ite_eq_right hx.2.1, leftNeighbor_rank hxq hx]⟩
      · exact Or.inr (Or.inl ⟨hq, by simp only [ownerKey, ite_eq_left hq, ite_eq_right ht, ite_eq_right hl]⟩)
  · by_cases hd : q ∈ dom
    · exact Or.inl ⟨q, hd, hq, fun _ _ => Iff.rfl, rfl⟩
    · exact Or.inr (Or.inr hd)

private theorem ownerFiber_singleton {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} {q : Level}
    (hq : q ∈ dom) (hk : ownerKey dom gs cuts preferRight q = 2 * cutRank cuts q + 1) :
    ownerFiber dom gs cuts preferRight (ownerKey dom gs cuts preferRight q) = {q} := by
  ext x
  constructor
  · rintro ⟨_, hxk⟩
    rcases lt_trichotomy x q with hlt | rfl | hgt
    · have hb := ownerKey_left_of_cut (dom := dom) (gs := gs) (cuts := cuts)
        (preferRight := preferRight) hlt
      omega
    · exact mem_singleton _
    · have hqc : q ∈ cuts := by
        by_contra h
        simp only [ownerKey, ite_eq_right h] at hk
        omega
      have hb := ownerKey_right_of_cut (dom := dom) (gs := gs)
        (preferRight := preferRight) hqc hgt
      omega
  · rintro rfl
    exact ⟨hq, rfl⟩

theorem ownedParts_ordered_of_fibers {dom : Set Level}
    {gs : List (Set Level)} {cuts : Finset Level} {preferRight : Level → Bool}
    (hFiber : ∀ k, IsIntervalPart (ownerFiber dom gs cuts preferRight k)) :
    OrderedParts (ownedParts dom gs cuts preferRight) := by
  let keys := ownerKeys dom gs cuts preferRight
  let fiber := ownerFiber dom gs cuts preferRight
  have hs := List.pairwise_iff_getElem.mp (ownerKeys_sorted dom gs cuts preferRight)
  change OrderedParts (keys.map fiber)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hn : (fiber k).Nonempty := by
      simpa [keys, ownerKeys, fiber] using (List.mem_filter.mp hk).2
    exact ⟨hn.ne_empty, hFiber k⟩
  · intro i j hne
    rw [Set.disjoint_left]
    have hi : i.val < keys.length := by simpa using i.isLt
    have hj : j.val < keys.length := by simpa using j.isLt
    simp only [List.getElem_map]
    rintro q ⟨_, hiq⟩ ⟨_, hjq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact (hs i.val j.val hi hj h).ne (hiq.symm.trans hjq)
    · exact (hs j.val i.val hj hi h).ne (hjq.symm.trans hiq)
  · intro i j hij x hx y hy
    have hi : i.val < keys.length := by simpa using i.isLt
    have hj : j.val < keys.length := by simpa using j.isLt
    simp only [List.getElem_map] at hx hy
    have hkey := hx.2.trans_lt ((hs i.val j.val hi hj hij).trans_eq hy.2.symm)
    exact le_of_not_gt fun h => hkey.not_ge (ownerKey_mono dom gs cuts preferRight h.le)

theorem ownedParts_ordered {dom : Set Level} (hc : IsIntervalPart dom)
    {gs : List (Set Level)} {cuts : Finset Level} {preferRight : Level → Bool} :
    OrderedParts (ownedParts dom gs cuts preferRight) :=
  ownedParts_ordered_of_fibers (ownerFiber_connected hc gs cuts preferRight)

theorem ownedOwner_spec {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} (q : Level) (i : ℕ) :
    ownedOwner dom gs cuts preferRight q = some i ↔
      ∃ p, (ownedParts dom gs cuts preferRight)[i]? = some p ∧ q ∈ p := by
  let ks := ownerKeys dom gs cuts preferRight
  let f := ownerFiber dom gs cuts preferRight
  have hs := List.pairwise_iff_getElem.mp (ownerKeys_sorted dom gs cuts preferRight)
  change (if q ∈ dom then ks.idxOf? _ else none) = some i ↔ _
  simp only [ownedParts, List.getElem?_map, Option.map_eq_some_iff]
  by_cases hq : q ∈ dom
  · rw [ite_eq_left hq, List.idxOf?_eq_some_iff]
    constructor
    · rintro ⟨hi, he, _⟩
      exact ⟨_, ⟨_, List.getElem?_eq_getElem hi, rfl⟩, hq, he.symm⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, _, he⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ⟨hi, he.symm, fun j hj hjq => (hs j i (hj.trans hi) hi hj).ne (hjq.trans he)⟩
  · simp only [ite_eq_right hq, reduceCtorEq, false_iff, not_exists]
    rintro p ⟨⟨k, hk, rfl⟩, h⟩
    exact hq h.1

def CutMembershipOn (dom : Set Level) (gs : List (Set Level)) (cuts : Finset Level) : Prop :=
  ∀ x ∈ dom, ∀ y ∈ dom, x ≤ y → (∀ z ∈ Icc x y, z ∉ cuts) → SameMembership gs x y

private theorem ownerKey_sameMembership {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {preferRight : Level → Bool} (hG : CutMembershipOn dom gs cuts)
    {x y : Level} (hx : x ∈ dom) (hy : y ∈ dom)
    (he : ownerKey dom gs cuts preferRight x = ownerKey dom gs cuts preferRight y) :
    SameMembership gs x y := by
  have single : ∀ {a b : Level}, a ∈ dom → b ∈ dom →
      ownerKey dom gs cuts preferRight a = 2 * cutRank cuts a + 1 →
      ownerKey dom gs cuts preferRight a = ownerKey dom gs cuts preferRight b → a = b := by
    intro a b ha hb hk hab
    have hmem : b ∈ ownerFiber dom gs cuts preferRight (ownerKey dom gs cuts preferRight a) :=
      ⟨hb, hab.symm⟩
    rw [ownerFiber_singleton ha hk] at hmem
    exact (Set.mem_singleton_iff.mp hmem).symm
  rcases ownerKey_neighbor_or_single (gs := gs) (cuts := cuts) (preferRight := preferRight)
      (q := x) (dom := dom) with ⟨a, ha, han, hxa, haeq⟩ | ⟨_, hs⟩ | hn
  · rcases ownerKey_neighbor_or_single (gs := gs) (cuts := cuts) (preferRight := preferRight)
      (q := y) (dom := dom) with ⟨b, hb, hbn, hyb, hbeq⟩ | ⟨_, hs⟩ | hn
    · have habEq := haeq.symm.trans (he.trans hbeq)
      have hab : SameMembership gs a b := by
        have hmid : ∀ z ∈ Ioo a b, z ∉ cuts := no_cut_between_equal_keys habEq
        have hmid' : ∀ z ∈ Ioo b a, z ∉ cuts := no_cut_between_equal_keys habEq.symm
        rcases le_total a b with h | h
        · apply hG a ha b hb h
          intro z hz
          rcases hz.1.eq_or_lt with rfl | hl
          · exact han
          rcases hz.2.eq_or_lt with rfl | hr
          · exact hbn
          · exact hmid z ⟨hl, hr⟩
        · intro p hp
          symm
          apply hG b hb a ha h _ p hp
          intro z hz
          rcases hz.1.eq_or_lt with rfl | hl
          · exact hbn
          rcases hz.2.eq_or_lt with rfl | hr
          · exact han
          · exact hmid' z ⟨hl, hr⟩
      exact fun p hp => (hxa p hp).trans ((hab p hp).trans (hyb p hp).symm)
    · have h := single hy hx hs he.symm
      subst x
      exact fun _ _ => Iff.rfl
    · exact (hn hy).elim
  · have := single hx hy hs he
    subst y
    exact fun _ _ => Iff.rfl
  · exact (hn hx).elim

theorem ownedRefinement_of_fibers {dom : Set Level} {gs : List (Set Level)} {cuts : Finset Level}
    {preferRight : Level → Bool}
    (hFiber : ∀ k, IsIntervalPart (ownerFiber dom gs cuts preferRight k))
    (hm : CutMembershipOn dom gs cuts) :
    OwnedRefinement dom gs cuts (ownedParts dom gs cuts preferRight)
      (ownedOwner dom gs cuts preferRight) preferRight := by
  refine ⟨ownedParts_ordered_of_fibers hFiber, ownedParts_cover dom gs cuts preferRight,
    ownedOwner_spec, ?_, ?_, ?_⟩
  · intro p hp x hx y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    have he := hx.2.trans hy.2.symm
    exact ⟨ownerKey_sameMembership hm hx.1 hy.1 he, no_cut_between_equal_keys he⟩
  · intro x hx y hy hxy hn
    exact same_part_of_key hx hy (ownerKey_eq_if_no_cut hxy hn)
  · intro q hq hd
    change (if rightNeighbor dom gs cuts q ∧ (preferRight q = true ∨ ¬ leftNeighbor dom gs cuts q)
      then _ else if leftNeighbor dom gs cuts q then _ else _)
    split_ifs with hr hl
    · intro x hx hv
      exact same_part_of_key hd hv.1 (by
        simp only [ownerKey, ite_eq_left hq, ite_eq_left hr, ite_eq_right hv.2.1,
          rightNeighbor_rank hq hx hv])
    · intro x hx hv
      exact same_part_of_key hd hv.1 (by
        simp only [ownerKey, ite_eq_left hq, ite_eq_right hr, ite_eq_left hl, ite_eq_right hv.2.1,
          leftNeighbor_rank hx hv])
    · have hk : ownerKey dom gs cuts preferRight q = 2 * cutRank cuts q + 1 := by
        simp only [ownerKey, ite_eq_left hq, ite_eq_right hr, ite_eq_right hl]
      rw [← ownerFiber_singleton hd hk]
      exact List.mem_map_of_mem (mem_ownerKeys hd)

theorem ownedRefinement {dom : Set Level} {gs : List (Set Level)} {cuts : Finset Level}
    {preferRight : Level → Bool} (hc : IsIntervalPart dom)
    (hm : CutMembershipOn dom gs cuts) :
    OwnedRefinement dom gs cuts (ownedParts dom gs cuts preferRight)
      (ownedOwner dom gs cuts preferRight) preferRight :=
  ownedRefinement_of_fibers (ownerFiber_connected hc gs cuts preferRight) hm

def generatorEnds (s : Set Level) : Finset Level :=
  if s.Nonempty then {sInf s, sSup s} else ∅

theorem mem_generatorEnds {s : Set Level} {q : Level} :
    q ∈ generatorEnds s ↔ lowerEnd s q ∨ upperEnd s q := by
  by_cases hs : s.Nonempty
  · have hinf : lowerEnd s (sInf s) :=
      ⟨hs.ne_empty, sInf_mem_closure hs, fun _ hx => sInf_le hx⟩
    have hsup : upperEnd s (sSup s) :=
      ⟨hs.ne_empty, sSup_mem_closure hs, fun _ hx => le_sSup hx⟩
    rw [generatorEnds, ite_eq_left hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => h.elim (fun e => e ▸ Or.inl hinf) (fun e => e ▸ Or.inr hsup), ?_⟩
    rintro (⟨_, hcl, hlow⟩ | ⟨_, hcl, hhigh⟩)
    · exact Or.inl (le_antisymm (le_sInf hlow)
        (closure_minimal (fun _ hx => sInf_le hx) isClosed_Ici hcl))
    · exact Or.inr (le_antisymm
        (closure_minimal (fun _ hx => le_sSup hx) isClosed_Iic hcl) (sSup_le hhigh))
  · have he := Set.not_nonempty_iff_eq_empty.mp hs
    subst s
    simp [generatorEnds, lowerEnd, upperEnd]

def generatorPositions (gs : List (Set Level)) : Finset Level :=
  gs.toFinset.biUnion generatorEnds

theorem mem_generatorPositions {gs : List (Set Level)} {q : Level} :
    q ∈ generatorPositions gs ↔ ∃ p ∈ gs, lowerEnd p q ∨ upperEnd p q := by
  simp [generatorPositions, mem_generatorEnds]

theorem generatorPositions_count (gs : List (Set Level)) :
    (generatorPositions gs).card ≤ 2 * gs.length := by
  have hb : ∀ g : Set Level, (generatorEnds g).card ≤ 2 := by
    intro g
    unfold generatorEnds
    split
    · exact Finset.card_le_two
    · simp
  calc
    (generatorPositions gs).card ≤ ∑ g ∈ gs.toFinset, (generatorEnds g).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ gs.toFinset, 2 := Finset.sum_le_sum fun g _ => hb g
    _ = 2 * gs.toFinset.card := by simp [Nat.mul_comm]
    _ ≤ 2 * gs.length := Nat.mul_le_mul_left _ (List.toFinset_card_le gs)

theorem cutMembershipOn_of_ends {dom : Set Level} {gs : List (Set Level)} {cuts : Finset Level}
    (hg : ∀ g ∈ gs, IsIntervalPart g) (hends : generatorPositions gs ⊆ cuts) :
    CutMembershipOn dom gs cuts := by
  intro x _ y _ hxy hn p hp
  constructor
  · intro hx
    by_contra hy
    have hsup : sSup p ≤ y := sSup_le fun z hz =>
      le_of_not_gt fun hyz => hy (hg p hp x hx z hz ⟨hxy, hyz.le⟩)
    have he : upperEnd p (sSup p) :=
      ⟨(show p.Nonempty from ⟨x, hx⟩).ne_empty, sSup_mem_closure ⟨x, hx⟩,
        fun _ hz => le_sSup hz⟩
    exact hn _ ⟨le_sSup hx, hsup⟩ (hends (mem_generatorPositions.mpr ⟨p, hp, Or.inr he⟩))
  · intro hy
    by_contra hx
    have hinf : x ≤ sInf p := le_sInf fun z hz =>
      le_of_not_gt fun hzx => hx (hg p hp z hz y hy ⟨hzx.le, hxy⟩)
    have he : lowerEnd p (sInf p) :=
      ⟨(show p.Nonempty from ⟨y, hy⟩).ne_empty, sInf_mem_closure ⟨y, hy⟩,
        fun _ hz => sInf_le hz⟩
    exact hn _ ⟨hinf, sInf_le hy⟩ (hends (mem_generatorPositions.mpr ⟨p, hp, Or.inl he⟩))

theorem ownedRefinement_count {dom : Set Level} {gs : List (Set Level)} {cuts : Finset Level}
    {parts : List (Set Level)} {owner : Level → Option ℕ} {preferRight : Level → Bool}
    (h : OwnedRefinement dom gs cuts parts owner preferRight) :
    parts.length ≤ 2 * cuts.card + 1 := by
  let rep : Fin parts.length → Level := fun i =>
    (Set.nonempty_iff_ne_empty.mpr (h.1.1 _ (List.getElem_mem i.isLt)).1).choose
  have hr : ∀ i : Fin parts.length, rep i ∈ parts[i.val] := fun i =>
    (Set.nonempty_iff_ne_empty.mpr (h.1.1 _ (List.getElem_mem i.isLt)).1).choose_spec
  have ho : ∀ i : Fin parts.length, owner (rep i) = some i.val := fun i =>
    (h.2.2.1 _ _).2 ⟨_, List.getElem?_eq_getElem i.isLt, hr i⟩
  have hd : ∀ i : Fin parts.length, rep i ∈ dom := by
    intro i
    rw [← h.2.1]
    exact mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨List.getElem_mem i.isLt, hr i⟩⟩
  let code : Level → ℕ := fun q => 2 * cutRank cuts q + if q ∈ cuts then 1 else 0
  let index : Fin parts.length → Fin (2 * cuts.card + 1) := fun i => ⟨code (rep i), by
    have hle := cutRank_le_card cuts (rep i)
    unfold code
    split_ifs with hc
    · have hlt : cutRank cuts (rep i) < cuts.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro he
        have hm : rep i ∈ cuts.filter (· < rep i) := he.symm ▸ hc
        exact (Finset.mem_filter.mp hm).2.false
      omega
    · omega⟩
  have hinj : Function.Injective index := by
    suffices hlt : ∀ i j : Fin parts.length, rep i ≤ rep j → index i = index j → i = j by
      intro i j hij
      rcases le_total (rep i) (rep j) with hle | hle
      · exact hlt i j hle hij
      · exact (hlt j i hle hij.symm).symm
    intro i j hle he
    have he' : code (rep i) = code (rep j) := congrArg Fin.val he
    by_cases hi : rep i ∈ cuts <;> by_cases hj : rep j ∈ cuts
    · have heq : rep i = rep j := by
        rcases hle.eq_or_lt with hh | hlt
        · exact hh
        · have hlt' := cutRank_lt hi le_rfl hlt
          dsimp [code] at he'
          rw [ite_eq_left hi, ite_eq_left hj] at he'
          omega
      apply Fin.ext
      exact Option.some.inj ((ho i).symm.trans (heq ▸ ho j))
    · dsimp [code] at he'
      rw [ite_eq_left hi, ite_eq_right hj] at he'
      omega
    · dsimp [code] at he'
      rw [ite_eq_right hi, ite_eq_left hj] at he'
      omega
    · have hn : ∀ z ∈ Icc (rep i) (rep j), z ∉ cuts := by
        intro z hz hc
        have hlt : z < rep j := hz.2.lt_of_ne fun hh => hj (hh ▸ hc)
        have hlt' := cutRank_lt hc hz.1 hlt
        dsimp [code] at he'
        rw [ite_eq_right hi, ite_eq_right hj] at he'
        omega
      obtain ⟨p, hp, hip, hjp⟩ := h.2.2.2.2.1 _ (hd i) _ (hd j) hle hn
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hp
      have hki := (h.2.2.1 _ k).2 ⟨p, hk, hip⟩
      have hkj := (h.2.2.1 _ k).2 ⟨p, hk, hjp⟩
      apply Fin.ext
      exact Option.some.inj ((ho i).symm.trans (hki.trans (hkj.symm.trans (ho j))))
  simpa using Fintype.card_le_of_injective index hinj

def OwnedRefinementV2 (dom : Set Level) (gs : List (Set Level)) (ps : Finset Level)
    (parts : List (Set Level)) (owner : Level → Option ℕ) (rightAt : Level → Bool) : Prop :=
  let same := fun x y : Level => ∃ p ∈ parts, x ∈ p ∧ y ∈ p
  OrderedParts parts ∧ listedParts parts = dom ∧
  (∀ q i, owner q = some i ↔ ∃ p, parts[i]? = some p ∧ q ∈ p) ∧
  (∀ p ∈ parts, ∀ x ∈ p, ∀ y ∈ p, SameMembership gs x y ∧
    ∀ z ∈ Ioo x y, z ∉ ps) ∧
  (∀ x ∈ dom, ∀ y ∈ dom, x ≤ y → Icc x y ⊆ dom → (∀ z ∈ Icc x y, z ∉ ps) → same x y) ∧
  ∀ q ∈ ps, q ∈ dom →
    if rightNeighbor dom gs ps q ∧ (rightAt q = true ∨ ¬ leftNeighbor dom gs ps q) then
      ∀ x, q < x → BoundaryNeighbor dom gs ps q x → same q x
    else if leftNeighbor dom gs ps q then
      ∀ x, x < q → BoundaryNeighbor dom gs ps q x → same q x
    else {q} ∈ parts

def RefinementCountDomain (dom : Set Level) (ps : Finset Level) : Prop :=
  ∀ x ∈ dom, ∀ y ∈ dom, x ≤ y →
    (∀ z ∈ Icc x y, z ∉ ps) → Icc x y ⊆ dom

theorem ownedRefinement_v2 {dom : Set Level} {gs : List (Set Level)} {cuts : Finset Level}
    {parts : List (Set Level)} {owner : Level → Option ℕ} {preferRight : Level → Bool}
    (h : OwnedRefinement dom gs cuts parts owner preferRight) :
    OwnedRefinementV2 dom gs cuts parts owner preferRight :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun x hx y hy hxy _ hn => h.2.2.2.2.1 x hx y hy hxy hn, h.2.2.2.2.2⟩

theorem OwnedRefinementV2.to_legacy {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {parts : List (Set Level)} {owner : Level → Option ℕ}
    {preferRight : Level → Bool} (h : OwnedRefinementV2 dom gs cuts parts owner preferRight)
    (hdom : RefinementCountDomain dom cuts) : OwnedRefinement dom gs cuts parts owner preferRight :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun x hx y hy hxy hn => h.2.2.2.2.1 x hx y hy hxy (hdom x hx y hy hxy hn) hn, h.2.2.2.2.2⟩

theorem OwnedRefinementV2.count {dom : Set Level} {gs : List (Set Level)}
    {cuts : Finset Level} {parts : List (Set Level)} {owner : Level → Option ℕ}
    {preferRight : Level → Bool} (h : OwnedRefinementV2 dom gs cuts parts owner preferRight)
    (hdom : RefinementCountDomain dom cuts) : parts.length ≤ 2 * cuts.card + 1 :=
  ownedRefinement_count (h.to_legacy hdom)

end SKUpper.Geometry
