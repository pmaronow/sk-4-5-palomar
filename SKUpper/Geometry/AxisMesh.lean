module

public import SKUpper.Geometry.AxisLattice

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace SKUpper

private theorem axis_hull_eq_Icc {hull : Set Level} (hc : IsCompact hull)
    (hi : OrdConnected hull) (hn : hull.Nonempty) : hull = Icc (sInf hull) (sSup hull) :=
  Subset.antisymm (fun _ hx => ⟨sInf_le hx, le_sSup hx⟩)
    (hi.out (hc.sInf_mem hn) (hc.sSup_mem hn))

theorem axisThreshold_exists_of_lattice {hull : Set Level} {f : Level → ℝ} {origin width : ℝ}
    (hc : IsCompact hull) (hi : OrdConnected hull) (hn : hull.Nonempty)
    (hf : ContinuousOn f hull) (k : ℤ)
    (hl : f (sInf hull) < origin + (k : ℝ) * width)
    (hu : origin + (k : ℝ) * width < f (sSup hull)) :
    let q := sInf {q ∈ hull | f q = origin + (k : ℝ) * width}
    AxisThreshold hull f origin width q ∧ f q = origin + (k : ℝ) * width := by
  let t := origin + (k : ℝ) * width
  let S := hull ∩ f ⁻¹' {t}
  have he : hull = Icc (sInf hull) (sSup hull) := axis_hull_eq_Icc hc hi hn
  have hlo := hc.sInf_mem hn
  have hhi := hc.sSup_mem hn
  have hab : sInf hull ≤ sSup hull := sInf_le hhi
  have hcont : ContinuousOn f (Icc (sInf hull) (sSup hull)) := by rwa [← he]
  have hs : S.Nonempty := by
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hcont ⟨hl.le, hu.le⟩
    exact ⟨x, by rwa [he], hfx⟩
  have hclosed : IsClosed S := hf.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton
  have hcompact : IsCompact S := hc.of_isClosed_subset hclosed inter_subset_left
  have hq : sInf S ∈ S := hcompact.sInf_mem hs
  change AxisThreshold hull f origin width (sInf S) ∧ f (sInf S) = t
  exact ⟨⟨hq.1, k, hq.2, ⟨_, hlo, hl⟩, ⟨_, hhi, hu⟩,
    fun x hx hfx => sInf_le (show x ∈ S from ⟨hx, hfx⟩)⟩, hq.2⟩

private theorem axisThreshold_eq_fiber_sInf {hull : Set Level} {f : Level → ℝ}
    {origin width : ℝ} {q : Level} (h : AxisThreshold hull f origin width q) :
    q = sInf {x ∈ hull | f x = f q} := by
  obtain ⟨hq, k, hval, _, _, hleast⟩ := h
  apply le_antisymm
  · apply le_sInf
    intro x hx
    exact hleast x hx.1 (hx.2.trans hval)
  · exact sInf_le (show q ∈ {x ∈ hull | f x = f q} from ⟨hq,rfl⟩)

private theorem axisThreshold_interior {hull : Set Level} {f : Level → ℝ} {origin width : ℝ}
    {q : Level} (hc : IsCompact hull) (hf : MonotoneOn f hull)
    (h : AxisThreshold hull f origin width q) : q ∈ Ioo (sInf hull) (sSup hull) := by
  obtain ⟨hq, k, he, ⟨x, hx, hxv⟩, ⟨y, hy, hyv⟩, _⟩ := h
  have hne : hull.Nonempty := ⟨q, hq⟩
  have hn₁ : sInf hull ≠ q := by
    intro hh
    have hm := hf (hc.sInf_mem hne) hx (sInf_le hx)
    rw [hh, he] at hm
    exact hxv.not_ge hm
  have hn₂ : q ≠ sSup hull := by
    intro hh
    have hm := hf hy (hc.sSup_mem hne) (le_sSup hy)
    rw [← hh, he] at hm
    exact hyv.not_ge hm
  exact ⟨lt_of_le_of_ne (sInf_le hq) hn₁, lt_of_le_of_ne (le_sSup hq) hn₂⟩

theorem axisMeshCell_ownedLevels {a b last : Level} (hab : a ≤ b) :
    ownedLevels (axisMeshCell last a b) = if b = last then Icc a b else Ico a b := by
  ext q
  simp only [ownedLevels, axisMeshCell, min_eq_left hab, max_eq_right hab, Set.mem_ofPred_eq]
  by_cases hb : b = last <;> simp [hb, le_iff_lt_or_eq]

private theorem axisMeshCell_interval {a b last : Level} (hab : a ≤ b) :
    IsIntervalPart (ownedLevels (axisMeshCell last a b)) := by
  rw [axisMeshCell_ownedLevels hab]
  split
  · exact (ordConnected_Icc : OrdConnected (Icc a b)).out
  · exact (ordConnected_Ico : OrdConnected (Ico a b)).out

theorem mem_axisMeshPoints_iff {hull : Set Level} {f : Level → ℝ} {origin width : ℝ} {q : Level}
    (hc : IsCompact hull) (hi : OrdConnected hull) (hn : hull.Nonempty)
    (hcont : ContinuousOn f hull) (hmon : MonotoneOn f hull) (hw : 0 < width) :
    q ∈ axisMeshPoints hull f origin width ↔
      q = sInf hull ∨ q = sSup hull ∨ AxisThreshold hull f origin width q := by
  simp only [axisMeshPoints, Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply,
    Finset.image_image, Function.comp_def, Finset.mem_insert, Finset.mem_image]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hl, hu⟩ := Geometry.mem_axisLatticeIndices_iff hw |>.1 hk
    exact (axisThreshold_exists_of_lattice hc hi hn hcont k hl hu).1
  · intro h
    have he := axisThreshold_eq_fiber_sInf h
    obtain ⟨hq, k, hval, ⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩, _⟩ := h
    refine ⟨k, (Geometry.mem_axisLatticeIndices_iff hw).2 ⟨?_, ?_⟩, ?_⟩
    · exact (hmon (hc.sInf_mem hn) hx (sInf_le hx)).trans_lt hfx
    · exact hfy.trans_le (hmon hy (hc.sSup_mem hn) (le_sSup hy))
    · rw [← hval, ← he]

private theorem compact_lowerEnd_iff {hull : Set Level} (hc : IsCompact hull) (hn : hull.Nonempty)
    (q : Level) : lowerEnd hull q ↔ q = sInf hull := by
  constructor
  · intro h
    have hq := hc.isClosed.closure_eq ▸ h.2.1
    exact le_antisymm (h.2.2 _ (hc.sInf_mem hn)) (sInf_le hq)
  · rintro rfl
    exact ⟨hn.ne_empty, subset_closure (hc.sInf_mem hn), fun _ hx => sInf_le hx⟩

private theorem compact_upperEnd_iff {hull : Set Level} (hc : IsCompact hull) (hn : hull.Nonempty)
    (q : Level) : upperEnd hull q ↔ q = sSup hull := by
  constructor
  · intro h
    have hq := hc.isClosed.closure_eq ▸ h.2.1
    exact le_antisymm (le_sSup hq) (h.2.2 _ (hc.sSup_mem hn))
  · rintro rfl
    exact ⟨hn.ne_empty, subset_closure (hc.sSup_mem hn), fun _ hx => le_sSup hx⟩

private theorem axisMeshPoints_subset_hull {hull : Set Level} {f : Level → ℝ} {origin width : ℝ}
    (hc : IsCompact hull) (hi : OrdConnected hull) (hn : hull.Nonempty)
    (hcont : ContinuousOn f hull) (hmon : MonotoneOn f hull) (hw : 0 < width) :
    (↑(axisMeshPoints hull f origin width) : Set Level) ⊆ hull := by
  intro q hq
  rcases (mem_axisMeshPoints_iff hc hi hn hcont hmon hw).1 hq with rfl | rfl | hq
  · exact hc.sInf_mem hn
  · exact hc.sSup_mem hn
  · exact hq.1

private def axisZip (points : List Level) (last : Level) :=
  List.zipWith (axisMeshCell last) points points.tail

private theorem axisZip_length (points : List Level) (last : Level) :
    (axisZip points last).length = points.length - 1 := by
  simp [axisZip]

private theorem axisZip_get {points : List Level} {last : Level} {i : ℕ}
    (hi : i + 1 < points.length) :
    (axisZip points last)[i]'(by rw [axisZip_length]; omega) =
      axisMeshCell last (points[i]'(by omega)) points[i + 1] := by
  simp [axisZip]

private theorem axisPoints_get_lt {points : List Level} (hp : points.Pairwise (· < ·))
    {i j : ℕ} (hi : i < points.length) (hj : j < points.length) (hij : i < j) :
    points[i] < points[j] := List.pairwise_iff_getElem.1 hp i j hi hj hij

private theorem axisPoints_get_le {points : List Level} (hp : points.Pairwise (· < ·))
    {i j : ℕ} (hi : i < points.length) (hj : j < points.length) (hij : i ≤ j) :
    points[i] ≤ points[j] := by
  rcases hij.lt_or_eq with hij | rfl
  · exact (axisPoints_get_lt hp hi hj hij).le
  · exact le_rfl

private theorem axisZip_index {points : List Level} {last : Level} {i : ℕ}
    (hi : i < (axisZip points last).length) : i + 1 < points.length := by
  rw [axisZip_length] at hi
  omega

private theorem axisZip_mem_to_index {points : List Level} {last : Level} {c : OwnedInterval}
    (hc : c ∈ axisZip points last) : ∃ (i : ℕ) (hi : i + 1 < points.length),
    c = axisMeshCell last (points[i]'(by omega)) points[i+1] := by
  obtain ⟨i, hi, hc⟩ := List.mem_iff_getElem.1 hc
  exact ⟨i, axisZip_index hi, hc.symm.trans (axisZip_get (axisZip_index hi))⟩

private theorem axisZip_cell_mem {points : List Level} {last : Level} {i : ℕ}
    (hi : i + 1 < points.length) :
    axisMeshCell last (points[i]'(by omega)) points[i+1] ∈ axisZip points last := by
  rw [← axisZip_get hi]
  exact List.getElem_mem _

private theorem axisZip_get_lo_hi {points : List Level} {last : Level} {i : ℕ}
    (hp : points.Pairwise (· < ·)) (hi : i + 1 < points.length) :
    let c := axisMeshCell last (points[i]'(by omega)) points[i+1]
    c.lo = (points[i]'(by omega)) ∧ c.hi = points[i+1] ∧ c.ownsLo = true ∧
      (c.ownsHi = true ↔ points[i+1] = last) := by
  have hh := axisPoints_get_lt hp (show i < points.length by omega) hi (Nat.lt_succ_self i)
  simp [axisMeshCell, min_eq_left hh.le, max_eq_right hh.le]

private theorem axisZip_index_order {points : List Level} {last : Level}
    (hp : points.Pairwise (· < ·)) (hn : 0 < points.length)
    (hLast : points[points.length-1]'(by omega) = last)
    {i j : ℕ} (hi : i+1 < points.length) (hj : j+1 < points.length) (hij : i < j)
    {x y : Level}
    (hx : x ∈ ownedLevels (axisMeshCell last (points[i]'(by omega)) points[i+1]))
    (hy : y ∈ ownedLevels (axisMeshCell last (points[j]'(by omega)) points[j+1])) : x < y := by
  have hp₁ := axisPoints_get_lt hp (show i < points.length by omega) hi (Nat.lt_succ_self i)
  have hp₂ := axisPoints_get_lt hp (show j < points.length by omega) hj (Nat.lt_succ_self j)
  have hlast : points[i+1] ≠ last := by
    rw [← hLast]
    exact (axisPoints_get_lt hp hi (by omega) (show i+1 < points.length-1 by omega)).ne
  rw [axisMeshCell_ownedLevels hp₁.le, ite_eq_right hlast] at hx
  rw [axisMeshCell_ownedLevels hp₂.le] at hy
  have hy' : (points[j]'(by omega)) ≤ y := by split at hy <;> exact hy.1
  exact hx.2.trans_le ((axisPoints_get_le hp hi (by omega) (show i+1 ≤ j by omega)).trans hy')

private theorem axisZip_ordered {points : List Level} {last : Level}
    (hp : points.Pairwise (· < ·)) (hn : 0 < points.length)
    (hLast : points[points.length-1]'(by omega) = last) :
    OrderedParts ((axisZip points last).map ownedLevels) := by
  have hbefore : ∀ i j : Fin ((axisZip points last).map ownedLevels).length, i < j →
      ∀ x ∈ ((axisZip points last).map ownedLevels)[i.val],
      ∀ y ∈ ((axisZip points last).map ownedLevels)[j.val], x < y := by
    intro i j hij x hx y hy
    have hi : i.val < (axisZip points last).length := by simpa using i.isLt
    have hj : j.val < (axisZip points last).length := by simpa using j.isLt
    have hx' : x ∈ ownedLevels ((axisZip points last)[i.val]'hi) := by simpa using hx
    have hy' : y ∈ ownedLevels ((axisZip points last)[j.val]'hj) := by simpa using hy
    rw [axisZip_get (axisZip_index hi)] at hx'
    rw [axisZip_get (axisZip_index hj)] at hy'
    exact axisZip_index_order hp hn hLast (axisZip_index hi) (axisZip_index hj) hij hx' hy'
  refine ⟨?_, ?_, fun i j hij x hx y hy => (hbefore i j hij x hx y hy).le⟩
  · intro p hp'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨i, hi, rfl⟩ := axisZip_mem_to_index hc
    have hlt := axisPoints_get_lt hp (show i < points.length by omega) hi (Nat.lt_succ_self i)
    refine ⟨?_, axisMeshCell_interval hlt.le⟩
    apply Set.nonempty_iff_ne_empty.mp
    rw [axisMeshCell_ownedLevels hlt.le]
    refine ⟨(points[i]'(by omega)), ?_⟩
    split
    · exact ⟨le_rfl, hlt.le⟩
    · exact ⟨le_rfl, hlt⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hbefore i j h x hx x hy).false
    · exact (hbefore j i h x hy x hx).false

private theorem axisZip_not_between {points : List Level}
    (hp : points.Pairwise (· < ·)) {i : ℕ} (hi : i+1 < points.length)
    {q : Level} (hq : q ∈ Ioo (points[i]'(by omega)) points[i+1]) : q ∉ points := by
  intro hm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
  rcases le_or_gt j i with hj₁ | hj₁
  · exact hq.1.not_ge (axisPoints_get_le hp hj (by omega) hj₁)
  · exact hq.2.not_ge (axisPoints_get_le hp hi hj hj₁)

private theorem axisZip_cover {points : List Level} {first last : Level} (hn : 2 ≤ points.length)
    (hp : points.Pairwise (· < ·)) (ha : (points[0]'(by omega)) = first)
    (hb : points[points.length-1]'(by omega) = last) :
    listedParts ((axisZip points last).map ownedLevels) = Icc first last := by
  ext x
  simp only [listedParts, mem_iUnion]
  constructor
  · rintro ⟨p, hmem, hx⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, hi, rfl⟩ := axisZip_mem_to_index hc
    have h := axisPoints_get_lt hp (show i < points.length by omega) hi (Nat.lt_succ_self i)
    rw [axisMeshCell_ownedLevels h.le] at hx
    have hx' : x ∈ Icc (points[i]'(by omega)) points[i+1] := by
      split at hx
      · exact hx
      · exact ⟨hx.1, hx.2.le⟩
    have ha' := axisPoints_get_le hp (show 0 < points.length by omega)
      (show i < points.length by omega) (Nat.zero_le i)
    have hb' := axisPoints_get_le hp hi (show points.length - 1 < points.length by omega)
      (show i+1 ≤ points.length-1 by omega)
    exact ⟨ha ▸ ha'.trans hx'.1, hb ▸ hx'.2.trans hb'⟩
  · intro hx
    by_cases he : x = last
    · subst x
      let i := points.length - 2
      have hi : i + 1 < points.length := by omega
      have hei : i + 1 = points.length - 1 := by omega
      have hb' : points[i+1] = last := by simpa only [hei] using hb
      have hlt := axisPoints_get_lt hp (show i < points.length by omega) hi (Nat.lt_succ_self i)
      refine ⟨_, List.mem_map_of_mem (axisZip_cell_mem (last := last) hi), ?_⟩
      rw [axisMeshCell_ownedLevels hlt.le, ite_eq_left hb']
      exact ⟨hlt.le.trans_eq hb', hb'.symm.le⟩
    · have hlt : x < last := lt_of_le_of_ne hx.2 he
      let P := fun j : ℕ => ∃ h : j < points.length, x < (points[j]'h)
      have hex : ∃ j, P j := ⟨points.length-1, by omega, hb.symm ▸ hlt⟩
      let j := Nat.find hex
      obtain ⟨hj, hxj⟩ := Nat.find_spec hex
      have hj0 : 0 < j := by
        by_contra! hjz
        have hj' : j = 0 := by omega
        have hz : Nat.find hex = 0 := hj'
        have hlt' : x < first := by simpa only [hz, ha] using hxj
        exact hlt'.not_ge hx.1
      let i := j-1
      have hji : i + 1 = j := by omega
      have hi : i + 1 < points.length := hji ▸ hj
      have hi0 : i < points.length := by omega
      have p₁ : points[i] ≤ x := le_of_not_gt fun h => Nat.find_min hex (show i < j by omega) ⟨hi0,h⟩
      have p₂ : x < points[i+1] := by simpa only [hji] using hxj
      refine ⟨_, List.mem_map_of_mem (axisZip_cell_mem (last := last) hi), ?_⟩
      rw [axisMeshCell_ownedLevels (p₁.trans p₂.le)]
      split
      · exact ⟨p₁,p₂.le⟩
      · exact ⟨p₁,p₂⟩

private theorem axisZip_ends_iff {points : List Level} {last q : Level} (hn : 2 ≤ points.length)
    (hp : points.Pairwise (· < ·)) : OwnedEnds (axisZip points last) q ↔ q ∈ points := by
  constructor
  · rintro ⟨c,hc,hq⟩
    obtain ⟨i,hi,rfl⟩ := axisZip_mem_to_index hc
    have h := axisZip_get_lo_hi (last := last) hp hi
    rcases hq with he | he
    · rw [he, h.1]
      exact List.getElem_mem _
    · rw [he, h.2.1]
      exact List.getElem_mem _
  · intro hq
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.1 hq
    by_cases hj' : j + 1 < points.length
    · exact ⟨_, axisZip_cell_mem hj', Or.inl (axisZip_get_lo_hi (last := last) hp hj').1.symm⟩
    · let i := j-1
      have hi : i + 1 < points.length := by omega
      have hji : i+1 = j := by omega
      have h := (axisZip_get_lo_hi (last := last) hp hi).2.1
      exact ⟨_, axisZip_cell_mem hi, Or.inr (by simpa only [hji] using h.symm)⟩

theorem axisMeshOn_empty (f : Level → ℝ) (origin width : ℝ) (hw : 0 < width) :
    AxisMeshOn ∅ f origin width (axisMesh ∅ f origin width) := by
  simp [AxisMeshOn, axisMesh_empty, OrderedParts, listedParts, OwnedEnds,
    lowerEnd, upperEnd, AxisThreshold, MonotoneOn, hw]

private theorem axisMeshPoints_card_le (hull : Set Level) (f : Level → ℝ) (origin width : ℝ) :
    (axisMeshPoints hull f origin width).card ≤
      (axisLatticeIndices (f (sInf hull)) (f (sSup hull)) origin width).card + 2 := by
  simp only [axisMeshPoints, Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply,
    Finset.image_image]
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right Finset.card_image_le _

private theorem axisMesh_fiber_stays_in_right_cell {hull : Set Level} {f : Level → ℝ}
    {origin width : ℝ} {q u : Level} (hc : IsCompact hull) (hi : OrdConnected hull)
    (hn : hull.Nonempty) (hcont : ContinuousOn f hull) (hmon : MonotoneOn f hull) (hw : 0 < width)
    (hq : AxisThreshold hull f origin width q) (hu : u ∈ axisMeshPoints hull f origin width)
    (hqu : q < u) : ∀ x ∈ hull, f x = f q → x ∈ ownedLevels (axisMeshCell (sSup hull) q u) := by
  have hfv : f q < f u := by
    rcases (mem_axisMeshPoints_iff hc hi hn hcont hmon hw).1 hu with rfl | rfl | hth
    · exact (hqu.not_ge (sInf_le hq.1)).elim
    · obtain ⟨_, k, he, _, ⟨y, hy, hyv⟩, _⟩ := hq
      exact (he ▸ hyv).trans_le (hmon hy (hc.sSup_mem hn) (le_sSup hy))
    · have hle := hmon hq.1 hth.1 hqu.le
      apply lt_of_le_of_ne hle
      intro hfv
      exact hqu.not_ge (by
        rw [axisThreshold_eq_fiber_sInf hth, ← hfv, ← axisThreshold_eq_fiber_sInf hq])
  intro x hx hfx
  have hux : x < u := by
    by_contra! hle
    exact hfv.not_ge (hfx ▸ hmon (axisMeshPoints_subset_hull hc hi hn hcont hmon hw hu) hx hle)
  have hqx : q ≤ x := by
    obtain ⟨_, k, he, _, _, hleast⟩ := hq
    exact hleast x hx (hfx.trans he)
  rw [axisMeshCell_ownedLevels hqu.le]
  split
  · exact ⟨hqx,hux.le⟩
  · exact ⟨hqx,hux⟩

private theorem axisMesh_width_of_adjacent {hull : Set Level} {f : Level → ℝ} {origin width : ℝ}
    {x y : Level} (hc : IsCompact hull) (hi : OrdConnected hull) (hn : hull.Nonempty)
    (hcont : ContinuousOn f hull) (hmon : MonotoneOn f hull) (hw : 0 < width)
    (hx : x ∈ hull) (hy : y ∈ hull)
    (hbetween : ∀ q ∈ Ioo x y, q ∉ axisMeshPoints hull f origin width) : f y - f x ≤ width := by
  by_contra! hwide
  obtain ⟨k, hlo, hhi⟩ := Geometry.exists_lattice_between_of_width_lt (origin := origin) hw hwide
  let q := sInf {p ∈ hull | f p = origin + (k : ℝ) * width}
  obtain ⟨hq, hval⟩ := axisThreshold_exists_of_lattice hc hi hn hcont k
    ((hmon (hc.sInf_mem hn) hx (sInf_le hx)).trans_lt hlo)
    (hhi.trans_le (hmon hy (hc.sSup_mem hn) (le_sSup hy)))
  change AxisThreshold hull f origin width q at hq
  change f q = origin + (k : ℝ) * width at hval
  have hxq : x < q := by
    by_contra! hxq
    exact hlo.not_ge (hval ▸ hmon hq.1 hx hxq)
  have hqy : q < y := by
    by_contra! hqy
    exact hhi.not_ge (hval ▸ hmon hy hq.1 hqy)
  exact hbetween q ⟨hxq,hqy⟩ ((mem_axisMeshPoints_iff hc hi hn hcont hmon hw).2 (Or.inr (Or.inr hq)))

theorem axisMeshOn_singleton (q : Level) (f : Level → ℝ) (origin width : ℝ) (hw : 0 < width) :
    AxisMeshOn {q} f origin width (axisMesh {q} f origin width) := by
  let c : OwnedInterval := ⟨q,q,le_rfl,true,true⟩
  have hcell : ownedLevels c = {q} := by
    have h : axisMeshCell q q q = c := by simp [axisMeshCell, c]
    rw [← h, axisMeshCell_ownedLevels le_rfl]
    simp
  have hnoth : ∀ z, ¬AxisThreshold {q} f origin width z := by
    intro z h
    obtain ⟨_, k, _, ⟨x,hx,hxl⟩, ⟨y,hy,hyu⟩, _⟩ := h
    rw [mem_singleton_iff.1 hx] at hxl
    rw [mem_singleton_iff.1 hy] at hyu
    exact (hxl.trans hyu).false
  have hl (p : Level) : lowerEnd {q} p ↔ p = q := by
    simp [compact_lowerEnd_iff isCompact_singleton (singleton_nonempty q)]
  have hu (p : Level) : upperEnd {q} p ↔ p = q := by
    simp [compact_upperEnd_iff isCompact_singleton (singleton_nonempty q)]
  rw [axisMesh_singleton]
  change AxisMeshOn {q} f origin width [c]
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MonotoneOn]
  · simp only [List.map_cons, List.map_nil, hcell]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hp' : p = {q} := List.mem_singleton.1 hp
      subst p
      refine ⟨singleton_ne_empty _, ?_⟩
      intro x hx y hy z ⟨hlz, huz⟩
      rw [mem_singleton_iff.1 hx] at hlz
      rw [mem_singleton_iff.1 hy] at huz
      exact mem_singleton_iff.2 (le_antisymm huz hlz)
    · intro i j h
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact (h (Fin.ext (by omega))).elim
    · intro i j h
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact (h.ne (Fin.ext (by omega))).elim
  · simp [listedParts, hcell]
  · intro p
    simp [OwnedEnds, c, hl, hu, hnoth]
  · intro p hp
    exact (hnoth p hp).elim
  · intro z hz
    have hz' : z = c := by simpa using hz
    subst z
    simp [c, hu, hw.le]

theorem extractionAxisMesh : ExtractionAxisMeshV2Statement := by
  intro hull f origin width hc hi hcont hmon hw
  have hbudget : 0 ≤ max 0 (f (sSup hull) - f (sInf hull)) / width :=
    div_nonneg (le_max_left _ _) hw.le
  by_cases hEmpty : hull = ∅
  · subst hull
    refine ⟨axisMeshOn_empty f origin width hw, ?_⟩
    rw [axisMesh_empty, List.length_nil, Nat.cast_zero]
    exact add_nonneg (by norm_num) hbudget
  have hn : hull.Nonempty := Set.nonempty_iff_ne_empty.2 hEmpty
  let a := sInf hull
  let b := sSup hull
  have hHull : hull = Icc a b := axis_hull_eq_Icc hc hi hn
  have ha : a ∈ hull := hc.sInf_mem hn
  have hb : b ∈ hull := hc.sSup_mem hn
  by_cases hEqual : a = b
  · have he : hull = {a} := by simpa [← hEqual] using hHull
    have hm : AxisMeshOn {a} f origin width (axisMesh {a} f origin width) :=
      axisMeshOn_singleton a f origin width hw
    refine ⟨he.symm ▸ hm, ?_⟩
    have h : (axisMesh hull f origin width).length = 1 := by simp [he, axisMesh_singleton]
    rw [h]
    linarith
  let cuts := axisMeshPoints hull f origin width
  let points := cuts.sort (· ≤ ·)
  have hOrder : points.Pairwise (· < ·) := (Finset.sortedLT_sort cuts).pairwise
  have hPoints (x : Level) : x ∈ points ↔ x ∈ cuts := Finset.mem_sort _
  have haC : a ∈ cuts := by simp [a, cuts, axisMeshPoints]
  have hbC : b ∈ cuts := by simp [b, cuts, axisMeshPoints]
  have hSize : 2 ≤ points.length := by
    have hsub : ({a,b} : Finset Level) ⊆ cuts := by
      intro c hc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      exact hc'.elim (fun h => h ▸ haC) (fun h => h ▸ hbC)
    have h := Finset.card_le_card hsub
    rw [Finset.card_pair hEqual] at h
    simpa [points] using h
  have hP (j : ℕ) (hj : j < points.length) : points[j] ∈ hull :=
    axisMeshPoints_subset_hull hc hi hn hcont hmon hw ((hPoints _).1 (List.getElem_mem hj))
  have hFirst : (points[0]'(by omega)) = a := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 ((hPoints a).2 haC)
    exact le_antisymm (he ▸ axisPoints_get_le hOrder (by omega) hj (Nat.zero_le j))
      (sInf_le (hP 0 (by omega)))
  have hLast : points[points.length-1]'(by omega) = b := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 ((hPoints b).2 hbC)
    exact le_antisymm (le_sSup (hP _ (by omega)))
      (he ▸ axisPoints_get_le hOrder hj (by omega) (show j ≤ points.length-1 by omega))
  have hMesh : axisMesh hull f origin width = axisZip points b := by
    have h' : sInf hull ≠ sSup hull := hEqual
    simp [axisMesh, hEmpty, h', axisZip, points, cuts, b]
  rw [hMesh]
  constructor
  · refine ⟨hw, hmon, axisZip_ordered hOrder (by omega) hLast,
      (axisZip_cover hSize hOrder hFirst hLast).trans hHull.symm, ?_, ?_, ?_⟩
    · intro q
      change OwnedEnds _ q ↔ lowerEnd hull q ∨ upperEnd hull q ∨ AxisThreshold hull f origin width q
      rw [axisZip_ends_iff hSize hOrder, hPoints, mem_axisMeshPoints_iff hc hi hn hcont hmon hw,
        compact_lowerEnd_iff hc hn, compact_upperEnd_iff hc hn]
    · intro q hq
      have hqC : q ∈ cuts := (mem_axisMeshPoints_iff hc hi hn hcont hmon hw).2 (Or.inr (Or.inr hq))
      obtain ⟨j,hj,hjq⟩ := List.mem_iff_getElem.1 ((hPoints q).2 hqC)
      have hjs : j+1 < points.length := by
        by_contra! h
        have hjlast : j = points.length - 1 := by omega
        have hqb : q = b := hjq.symm.trans (by simpa only [hjlast] using hLast)
        exact ((axisThreshold_interior hc hmon hq).2).ne hqb
      have hjlt := axisPoints_get_lt hOrder hj hjs (Nat.lt_succ_self j)
      refine ⟨_, axisZip_cell_mem hjs,
        (axisZip_get_lo_hi hOrder hjs).1.trans hjq, ?_⟩
      have hRight : points[j+1] ∈ cuts := (hPoints _).1 (List.getElem_mem hjs)
      have hpair := axisMesh_fiber_stays_in_right_cell hc hi hn hcont hmon hw hq hRight
        (hjq ▸ hjlt)
      simpa only [hjq] using hpair
    · intro c hC
      obtain ⟨i, he, rfl⟩ := axisZip_mem_to_index hC
      have hei : i < points.length := by omega
      have h := axisZip_get_lo_hi (last := b) hOrder he
      have hp := axisPoints_get_lt hOrder hei he (Nat.lt_succ_self i)
      have hBetween : ∀ q ∈ Ioo points[i] points[i+1], q ∉ cuts := by
        intro q hq hq'
        exact axisZip_not_between hOrder he hq ((hPoints _).2 hq')
      refine ⟨h.2.2.1, ?_, ?_, ?_, ?_⟩
      · rw [h.2.2.2, compact_upperEnd_iff hc hn, h.2.1]
      · rw [h.1, h.2.1]
        exact fun h => (hp.ne h).elim
      · rw [h.1, h.2.1]
        intro q hq hq'
        apply hBetween q hq
        rw [mem_axisMeshPoints_iff hc hi hn hcont hmon hw]
        simpa only [compact_lowerEnd_iff hc hn, compact_upperEnd_iff hc hn] using hq'
      · rw [h.1, h.2.1]
        exact axisMesh_width_of_adjacent hc hi hn hcont hmon hw (hP _ hei) (hP _ he) hBetween
  · rw [axisZip_length]
    have hc' := axisMeshPoints_card_le hull f origin width
    have hnat : points.length - 1 ≤
        (axisLatticeIndices (f (sInf hull)) (f (sSup hull)) origin width).card + 1 := by
      have hp : points.length = cuts.card := Finset.length_sort _
      change cuts.card ≤ _ at hc'
      omega
    have hreal := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at hreal
    linarith [Geometry.axisLatticeIndices_card_le (f (sInf hull)) (f (sSup hull)) origin width hw]

end SKUpper
