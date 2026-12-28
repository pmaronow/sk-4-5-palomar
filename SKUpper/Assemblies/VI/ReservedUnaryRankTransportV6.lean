module
public import SKUpper.Marked.SubdivisionAddresses
public import SKUpper.Marked.GenealogyRanks

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper.Subdivision

def dropRankChoiceV6 {v : ℕ} (i : Fin (v+1)) : AddressChoice (v+1) → AddressChoice v
  | .inl j => .inl (i.predAbove j)
  | .inr (j,w) => .inr (i.predAbove j,w)

theorem measurable_dropRankChoiceV6 {v : ℕ} (i : Fin (v+1)) :
    Measurable (dropRankChoiceV6 i) := by
  let drop : Fin (v+2) → Fin (v+1) := i.predAbove
  have hd : Measurable drop := measurable_of_finite drop
  exact (measurable_inl.comp hd).sumElim
    (measurable_inr.comp ((hd.comp measurable_fst).prodMk measurable_snd))

private def rankFiber {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) : Set ℝ :=
  {w | legalAddress T (i,freeQuantile D w)}

private theorem rankFiber_measurable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) : MeasurableSet (rankFiber D T i) := by
  change MeasurableSet ((freeQuantile D) ⁻¹' ({T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i)))
  exact QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
    ((measurableSet_singleton (T.level i)).union measurableSet_Ioo)

private def rankContribution {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (j : Fin (v+1)) :
    Measure (AddressChoice v) :=
  ENNReal.ofReal (((outgoingCount T j : ℝ)-1) * cdf D (T.level j)) • Measure.dirac (.inl j) +
    ((freeRanks D.s).restrict (rankFiber D T j)).map (fun w => .inr (j,w))

private theorem mem_rankFiber_pivot {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (i : Fin (v+1))
    (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i) (w : ℝ) :
    w ∈ rankFiber D (skeleton T i q lo hi) (pivot i) ↔
      freeQuantile D w = q ∨ freeQuantile D w ∈ Ioo (T.level (T.parent i)) q := by
  simp only [rankFiber, mem_ofPred_eq, legalAddress, skeleton, level_pivot, parent_pivot, level_keep]

private theorem mem_rankFiber_child {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (i : Fin (v+1))
    (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i) (w : ℝ) :
    w ∈ rankFiber D (skeleton T i q lo hi) (keep i i) ↔
      freeQuantile D w = T.level i ∨ freeQuantile D w ∈ Ioo q (T.level i) := by
  simp only [rankFiber, mem_ofPred_eq, legalAddress, skeleton, level_pivot, parent_keep,
    ite_true, level_keep]

private theorem rankHalfUnion {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (i : Fin (v+1))
    (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i) :
    rankFiber D (skeleton T i q lo hi) (pivot i) ∪
      rankFiber D (skeleton T i q lo hi) (keep i i) = rankFiber D T i := by
  ext w
  simp only [mem_union, mem_rankFiber_pivot, mem_rankFiber_child]
  let r := freeQuantile D w
  change ((r = q ∨ T.level (T.parent i) < r ∧ r < q) ∨
    (r = T.level i ∨ q < r ∧ r < T.level i)) ↔
    (r = T.level i ∨ T.level (T.parent i) < r ∧ r < T.level i)
  constructor
  · rintro ((eq | ⟨hl,hu⟩) | (eq | ⟨hl,hu⟩))
    · rw [eq]
      exact Or.inr ⟨lo,hi⟩
    · exact Or.inr ⟨hl,hu.trans hi⟩
    · exact Or.inl eq
    · exact Or.inr ⟨lo.trans hl,hu⟩
  · rintro (eq | ⟨hl,hu⟩)
    · exact Or.inr (Or.inl eq)
    · rcases lt_trichotomy r q with low | eq | high
      · exact Or.inl (Or.inr ⟨hl,low⟩)
      · exact Or.inl (Or.inl eq)
      · exact Or.inr (Or.inr ⟨high,hu⟩)

private theorem rankHalfDisjoint {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (i : Fin (v+1))
    (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i) :
    Disjoint (rankFiber D (skeleton T i q lo hi) (pivot i))
      (rankFiber D (skeleton T i q lo hi) (keep i i)) := by
  rw [Set.disjoint_left]
  intro w low high
  let r := freeQuantile D w
  rw [mem_rankFiber_pivot] at low
  rw [mem_rankFiber_child] at high
  have hlow : r ≤ q := low.elim (fun e => e.le) (fun h => h.2.le)
  have hhigh : q < freeQuantile D w := high.elim (fun e => by rw [e]; exact hi) And.left
  exact hhigh.not_ge hlow

theorem addressRankMeasure_dropSubdivisionV6 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i) :
    (addressRankMeasure D (skeleton T i q lo hi)).map (dropRankChoiceV6 i) = addressRankMeasure D T := by
  let J := skeleton T i q lo hi
  let g := dropRankChoiceV6 i
  let C := fun j : Fin (v+1) => rankContribution D T j
  let V := fun j : Fin (v+2) => (rankContribution D J j).map g
  let μ := freeRanks D.s
  let tag (j : Fin (v+1)) (w : ℝ) : AddressChoice v := .inr (j,w)
  have hg : Measurable g := measurable_dropRankChoiceV6 i
  have htag (j : Fin (v+1)) : Measurable (tag j) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hlevel (j : Fin (v+1)) : J.level (keep i j) = T.level j := level_keep T i q j
  have hav (j : Fin (v+2)) : V j =
      ENNReal.ofReal (((outgoingCount J j : ℝ)-1) * cdf D (J.level j)) •
        Measure.dirac (.inl (i.predAbove j)) +
      (μ.restrict (rankFiber D J j)).map (tag (i.predAbove j)) := by
    unfold V rankContribution
    have hm : Measurable (fun w : ℝ => (Sum.inr (j,w) : AddressChoice (v+1))) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg,
      Measure.map_map hg hm]
    rfl
  have hdropP : i.predAbove (pivot i) = i := Fin.predAbove_castSucc_of_le i i le_rfl
  have hzero : V (pivot i) = (μ.restrict (rankFiber D J (pivot i))).map (tag i) := by
    rw [hav, outgoing_pivot T i q lo hi, hdropP]
    simp
  have pivotPlus : V (pivot i) + V (keep i i) = C i := by
    rw [hzero, hav, Fin.predAbove_succAbove, outgoing_keep T i q lo hi, hlevel]
    change _ = _ + (μ.restrict (rankFiber D T i)).map (tag i)
    rw [← add_assoc, add_comm ((μ.restrict (rankFiber D J (pivot i))).map (tag i)),
      add_assoc, ← Measure.map_add _ _ (htag i),
      ← Measure.restrict_union (rankHalfDisjoint D T i q lo hi)
        (rankFiber_measurable D J _), rankHalfUnion D T i q lo hi]
  have other (j : Fin (v+1)) (hj : j ≠ i) : V (keep i j) = C j := by
    rw [hav, Fin.predAbove_succAbove, outgoing_keep T i q lo hi, hlevel]
    have eq : rankFiber D J (keep i j) = rankFiber D T j := by
      ext w
      change legalAddress J (keep i j,freeQuantile D w) ↔ legalAddress T (j,freeQuantile D w)
      simp [legalAddress, J, skeleton, parent_keep, hj, level_keep]
    rw [eq]
    rfl
  change (∑ j : Fin (v+2), rankContribution D J j).map g = ∑ j : Fin (v+1), C j
  rw [Measure.map_finset_sum' hg.aemeasurable]
  change (∑ j : Fin (v+2), V j) = _
  rw [Fin.sum_univ_succAbove V (pivot i),
    ← Finset.sum_erase_add _ (f := fun j => V (keep i j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (f := C) (Finset.mem_univ i)]
  have hs : (∑ j ∈ (Finset.univ.erase i), V (keep i j)) = ∑ j ∈ (Finset.univ.erase i), C j :=
    Finset.sum_congr rfl fun j hj => other j (Finset.ne_of_mem_erase hj)
  rw [hs, ← pivotPlus]
  ac_rfl

theorem ae_choiceAddressLevel_dropSubdivisionV6 {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i) :
    ∀ᵐ b ∂addressRankMeasure D (skeleton T i q lo hi),
      (choiceAddress D T (dropRankChoiceV6 i b)).2 =
        (choiceAddress D (skeleton T i q lo hi) b).2 := by
  let J := skeleton T i q lo hi
  let old := fun b => (choiceAddress D T (dropRankChoiceV6 i b)).2
  let new := fun b => (choiceAddress D J b).2
  have hOld : Measurable old :=
    measurable_snd.comp ((measurable_choiceAddress D T).comp (measurable_dropRankChoiceV6 i))
  have hNew : Measurable new := measurable_snd.comp (measurable_choiceAddress D J)
  change ∀ᵐ b ∂∑ j : Fin (v+2), rankContribution D J j, old b = new b
  rw [ae_finsetSum_measure_iff]
  intro j _
  rw [rankContribution, ae_add_measure_iff]
  constructor
  · by_cases h : j = pivot i
    · subst j
      rw [outgoing_pivot T i q lo hi]
      simp
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq h
      apply Measure.ae_smul_measure
      apply (ae_dirac_iff (measurableSet_eq_fun hOld hNew)).2
      change T.level (i.predAbove (keep i a)) = J.level (keep i a)
      rw [Fin.predAbove_succAbove]
      exact (level_keep T i q a).symm
  · have hm : Measurable (fun w : ℝ => (Sum.inr (j,w) : AddressChoice (v+1))) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun hOld hNew)]
    exact .of_forall fun _ => rfl

end SKUpper.Subdivision
