module
public import FRSB.FiniteSchemeRepresentation

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Paper FRSB SpinGlass.Targets
open scoped Classical Topology

namespace SKUpper

private theorem mesh_card_pos (S : Finset Overlap) (h0 : FRSB.overlapZero ∈ S) : 0 < S.card :=
  Finset.card_pos.mpr ⟨_, h0⟩

private def meshNode (S : Finset Overlap) : Fin S.card ↪o Overlap :=
  S.orderEmbOfFin rfl

private theorem meshNode_enumerates (S : Finset Overlap) (q : Overlap) (hq : q ∈ S) :
    ∃ i : Fin S.card, meshNode S i = q := by
  let e := S.orderIsoOfFin rfl
  refine ⟨e.symm ⟨q,hq⟩, ?_⟩
  change (e (e.symm ⟨q,hq⟩)).val = q
  simp

private theorem meshNode_zero (S : Finset Overlap) (h0 : FRSB.overlapZero ∈ S) :
    meshNode S ⟨0,mesh_card_pos S h0⟩ = FRSB.overlapZero := by
  obtain ⟨i,hi⟩ := meshNode_enumerates S _ h0
  have h := (meshNode S).monotone (show (⟨0,mesh_card_pos S h0⟩ : Fin S.card) ≤ i from Nat.zero_le _)
  rw [hi] at h
  apply Subtype.ext
  exact le_antisymm h (meshNode S _).property.1

private theorem meshNode_last (S : Finset Overlap)
    (h0 : FRSB.overlapZero ∈ S) (h1 : FRSB.overlapOne ∈ S) :
    meshNode S ⟨S.card-1,by have := mesh_card_pos S h0; omega⟩ = FRSB.overlapOne := by
  obtain ⟨i,hi⟩ := meshNode_enumerates S _ h1
  have hle : i.val ≤ S.card - 1 := by have := i.isLt; omega
  have h := (meshNode S).monotone (show i ≤
    (⟨S.card-1,by have := mesh_card_pos S h0; omega⟩ : Fin S.card) from hle)
  rw [hi] at h
  apply Subtype.ext
  exact le_antisymm (meshNode S _).property.2 h

private def meshOverlap (S : Finset Overlap) (h0 : FRSB.overlapZero ∈ S) (i : ℕ) : ℝ :=
  meshNode S ⟨min (i-1) (S.card-1), by have := mesh_card_pos S h0; omega⟩

private theorem meshOverlap_mono (S : Finset Overlap) (h0 : FRSB.overlapZero ∈ S) :
    Monotone (meshOverlap S h0) := by
  intro p q hpq
  exact (meshNode S).monotone (min_le_min_right _ (Nat.sub_le_sub_right hpq 1))

private theorem meshOverlap_at_index (S : Finset Overlap) (h0 : FRSB.overlapZero ∈ S)
    (i : Fin S.card) : meshOverlap S h0 (i.val+1) = (meshNode S i : ℝ) := by
  unfold meshOverlap
  have hi : i.val ≤ S.card-1 := by have := i.isLt; omega
  simp [hi]

private theorem meshOverlap_top (S : Finset Overlap)
    (h0 : FRSB.overlapZero ∈ S) (h1 : FRSB.overlapOne ∈ S) {i : ℕ} (hi : S.card ≤ i) :
    meshOverlap S h0 i = 1 := by
  unfold meshOverlap
  have hm : min (i-1) (S.card-1) = S.card-1 := min_eq_right (by omega)
  simp only [hm]
  simpa [FRSB.overlapOne] using congrArg (fun q : Overlap => (q : ℝ)) (meshNode_last S h0 h1)

private def meshMass (μ : ParisiMeasure) (S : Finset Overlap)
    (h0 : FRSB.overlapZero ∈ S) (i : ℕ) : ℝ :=
  if i = 0 then 0 else parisiCDF μ (meshOverlap S h0 i)

private theorem meshMass_mono (μ : ParisiMeasure) (S : Finset Overlap)
    (h0 : FRSB.overlapZero ∈ S) : Monotone (meshMass μ S h0) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · simp [hj]
    · simp [meshMass, hj, parisiCDF_nonneg]
  · have hj : j ≠ 0 := by omega
    simpa only [meshMass, ite_eq_right hi, ite_eq_right hj] using
      parisiCDF_monotone μ (meshOverlap_mono S h0 hij)

private def finiteParisiMeshScheme (μ : ParisiMeasure) (S : Finset Overlap)
    (h0 : FRSB.overlapZero ∈ S) (h1 : FRSB.overlapOne ∈ S) : RSBScheme S.card where
  q := meshOverlap S h0
  q_zero := by
    simpa [meshOverlap, FRSB.overlapZero] using
      congrArg (fun q : Overlap => (q : ℝ)) (meshNode_zero S h0)
  q_top := meshOverlap_top S h0 h1 (by omega)
  q_mono := fun i _ => meshOverlap_mono S h0 (Nat.le_succ i)
  m := meshMass μ S h0
  m_zero := by simp [meshMass]
  m_top := by
    simp only [meshMass, show S.card+1 ≠ 0 by omega, ite_false]
    rw [meshOverlap_top S h0 h1 (by omega)]
    exact parisiCDF_eq_one_of_one_le μ le_rfl
  m_mono := fun i _ => meshMass_mono μ S h0 (Nat.le_succ i)

private theorem finiteParisiMeshScheme_has_node (μ : ParisiMeasure) (S : Finset Overlap)
    (h0 : FRSB.overlapZero ∈ S) (h1 : FRSB.overlapOne ∈ S) {q : Overlap} (hq : q ∈ S) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ S.card ∧ (finiteParisiMeshScheme μ S h0 h1).q i = (q : ℝ) := by
  obtain ⟨i,hi⟩ := meshNode_enumerates S q hq
  refine ⟨i.val+1,by omega,i.isLt,?_⟩
  change meshOverlap S h0 (i.val+1) = _
  rw [meshOverlap_at_index, hi]

private theorem meshCDF_cell (μ : ParisiMeasure) (S : Finset Overlap)
    (hS : (μ : Measure Overlap).support ⊆ (S : Set Overlap))
    (i : Fin S.card) (hi : i.val+1 < S.card) {t : ℝ}
    (ht : t ∈ Ico (meshNode S i : ℝ) (meshNode S ⟨i.val+1,hi⟩ : ℝ)) :
    parisiCDF μ t = parisiCDF μ (meshNode S i : ℝ) := by
  have he : {q : Overlap | (q : ℝ) ≤ t} =ᵐ[(μ : Measure Overlap)]
      {q : Overlap | (q : ℝ) ≤ (meshNode S i : ℝ)} := by
    filter_upwards [(μ : Measure Overlap).support_mem_ae] with q hq
    obtain ⟨j,hj⟩ := meshNode_enumerates S q (hS hq)
    apply propext
    refine ⟨fun hqt => ?_,fun hqi => hqi.trans ht.1⟩
    by_contra hn
    have hij : i < j := (meshNode S).lt_iff_lt.mp (by rw [hj]; exact lt_of_not_ge hn)
    have hnext : (⟨i.val+1,hi⟩ : Fin S.card) ≤ j := Nat.succ_le_of_lt hij
    have hm := (meshNode S).monotone hnext
    rw [hj] at hm
    have hmR : (meshNode S ⟨i.val+1,hi⟩ : ℝ) ≤ (q : ℝ) := hm
    exact ht.2.not_ge (hmR.trans hqt)
  unfold parisiCDF
  rw [measure_congr he]

private theorem parisiSchemeMeasure_finiteParisiMeshScheme (μ : ParisiMeasure) (S : Finset Overlap)
    (h0 : FRSB.overlapZero ∈ S) (h1 : FRSB.overlapOne ∈ S)
    (hS : (μ : Measure Overlap).support ⊆ (S : Set Overlap)) :
    parisiSchemeMeasure (finiteParisiMeshScheme μ S h0 h1) = μ := by
  apply FRSB.eq_of_parisiCDF_ae_eq
  apply Eventually.of_forall
  intro t
  by_cases ht0 : t < 0
  · rw [parisiCDF_eq_zero_of_lt_zero _ ht0, parisiCDF_eq_zero_of_lt_zero _ ht0]
  by_cases ht1 : 1 ≤ t
  · rw [parisiCDF_eq_one_of_one_le _ ht1, parisiCDF_eq_one_of_one_le _ ht1]
  let A : Finset (Fin S.card) := Finset.univ.filter (fun i => (meshNode S i : ℝ) ≤ t)
  have hA : A.Nonempty := by
    refine ⟨⟨0,mesh_card_pos S h0⟩,?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [meshNode_zero S h0]
    exact le_of_not_gt ht0
  let i := A.max' hA
  have hit : (meshNode S i : ℝ) ≤ t := (Finset.mem_filter.mp (A.max'_mem hA)).2
  have hi : i.val+1 < S.card := by
    by_contra hn
    have hv : i.val = S.card-1 := by
      have := i.isLt
      omega
    have he : i = ⟨S.card-1,by have := mesh_card_pos S h0; omega⟩ := Fin.ext hv
    rw [he, meshNode_last S h0 h1] at hit
    exact ht1 hit
  have hnxt : t < (meshNode S ⟨i.val+1,hi⟩ : ℝ) := by
    by_contra hn
    have hjA : (⟨i.val+1,hi⟩ : Fin S.card) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hn⟩
    have hj := A.le_max' _ hjA
    change i.val+1 ≤ i.val at hj
    omega
  have hcell : t ∈ Ico ((finiteParisiMeshScheme μ S h0 h1).q (i.val+1))
      ((finiteParisiMeshScheme μ S h0 h1).q (i.val+1+1)) := by
    change t ∈ Ico (meshOverlap S h0 (i.val+1)) (meshOverlap S h0 (i.val+1+1))
    rw [meshOverlap_at_index, meshOverlap_at_index S h0 ⟨i.val+1,hi⟩]
    exact ⟨hit,hnxt⟩
  rw [parisiCDF_scheme_cell (finiteParisiMeshScheme μ S h0 h1) (by have := i.isLt; omega) hcell]
  change meshMass μ S h0 (i.val+1) = _
  simp only [meshMass, show i.val+1 ≠ 0 by omega, ite_false, meshOverlap_at_index]
  exact (meshCDF_cell μ S hS i hi ⟨hit,hnxt⟩).symm

theorem exists_finiteParisiScheme_with_nodes (μ : ParisiMeasure)
    (hμ : (μ : Measure Overlap).support.Finite) (J : Finset Overlap) :
    ∃ k, ∃ s : RSBScheme k, parisiSchemeMeasure s = μ ∧
      ∀ q ∈ J, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ s.q i = (q : ℝ) := by
  let S := insert FRSB.overlapZero (insert FRSB.overlapOne (hμ.toFinset ∪ J))
  have h0 : FRSB.overlapZero ∈ S := by simp [S]
  have h1 : FRSB.overlapOne ∈ S := by simp [S]
  have hS : (μ : Measure Overlap).support ⊆ (S : Set Overlap) := by
    intro q hq
    change q ∈ S
    simp [S, hq]
  refine ⟨S.card, finiteParisiMeshScheme μ S h0 h1,
    parisiSchemeMeasure_finiteParisiMeshScheme μ S h0 h1 hS, ?_⟩
  exact fun q hq => finiteParisiMeshScheme_has_node μ S h0 h1 (by simp [S,hq])

theorem exists_finiteParisiScheme_between_nodes (μ : ParisiMeasure)
    (hμ : (μ : Measure Overlap).support.Finite) (q r : Overlap) (hqr : q ≤ r) :
    ∃ k, ∃ s : RSBScheme k, ∃ i j : ℕ, parisiSchemeMeasure s = μ ∧
      1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ s.q i = (q : ℝ) ∧ s.q j = (r : ℝ) := by
  obtain ⟨k,s,hμs,hNodes⟩ := exists_finiteParisiScheme_with_nodes μ hμ {q,r}
  obtain ⟨i,hi0,hik,hi⟩ := hNodes q (by simp)
  by_cases h : q = r
  · exact ⟨k,s,i,i,hμs,hi0,le_rfl,hik,hi,by simpa only [h] using hi⟩
  obtain ⟨j,_,hjk,hj⟩ := hNodes r (by simp)
  refine ⟨k,s,i,j,hμs,hi0,?_,hjk,hi,hj⟩
  by_contra hji
  have hm : s.q j ≤ s.q i := s.q_mono' i (by omega) j (by omega)
  rw [hi,hj] at hm
  apply h
  apply Subtype.ext
  exact le_antisymm (show (q : ℝ) ≤ (r : ℝ) from hqr) hm

end SKUpper
