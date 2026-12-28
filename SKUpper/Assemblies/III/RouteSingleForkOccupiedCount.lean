module
public import SKUpper.Marked.NativeScheduledRows
public import SKUpper.Marked.NativeScheduleSeeds
import all SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem valid_sample_iff {D : Trial} {k : ℕ} {H : HistoryTree k}
    (s : MoveSlot H.vertices k) (w : ℝ × ℝ) :
    s.valid D H.skeleton w ↔ ReservedMoveLegalV4 D H (s.sample w) := by
  cases s <;> rfl

private theorem occupied_first_size {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)
    (h : J.occupied.Nonempty) :
    J.firstCell.output.ref.vertices ≤ singleForkFamily.ref.vertices + 4 ∧
      J.firstCell.template.arity ≤ 4 := by
  obtain ⟨_, p, hp, _⟩ := h
  let R := J.firstCell.ref
  let H := singleForkFamily.history R.val.1
  let u := J.left.sample R.val.2
  have hfirst : (J.left.sample p.val.1.val.2).coefficient D
      (singleForkFamily.history p.val.1.val.1).skeleton ≠ 0 := by
    intro hz
    apply hp.2.2
    simp only [RowIndex.coefficient, hz, zero_mul]
  have hv : J.left.valid D (singleForkFamily.history p.val.1.val.1).skeleton p.val.1.val.2 :=
    (valid_sample_iff _ _).mpr (legal_of_moveWeight_ne _ _ hfirst)
  have href : J.left.valid D H.skeleton R.val.2 :=
    (sameDecision _ _ (congrArg Prod.fst (R.property.trans p.val.1.property.symm))).mpr hv
  have hvertices := legalAppendVertex_le (choices 2 H) (g 2 H) u
    ((valid_sample_iff _ _).mp href)
  change J.firstCell.output.ref.vertices + 1 ≤ singleForkFamily.ref.vertices + 1 + 4 at hvertices
  refine ⟨by omega, ?_⟩
  exact appendArity_le J.firstCell.template

abbrev SingleForkRowEnvelope :=
  let v := singleForkFamily.ref.vertices
  MoveSlot v 2 × MovePattern v ×
    (Σ t : Fin (v + 5), Σ k : Fin 5, MoveSlot t.val k.val × MovePattern t.val)

def singleForkOccupiedRowBound : ℕ := Fintype.card SingleForkRowEnvelope

private def occupiedRowCode {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : {J : RowIndex choices singleForkFamily // J.occupied.Nonempty}) :
    SingleForkRowEnvelope :=
  let h := occupied_first_size g J.val J.property
  (J.val.left, J.val.first.val, ⟨⟨J.val.firstCell.output.ref.vertices, by omega⟩,
    ⟨⟨J.val.firstCell.template.arity, by omega⟩, J.val.right, J.val.second.val⟩⟩)

private theorem occupiedRowCode_injective {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) : Function.Injective (occupiedRowCode g) := by
  rintro ⟨⟨l, f, r, s⟩, ha⟩ ⟨⟨l', f', r', s'⟩, hb⟩ h
  have hl : l = l' := congrArg Prod.fst h
  subst l'
  have hf : f = f' := Subtype.ext (congrArg (fun e : SingleForkRowEnvelope => e.2.1) h)
  subst f'
  have hs := congrArg (fun e : SingleForkRowEnvelope => e.2.2) h
  dsimp only [occupiedRowCode] at hs
  have hr : (r, s.val) = (r', s'.val) :=
    eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)).2
  have hright : r = r' := congrArg Prod.fst hr
  subst r'
  have hsecond : s = s' := Subtype.ext (congrArg Prod.snd hr)
  subst s'
  rfl

theorem singleForkOccupiedRowIndex_card {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) :
    Nat.card {J : RowIndex choices singleForkFamily // J.occupied.Nonempty} ≤
      singleForkOccupiedRowBound := by
  classical
  let _ := Fintype.ofFinite {J : RowIndex choices singleForkFamily // J.occupied.Nonempty}
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ (occupiedRowCode_injective g)

private def nativeRowIndex {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices) :
    Fin (scheduledRows choices g singleForkFamily).rowCount ≃ RowIndex choices singleForkFamily := by
  let _ := Fintype.ofFinite (RowIndex choices singleForkFamily)
  exact (Fintype.equivFin (RowIndex choices singleForkFamily)).symm

def singleForkOccupiedRows {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices) :
    Finset (Fin (scheduledRows choices g singleForkFamily).rowCount) :=
  Finset.univ.filter (fun i => ((scheduledRows choices g singleForkFamily).cell i).occupied.Nonempty)

theorem mem_singleForkOccupiedRows {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (i : Fin (scheduledRows choices g singleForkFamily).rowCount) :
    i ∈ singleForkOccupiedRows choices g ↔
      ((scheduledRows choices g singleForkFamily).cell i).occupied.Nonempty := by
  simp [singleForkOccupiedRows]

theorem singleForkOccupiedRows_card {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices) :
    (singleForkOccupiedRows choices g).card ≤ singleForkOccupiedRowBound := by
  let O := singleForkOccupiedRows choices g
  let T := {J : RowIndex choices singleForkFamily // J.occupied.Nonempty}
  let _ := Fintype.ofFinite T
  let e : O → T := fun i => ⟨nativeRowIndex choices g i.val,
    (mem_singleForkOccupiedRows choices g i.val).mp i.property⟩
  have he : Function.Injective e := fun i j h => Subtype.ext
    ((nativeRowIndex choices g).injective (congrArg Subtype.val h))
  have hcard := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hcard
  exact hcard.trans (singleForkOccupiedRowIndex_card g)

theorem singleForkScheduled_sum_le_of_occupied {D : Trial}
    (choices : SourceChoices D) (g : AllGeometry choices)
    (cost : Fin (scheduledRows choices g singleForkFamily).rowCount → ℝ)
    {cap : ℝ} (cap_nonneg : 0 ≤ cap)
    (inactive : ∀ i ∉ singleForkOccupiedRows choices g, cost i = 0)
    (active : ∀ i ∈ singleForkOccupiedRows choices g, cost i ≤ cap) :
    ∑ i, cost i ≤ (singleForkOccupiedRowBound : ℝ) * cap := by
  let O := singleForkOccupiedRows choices g
  calc
    _ = ∑ i ∈ O, cost i := (Finset.sum_subset (Finset.subset_univ O)
      (fun i _ hi => inactive i hi)).symm
    _ ≤ ∑ _i ∈ O, cap := Finset.sum_le_sum active
    _ = (O.card : ℝ) * cap := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast singleForkOccupiedRows_card choices g) cap_nonneg

theorem singleForkScheduled_evaluate_eq_occupied_sum {D : Trial}
    (choices : SourceChoices D) (g : AllGeometry choices)
    (f : ScheduledMoveRows.Readout (singleForkAppends choices g)) (q : SingleForkExterior) :
    let R := scheduledRows choices g singleForkFamily
    R.evaluate f q = ∑ i ∈ singleForkOccupiedRows choices g,
      ∫ w, ∫ v, R.density f i ((q, w), v) ∂rankPairLaw D (R.cell i).secondUsage
        ∂rankPairLaw D (R.cell i).firstUsage := by
  let R := scheduledRows choices g singleForkFamily
  change R.evaluate f q = _
  unfold ScheduledMoveRows.evaluate
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have hz : ¬ (R.cell i).occupied.Nonempty :=
    fun hn => hi ((mem_singleForkOccupiedRows choices g i).mpr hn)
  have he : (R.cell i).occupied = ∅ := Set.not_nonempty_iff_eq_empty.mp hz
  change (∫ w, ∫ v, R.density f i ((q, w), v) ∂rankPairLaw D (R.cell i).secondUsage
    ∂rankPairLaw D (R.cell i).firstUsage) = 0
  simp only [ScheduledMoveRows.density, he, Set.indicator_empty, integral_zero]

end SKUpper.Route
