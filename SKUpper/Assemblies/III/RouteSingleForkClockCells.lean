module
public import SKUpper.Marked.NativeScheduleSeeds
public import SKUpper.Assemblies.VI.ReservedCanonicalRowMonomialV1
import all SKUpper.Assemblies.VI.ReservedCanonicalRowMonomialV1

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

open Marked.NativeSchedule

def SingleForkClockLevelOn (S : Set SingleForkExterior) (f : SingleForkExterior → Level) : Prop :=
  EqOn f Subtype.val S ∨ ∃ c : Level, EqOn f (fun _ => c) S

theorem singleForkBase_level_clock (i : Fin (singleForkFamily.ref.vertices + 1)) :
    SingleForkClockLevelOn univ (fun q => (singleForkFamily.history q).skeleton.level i) := by
  let H := singleForkFamily.ref
  obtain ⟨p, j, hp, he⟩ := H.contraction.onto i
  have h := (congrArg Prod.snd he).symm.trans (H.contraction.location p j hp).2
  have hG := (Marked.singleForkBaseV4 referenceEarly).property.1
  obtain ⟨_, hG⟩ := hG
  have hj : H.skeleton.level i = singleForkSchedule referenceEarly j := by
    exact h.trans (congrArg (fun G : OriginalTree 2 => G.level j) hG)
  cases j with
  | zero =>
    exact Or.inr ⟨1, fun q _ => (congrArg (singleForkFamily.relevel q) hj).trans
      (timeOne (singleForkFamily.relevel q))⟩
  | succ j =>
    cases j with
    | zero => exact Or.inl (fun q _ => (congrArg (singleForkFamily.relevel q) hj).trans
        (singleFork_atOriginal q))
    | succ j => exact Or.inr ⟨0, fun q _ => (congrArg (singleForkFamily.relevel q) hj).trans
        (timeZero (singleForkFamily.relevel q))⟩

theorem SingleForkClockLevelOn.mono {S T : Set SingleForkExterior} {f : SingleForkExterior → Level}
    (h : SingleForkClockLevelOn T f) (sub : S ⊆ T) : SingleForkClockLevelOn S f := by
  rcases h with ht | ⟨a,ht⟩
  · exact Or.inl (ht.mono sub)
  · exact Or.inr ⟨a, ht.mono sub⟩

private theorem clock_le_middle {S : Set SingleForkExterior} {f g : SingleForkExterior → Level}
    (hf : SingleForkClockLevelOn S f) (hg : SingleForkClockLevelOn S g)
    {a b q : SingleForkExterior} (ha : a ∈ S) (hb : b ∈ S) (hq : q ∈ S)
    (mid : q ∈ Icc a b) (h : f a ≤ g a ↔ f b ≤ g b) :
    f q ≤ g q ↔ f a ≤ g a := by
  have h₁ : a.val ≤ q.val := mid.1
  have h₂ : q.val ≤ b.val := mid.2
  rcases hf with hf | ⟨x,hf⟩ <;> rcases hg with hg | ⟨y,hg⟩
  · simp only [hf hq, hg hq, hf ha, hg ha, le_refl]
  · rw [hf ha, hf hb, hg ha, hg hb] at h
    rw [hf hq, hg hq, hf ha, hg ha]
    exact ⟨fun hq => h₁.trans hq, fun ha => h₂.trans (h.mp ha)⟩
  · rw [hf ha, hf hb, hg ha, hg hb] at h
    rw [hf hq, hg hq, hf ha, hg ha]
    exact ⟨fun hq => h.mpr (hq.trans h₂), fun ha => ha.trans h₁⟩
  · rw [hf hq, hg hq, hf ha, hg ha]

private abbrev slotLandmark {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (s : MoveSlot v k) (w : ℝ × ℝ) : Landmarks v → Level :=
  Sum.elim T.level (![0, (s.left.point D T w.1).2, (s.right.point D T w.2).2,
    freeQuantile D w.2, 1])

theorem singleForkSlot_landmarks_clock {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (F : HistoryFamily I k) (base : SingleForkExterior → I)
    (s : MoveSlot F.ref.vertices k) (w : ℝ × ℝ) (S : Set SingleForkExterior)
    (level : ∀ i : Fin (F.ref.vertices + 1),
      SingleForkClockLevelOn S (fun q => (F.history (base q)).skeleton.level i))
    (j : Landmarks F.ref.vertices) :
    SingleForkClockLevelOn S (fun q => s.landmarks D F (base q,w) j) := by
  have addr (a : AddressSlot F.ref.vertices) (r : ℝ) :
      SingleForkClockLevelOn S (fun q => (a.point D (F.history (base q)).skeleton r).2) := by
    cases a with
    | structural i => exact level i
    | free i => exact Or.inr ⟨freeQuantile D r, fun _ _ => rfl⟩
  rcases j with i | i
  · exact level i
  · fin_cases i
    · exact Or.inr ⟨0, fun _ _ => rfl⟩
    · exact addr s.left w.1
    · exact addr s.right w.2
    · exact Or.inr ⟨freeQuantile D w.2, fun _ _ => rfl⟩
    · exact Or.inr ⟨1, fun _ _ => rfl⟩

private theorem slot_valid_of_comparisons {D : Trial} {v k : ℕ}
    {T U : MarkedSkeleton v k} (parent : T.parent = U.parent)
    (s : MoveSlot v k) (w : ℝ × ℝ)
    (compare : ∀ a b, slotLandmark D T s w a ≤ slotLandmark D T s w b ↔
      slotLandmark D U s w a ≤ slotLandmark D U s w b) :
    s.valid D T w ↔ s.valid D U w := by
  have rank (i : Fin (v+1)) (r : ℝ) (j : Landmarks v)
      (ht : slotLandmark D T s w j = freeQuantile D r)
      (hu : slotLandmark D U s w j = freeQuantile D r) :
      legalChoice D T (.inr (i,r)) ↔ legalChoice D U (.inr (i,r)) := by
    have a := compare j (.inl i)
    have b := compare (.inl i) j
    have c := compare j (.inl (T.parent i))
    change slotLandmark D T s w j ≤ T.level i ↔ slotLandmark D U s w j ≤ U.level i at a
    change T.level i ≤ slotLandmark D T s w j ↔ U.level i ≤ slotLandmark D U s w j at b
    change slotLandmark D T s w j ≤ T.level (T.parent i) ↔
      slotLandmark D U s w j ≤ U.level (T.parent i) at c
    rw [ht,hu] at a b c
    have eq : freeQuantile D r = T.level i ↔ freeQuantile D r = U.level i := by
      exact (le_antisymm_iff).trans ((a.and b).trans le_antisymm_iff.symm)
    have upper : freeQuantile D r < T.level i ↔ freeQuantile D r < U.level i := by
      rw [lt_iff_not_ge, lt_iff_not_ge]
      exact b.not
    have lower : T.level (T.parent i) < freeQuantile D r ↔ U.level (U.parent i) < freeQuantile D r := by
      rw [lt_iff_not_ge, lt_iff_not_ge]
      simpa only [parent] using c.not
    exact Iff.rfl.and (eq.or (lower.and upper))
  have left : legalChoice D T (s.left.choice w.1) ↔ legalChoice D U (s.left.choice w.1) := by
    have ht : slotLandmark D T s w (.inr 1) = (s.left.point D T w.1).2 := rfl
    have hu : slotLandmark D U s w (.inr 1) = (s.left.point D U w.1).2 := rfl
    cases ha : s.left with
    | structural i => rfl
    | free i =>
      rw [ha] at ht hu
      exact rank i w.1 (.inr 1) ht hu
  have right : legalChoice D T (s.right.choice w.2) ↔ legalChoice D U (s.right.choice w.2) := by
    have ht : slotLandmark D T s w (.inr 2) = (s.right.point D T w.2).2 := rfl
    have hu : slotLandmark D U s w (.inr 2) = (s.right.point D U w.2).2 := rfl
    cases ha : s.right with
    | structural i => rfl
    | free i =>
      rw [ha] at ht hu
      exact rank i w.2 (.inr 2) ht hu
  have branch : (s.left.point D T w.1).2 < freeQuantile D w.2 ↔
      (s.left.point D U w.1).2 < freeQuantile D w.2 := by
    rw [lt_iff_not_ge, lt_iff_not_ge]
    exact (compare (.inr 3) (.inr 1)).not
  cases s with
  | oldPair i => rfl
  | oldFresh i a => exact left
  | separate a b => exact left.and right
  | same a => exact left
  | branch a => exact left.and (Iff.rfl.and branch)

private theorem slot_pattern_middle {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (F : HistoryFamily I k) (base : SingleForkExterior → I) (slot : MoveSlot F.ref.vertices k)
    (w : ℝ × ℝ) (S : Set SingleForkExterior)
    (level : ∀ i : Fin (F.ref.vertices + 1),
      SingleForkClockLevelOn S (fun q => (F.history (base q)).skeleton.level i))
    {a b q : SingleForkExterior} (ha : a ∈ S) (hb : b ∈ S) (hq : q ∈ S)
    (mid : q ∈ Icc a b)
    (ends : slot.pattern D F (base a,w) = slot.pattern D F (base b,w)) :
    slot.pattern D F (base q,w) = slot.pattern D F (base a,w) := by
  have eq (i j : Landmarks F.ref.vertices) :
      (slot.landmarks D F (base a,w) i ≤ slot.landmarks D F (base a,w) j) ↔
        (slot.landmarks D F (base b,w) i ≤ slot.landmarks D F (base b,w) j) :=
    sameDecision _ _ (congrArg (fun p : MovePattern F.ref.vertices => p.2 i j) ends)
  have cmp (i j : Landmarks F.ref.vertices) :
      slot.landmarks D F (base q,w) i ≤ slot.landmarks D F (base q,w) j ↔
        slot.landmarks D F (base a,w) i ≤ slot.landmarks D F (base a,w) j :=
    clock_le_middle (singleForkSlot_landmarks_clock F base slot w S level i)
      (singleForkSlot_landmarks_clock F base slot w S level j) ha hb hq mid (eq i j)
  have valid := slot_valid_of_comparisons (D := D)
    (T := (F.history (base q)).skeleton) (U := (F.history (base a)).skeleton) rfl slot w cmp
  exact Prod.ext (decide_eq_decide.mpr valid)
    (funext fun i => funext fun j => decide_eq_decide.mpr (cmp i j))

private def firstClockCell {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (w : ℝ × ℝ) : Set SingleForkExterior :=
  {q | J.left.pattern D singleForkFamily (q,w) = J.first.val}

private theorem firstClockCell_ordered {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (w : ℝ × ℝ) : (firstClockCell J w).OrdConnected := by
  constructor
  intro a ha b hb q hq
  change J.left.pattern D singleForkFamily (a,w) = J.first.val at ha
  change J.left.pattern D singleForkFamily (b,w) = J.first.val at hb
  exact (slot_pattern_middle singleForkFamily id J.left w univ singleForkBase_level_clock
    (mem_univ a) (mem_univ b) (mem_univ q) hq (ha.trans hb.symm)).trans ha

private def firstFiberAt {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (w : ℝ × ℝ) (q : SingleForkExterior) : J.firstFiber :=
  if h : q ∈ firstClockCell J w then ⟨(q,w), h⟩ else J.firstCell.ref

private theorem firstFiberAt_eq {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (w : ℝ × ℝ) {q : SingleForkExterior}
    (h : q ∈ firstClockCell J w) : (firstFiberAt J w q).val = (q,w) := by
  simp only [firstFiberAt, dite_eq_left h]

private theorem firstValid_of_occupied {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (h : J.occupied.Nonempty) (u : J.firstFiber) :
    J.left.valid D (singleForkFamily.history u.val.1).skeleton u.val.2 := by
  obtain ⟨_, p, hp, _⟩ := h
  have hv := valid_of_weight_ne J.left _ (left_ne_zero_of_mul hp.2.2)
  exact (sameDecision _ _ (congrArg Prod.fst (u.property.trans p.val.1.property.symm))).mpr hv

def singleForkScheduledClockCell {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (w v : ℝ × ℝ) : Set SingleForkExterior :=
  {q | ∃ p : J.secondFiber, J.flatten p = ((q,w),v)}

private theorem mem_clockCell_iff {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (w v : ℝ × ℝ) (q : SingleForkExterior) :
    q ∈ singleForkScheduledClockCell J w v ↔ q ∈ firstClockCell J w ∧
      J.right.pattern D J.firstCell.output (firstFiberAt J w q, v) = J.second.val := by
  constructor
  · rintro ⟨p, hp⟩
    have hu : p.val.1.val = (q,w) := congrArg Prod.fst hp
    have hv : p.val.2 = v := congrArg Prod.snd hp
    have hfirst : q ∈ firstClockCell J w := by
      change J.left.pattern D singleForkFamily (q,w) = J.first.val
      rw [← hu]
      exact p.val.1.property
    have he : firstFiberAt J w q = p.val.1 :=
      Subtype.ext ((firstFiberAt_eq J w hfirst).trans hu.symm)
    rw [he, ← hv]
    exact ⟨hfirst, p.property⟩
  · rintro ⟨hfirst, hsecond⟩
    refine ⟨⟨(firstFiberAt J w q, v),hsecond⟩,?_⟩
    exact Prod.ext (firstFiberAt_eq J w hfirst) rfl

private theorem firstOutput_clock {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (h : J.occupied.Nonempty)
    (w : ℝ × ℝ) (i : Fin (J.firstCell.output.ref.vertices+1)) :
    SingleForkClockLevelOn (firstClockCell J w)
      (fun r => (J.firstCell.output.history (firstFiberAt J w r)).skeleton.level i) := by
  obtain ⟨l, he⟩ := canonicalMoveCell_output_levels g J.first (firstValid_of_occupied J h) i
  have eq (r : SingleForkExterior) (hr : r ∈ firstClockCell J w) :
      (J.firstCell.output.history (firstFiberAt J w r)).skeleton.level i =
        J.left.landmarks D singleForkFamily (r,w) l :=
    (he (firstFiberAt J w r)).trans (congrArg
      (fun x => J.left.landmarks D singleForkFamily x l) (firstFiberAt_eq J w hr))
  rcases singleForkSlot_landmarks_clock (D := D) singleForkFamily id J.left w
    (firstClockCell J w) (fun i => (singleForkBase_level_clock i).mono (subset_univ _)) l with
    hmove | ⟨c,hc⟩
  · exact Or.inl (fun r hr => (eq r hr).trans (hmove hr))
  · exact Or.inr ⟨c, fun r hr => (eq r hr).trans (hc hr)⟩

private theorem secondValid_of_occupied {D : Trial} {choices : SourceChoices D}
    (J : RowIndex choices singleForkFamily) (h : J.occupied.Nonempty) (u : J.secondFiber) :
    J.right.valid D (J.firstCell.output.history u.val.1).skeleton u.val.2 := by
  obtain ⟨_, p, hp, _⟩ := h
  have hv := valid_of_weight_ne J.right _ (right_ne_zero_of_mul hp.2.2)
  exact (sameDecision _ _ (congrArg Prod.fst (u.property.trans p.property.symm))).mpr hv

theorem singleForkScheduledClockCell_ordered {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (h : J.occupied.Nonempty)
    (w v : ℝ × ℝ) : (singleForkScheduledClockCell J w v).OrdConnected := by
  constructor
  intro a ha b hb q hq
  obtain ⟨ha, hsa⟩ := (mem_clockCell_iff J w v a).mp ha
  obtain ⟨hb, hsb⟩ := (mem_clockCell_iff J w v b).mp hb
  have hm := (firstClockCell_ordered J w).out ha hb hq
  apply (mem_clockCell_iff J w v q).mpr
  refine ⟨hm, ?_⟩
  exact (slot_pattern_middle J.firstCell.output (firstFiberAt J w) J.right v
    (firstClockCell J w) (firstOutput_clock g J h w) ha hb hm hq (hsa.trans hsb.symm)).trans hsa

end SKUpper.Route
