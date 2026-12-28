module
public import SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1
public import SKUpper.Marked.NativeScheduledRows
import all SKUpper.Assemblies.VI.ReservedClassSevenThermalSquaresV4
public import SKUpper.Assemblies.VI.ReservedCanonicalMoveRelabelV9

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem coveredAppendLevels {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    {p : I × (ℝ × ℝ)} {A : AddressedAppend (F.history p.1)}
    {addresses : List (TreeAddress F.ref.vertices)} {extra : List (Fin (A.after.vertices+1))}
    (cover : OnlyAppendVertices A addresses extra)
    (knownAddress : ∀ a ∈ addresses, legalAddress (F.history p.1).skeleton a ∧
      ∃ l, a.2 = s.landmarks D F p l)
    (knownExtra : ∀ i ∈ extra, ∃ l, A.after.skeleton.level i = s.landmarks D F p l)
    (i : Fin (A.after.vertices+1)) : ∃ l, A.after.skeleton.level i = s.landmarks D F p l := by
  rcases cover i with ⟨j,rfl⟩ | ⟨a,ha,hAt⟩ | he
  · refine ⟨Sum.inl j, ?_⟩
    exact (congrArg Prod.snd (A.keep.keep_vertex j)).symm.trans
      (A.keep.same_time _ (Or.inl rfl))
  · obtain ⟨legal,l,eq⟩ := knownAddress a ha
    exact ⟨l, (congrArg Prod.snd hAt).symm.trans ((A.keep.same_time _ legal).trans eq)⟩
  · exact knownExtra i he

private theorem geometry_levels_in_landmarks {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    {p : I × (ℝ × ℝ)} {A : AddressedAppend (F.history p.1)}
    (valid : s.valid D (F.history p.1).skeleton p.2)
    {a b : Fin (A.after.vertices+1)}
    (geom : s.geometry A (s.left.point D (F.history p.1).skeleton p.2.1)
      (s.right.point D (F.history p.1).skeleton p.2.2) (freeQuantile D p.2.2) a b)
    (i : Fin (A.after.vertices+1)) : ∃ l, A.after.skeleton.level i = s.landmarks D F p l := by
  have terminal (j : Fin A.arity) :
      A.after.skeleton.level (A.after.skeleton.terminal j) = s.landmarks D F p (Sum.inr 4) :=
    A.after.skeleton.ends j
  let left := s.left.point D (F.history p.1).skeleton p.2.1
  let right := s.right.point D (F.history p.1).skeleton p.2.2
  have leftLevel : left.2 = s.landmarks D F p (Sum.inr 1) := rfl
  have rightLevel : right.2 = s.landmarks D F p (Sum.inr 2) := rfl
  cases s with
  | oldPair ij =>
    refine coveredAppendLevels geom.2.2 (fun _ h => by simp at h) (fun _ h => by simp at h) i
  | oldFresh old a =>
    refine coveredAppendLevels geom.2.2.2 ?_ ?_ i
    · intro b hb
      have hb' : b = left := by simpa using hb
      subst b
      exact ⟨reservedLegalChoice_addressV9 _ _ _ valid,_,leftLevel⟩
    · intro j h
      simp only [List.mem_singleton] at h
      subst j
      exact ⟨_,terminal _⟩
  | separate a b =>
    refine coveredAppendLevels geom.2.2.2.2.2 ?_ ?_ i
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨reservedLegalChoice_addressV9 _ _ _ valid.1,_,leftLevel⟩
      · exact ⟨reservedLegalChoice_addressV9 _ _ _ valid.2,_,rightLevel⟩
    · intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact ⟨_,terminal _⟩
  | same a =>
    refine coveredAppendLevels geom.2.2.2.2 ?_ ?_ i
    · intro b hb
      have hb' : b = left := by simpa using hb
      subst b
      exact ⟨reservedLegalChoice_addressV9 _ _ _ valid,_,leftLevel⟩
    · intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact ⟨_,terminal _⟩
  | branch a =>
    refine coveredAppendLevels geom.2.2.2.2.2.2.2.2 ?_ ?_ i
    · intro b hb
      have hb' : b = left := by simpa using hb
      subst b
      exact ⟨reservedLegalChoice_addressV9 _ _ _ valid.1,_,leftLevel⟩
    · intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨Sum.inr 3, geom.2.2.1⟩
      · exact ⟨_,terminal _⟩
      · exact ⟨_,terminal _⟩

theorem canonicalMoveCell_output_levels {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} (g : AllGeometry choices) {F : HistoryFamily I k}
    {s : MoveSlot F.ref.vertices k} (c : Patterns D F s)
    (valid : ∀ p : PatternFiber c, s.valid D (F.history p.val.1).skeleton p.val.2)
    (i : Fin ((cellOf choices c).output.ref.vertices+1)) :
    ∃ j, ∀ p : PatternFiber c, ((cellOf choices c).output.history p).skeleton.level i =
      s.landmarks D F p.val j := by
  let C := cellOf choices c
  obtain ⟨a,b,ha,_⟩ := MoveCell.geometry choices g c C.ref (valid C.ref)
  obtain ⟨j,hj⟩ := geometry_levels_in_landmarks (valid C.ref) ha i
  have href : C.template.after.skeleton.level i = s.landmarks D F C.ref.val j := by
    apply (C.relevel C.ref).injective
    exact hj.trans (C.landmarks C.ref j).symm
  refine ⟨j,fun p => ?_⟩
  change C.relevel p (C.template.after.skeleton.level i) = _
  exact (congrArg (C.relevel p) href).trans (C.landmarks p j)

private theorem valid_of_weight_ne {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    (s : MoveSlot v k) (r : ℝ × ℝ) (h : (s.sample r).coefficient D T ≠ 0) :
    s.valid D T r := by
  have h' := legalMove_of_coefficient_neV4 (s.sample r) h
  cases s <;> exact h'

private theorem legal_of_valid {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    (s : MoveSlot v k) (r : ℝ × ℝ) (h : s.valid D T r) :
    legalMove D T (s.sample r) := by
  cases s <;> exact h

private theorem landmarks_fixed_on {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (slot : MoveSlot F.ref.vertices k)
    (x : I) (r : ℝ → ℝ × ℝ) (s : Set ℝ)
    (rank₁ : FixedRankCoordinateOn s (fun w => (r w).1))
    (rank₂ : FixedRankCoordinateOn s (fun w => (r w).2))
    (l : Landmarks F.ref.vertices) : FixedRankLevelOn D s (fun w => slot.landmarks D F (x,r w) l) := by
  have addr (a : AddressSlot F.ref.vertices) (u : ℝ → ℝ) (hu : FixedRankCoordinateOn s u) :
      FixedRankLevelOn D s (fun w => (a.point D (F.history x).skeleton (u w)).2) := by
    cases a with
    | structural j => exact Or.inr ⟨(F.history x).skeleton.level j,fun _ _ => rfl⟩
    | free j =>
      rcases hu with he | ⟨z,he⟩
      · exact Or.inl (fun w hw => congrArg (freeQuantile D) (he hw))
      · exact Or.inr ⟨freeQuantile D z,fun w hw => congrArg (freeQuantile D) (he hw)⟩
  rcases l with l | l
  · exact Or.inr ⟨(F.history x).skeleton.level l,fun _ _ => rfl⟩
  · fin_cases l
    · exact Or.inr ⟨0,fun _ _ => rfl⟩
    · exact addr slot.left (fun w => (r w).1) rank₁
    · exact addr slot.right (fun w => (r w).2) rank₂
    · rcases rank₂ with he | ⟨z,he⟩
      · exact Or.inl (fun w hw => congrArg (freeQuantile D) (he hw))
      · exact Or.inr ⟨freeQuantile D z,fun w hw => congrArg (freeQuantile D) (he hw)⟩
    · exact Or.inr ⟨1,fun _ _ => rfl⟩

theorem canonicalScheduledRow_weight_monomial_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} (g : AllGeometry choices) {F : HistoryFamily I k}
    (J : RowIndex choices F) (x : I) (r v : ℝ → ℝ × ℝ) (s : Set ℝ)
    (domain : ∀ w ∈ s, ((x,r w),v w) ∈ J.occupied)
    (rank₁ : FixedRankCoordinateOn s (fun w => (r w).1))
    (rank₂ : FixedRankCoordinateOn s (fun w => (r w).2))
    (rank₃ : FixedRankCoordinateOn s (fun w => (v w).1)) :
    ∃ c : ℝ, ∃ e ≤ (4 : ℕ), EqOn (fun w => (J.row g).coefficient ((x,r w),v w))
      (fun w => c * (cdf D (freeQuantile D w))^e) s := by
  classical
  by_cases hEmpty : s.Nonempty
  · let p (w : ℝ) (hw : w ∈ s) := J.lift ⟨((x,r w),v w),domain w hw⟩
    have flat (w : ℝ) (hw : w ∈ s) : J.flatten (p w hw) = ((x,r w),v w) :=
      J.flatten_lift _
    have supported (w : ℝ) (hw : w ∈ s) : p w hw ∈ J.support := J.lift_support _
    have validLeftAt (u : J.secondFiber) (hu : u ∈ J.support) :
        J.left.valid D (F.history u.val.1.val.1).skeleton u.val.1.val.2 :=
      valid_of_weight_ne _ _ (left_ne_zero_of_mul hu.2.2)
    have validRightAt (u : J.secondFiber) (hu : u ∈ J.support) :
        J.right.valid D (J.firstCell.output.history u.val.1).skeleton u.val.2 :=
      valid_of_weight_ne _ _ (right_ne_zero_of_mul hu.2.2)
    have valid : ∀ u : J.firstFiber, J.left.valid D (F.history u.val.1).skeleton u.val.2 := by
      let u₀ := p hEmpty.choose hEmpty.choose_spec
      intro u
      have h := sameDecision _ _ (congrArg Prod.fst (u.property.trans u₀.val.1.property.symm))
      exact h.mpr (validLeftAt u₀ (supported hEmpty.choose hEmpty.choose_spec))
    have one (w : ℝ) (hw : w ∈ s) :
        (p w hw).val.1.val = (x,r w) := congrArg Prod.fst (flat w hw)
    have two (w : ℝ) (hw : w ∈ s) :
        (p w hw).val.2 = v w := congrArg Prod.snd (flat w hw)
    let ref := J.firstCell.ref
    let Q (w : ℝ) : J.firstFiber := if hw : w ∈ s then (p w hw).val.1 else ref
    let T (w : ℝ) := (J.firstCell.output.history (Q w)).skeleton
    have hQ (w : ℝ) (hw : w ∈ s) : Q w = (p w hw).val.1 := dite_eq_left hw
    have level (i : Fin (J.firstCell.output.ref.vertices+1)) :
        FixedRankLevelOn D s (fun w => (T w).level i) := by
      obtain ⟨j,hj⟩ := canonicalMoveCell_output_levels g J.first valid i
      have he (w : ℝ) (hw : w ∈ s) : (T w).level i = J.left.landmarks D F (x,r w) j := by
        rw [show (T w).level i = _ from hj (Q w), hQ w hw, one w hw]
      rcases landmarks_fixed_on J.left x r s rank₁ rank₂ j with hs | ⟨q,hs⟩
      · exact Or.inl (fun w hw => (he w hw).trans (hs hw))
      · exact Or.inr ⟨q, fun w hw => (he w hw).trans (hs hw)⟩
    have degree (i : Fin (J.firstCell.output.ref.vertices+1)) :
        EqOn (fun w => outgoingCount (T w) i)
          (fun _ => outgoingCount J.firstCell.output.ref.skeleton i) s := by
      intro w hw
      rfl
    have legalLeft (w : ℝ) (hw : w ∈ s) :
        legalMove D (F.history x).skeleton (J.left.sample (r w)) := by
      have h := valid (Q w)
      rw [hQ w hw, one w hw] at h
      exact legal_of_valid _ _ h
    have legalRight (w : ℝ) (hw : w ∈ s) : legalMove D (T w) (J.right.sample (v w)) := by
      have h := validRightAt (p w hw) (supported w hw)
      rw [two w hw] at h
      change legalMove D (J.firstCell.output.history (Q w)).skeleton _
      rw [hQ w hw]
      exact legal_of_valid _ _ h
    obtain ⟨a,m,hm,first⟩ := scheduledMoveWeight_monomial_on (fun _ => (F.history x).skeleton)
      J.left r (outgoingCount (F.history x).skeleton) (fun _ _ _ => rfl)
      (fun j => Or.inr ⟨(F.history x).skeleton.level j,fun _ _ => rfl⟩) rank₁ legalLeft
    obtain ⟨b,n,hn,second⟩ := scheduledMoveWeight_monomial_on T J.right v
      (outgoingCount J.firstCell.output.ref.skeleton) degree level rank₃ legalRight
    refine ⟨a*b,m+n,by omega,?_⟩
    intro w hw
    change (J.row g).coefficient ((x,r w),v w) = a*b*(cdf D (freeQuantile D w))^(m+n)
    have hRead := J.row_coefficient_flatten g (p w hw) (supported w hw).1
    rw [flat w hw] at hRead
    rw [hRead]
    unfold RowIndex.coefficient
    change (J.left.sample ((p w hw).val.1.val).2).coefficient D
      (F.history ((p w hw).val.1.val).1).skeleton *
      (J.right.sample (p w hw).val.2).coefficient D (J.firstCell.output.history (p w hw).val.1).skeleton = _
    rw [show (p w hw).val.1 = Q w from (hQ w hw).symm, show (Q w).val = (x,r w) from
      (congrArg Subtype.val (hQ w hw)).trans (one w hw), two w hw]
    change (J.left.sample (r w)).coefficient D (F.history x).skeleton *
      (J.right.sample (v w)).coefficient D (T w) = _
    have hfirst := first hw
    have hsecond := second hw
    dsimp only at hfirst hsecond
    rw [hfirst,hsecond,pow_add]
    ring
  · exact ⟨0,0,by decide,fun w hw => (hEmpty ⟨w,hw⟩).elim⟩

theorem canonicalScheduledRow_weight_variation
    {D : Trial} {I : Type} [MeasurableSpace I]
    {choices : SourceChoices D} (g : AllGeometry choices) {F : HistoryFamily I 4}
    (J : RowIndex choices F) (x : I) (r v : ℝ → ℝ × ℝ) (s : Set ℝ)
    (domain : ∀ w ∈ s, ((x,r w),v w) ∈ J.occupied) (ordered : s.OrdConnected)
    (rank₁ : FixedRankCoordinateOn s (fun w => (r w).1))
    (rank₂ : FixedRankCoordinateOn s (fun w => (r w).2))
    (rank₃ : FixedRankCoordinateOn s (fun w => (v w).1)) :
    RankVariationBound
      (fun (_ : Unit) => s.indicator (fun w => (J.row g).coefficient ((x,r w),v w))) 2304 :=
  scheduledRow_weight_variation_of_monomial (J.row g) x r v s ordered
    (canonicalScheduledRow_weight_monomial_on g J x r v s domain rank₁ rank₂ rank₃)

theorem selectedPayingJoin_coordinate_on {k : ℕ}
    (slot j : Fin k) (x : SelectedPayingBase slot) (s : Set ℝ) :
    FixedRankCoordinateOn s (fun w => (selectedPayingJoin slot (x,w)).2 j) := by
  by_cases h : j = slot
  · subst j
    exact Or.inl (fun w _ => selectedPayingJoin_rank slot (x,w))
  · exact Or.inr ⟨x.2 ⟨j,h⟩, fun w _ => selectedPayingJoin_other slot (x,w) ⟨j,h⟩⟩

theorem fixedRankWeakOrder_ordConnected {D : Trial} {L : Type} {s : Set ℝ}
    (so : s.OrdConnected) (level : L → ℝ → Level)
    (fixed : ∀ l, FixedRankLevelOn D s (level l)) (weak : L → L → Prop) :
    {w ∈ s | ∀ a b, level a w ≤ level b w ↔ weak a b}.OrdConnected := by
  classical
  constructor
  intro xl hxl xu hxu w hmid
  obtain ⟨hxl,lo⟩ := hxl
  obtain ⟨hxu,hi⟩ := hxu
  have hw := so.out hxl hxu hmid
  refine ⟨hw,?_⟩
  intro a b
  have hMono := QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s
  rcases fixed a with ha | ⟨ac,ha⟩ <;> rcases fixed b with hb | ⟨bc,hb⟩
  · have hl := lo a b
    rw [ha hxl, hb hxl] at hl
    rw [ha hw, hb hw]
    exact ⟨fun _ => hl.mp le_rfl, fun _ => le_rfl⟩
  · by_cases e : weak a b
    · have hu := (hi a b).mpr e
      rw [ha hxu, hb hxu] at hu
      rw [ha hw, hb hw]
      exact ⟨fun _ => e, fun _ => (hMono hmid.2).trans hu⟩
    · have hl := fun h => e ((lo a b).mp h)
      have hlt : bc < freeQuantile D xl := by
        apply lt_of_not_ge
        intro h
        exact hl (by rw [ha hxl, hb hxl]; exact h)
      rw [ha hw, hb hw]
      exact ⟨fun h => (not_le_of_gt (hlt.trans_le (hMono hmid.1)) h).elim,
        fun h => (e h).elim⟩
  · by_cases e : weak a b
    · have hl := (lo a b).mpr e
      rw [ha hxl, hb hxl] at hl
      rw [ha hw, hb hw]
      exact ⟨fun _ => e, fun _ => hl.trans (hMono hmid.1)⟩
    · have hu := fun h => e ((hi a b).mp h)
      have hlt : freeQuantile D xu < ac := by
        apply lt_of_not_ge
        intro h
        exact hu (by rw [ha hxu, hb hxu]; exact h)
      rw [ha hw, hb hw]
      exact ⟨fun h => (not_le_of_gt ((hMono hmid.2).trans_lt hlt) h).elim,
        fun h => (e h).elim⟩
  · have hl := lo a b
    rw [ha hxl, hb hxl] at hl
    rw [ha hw, hb hw]
    exact hl

end SKUpper.Route
