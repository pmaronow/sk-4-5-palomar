module
public import SKUpper.Assemblies.VI.ReservedCanonicalFinalRankVerticesV1
import all SKUpper.Assemblies.VI.ReservedCanonicalFinalRankVerticesV1
import all SKUpper.Assemblies.VI.ReservedCanonicalRowMonomialV1
import all SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem fixedRankCoordinate_interval_on {s : Set ℝ} {f : ℝ → ℝ}
    (fixed : FixedRankCoordinateOn s f) {u v t : ℝ} (hu : u ∈ s) (hv : v ∈ s) (ht : t ∈ s)
    (between : t ∈ Icc u v) {P : Set ℝ} (hP : P.OrdConnected) (h₁ : f u ∈ P) (h₂ : f v ∈ P) :
    f t ∈ P := by
  rcases fixed with h | ⟨r,h⟩
  · rw [h ht]
    apply hP.out (x := u) (y := v) _ _ between
    · rwa [h hu] at h₁
    · rwa [h hv] at h₂
  · rw [h ht]
    rwa [h hu] at h₁

private theorem fixedRankCoordinate_mono {s t : Set ℝ} {f : ℝ → ℝ}
    (h : FixedRankCoordinateOn s f) (sub : t ⊆ s) : FixedRankCoordinateOn t f := by
  rcases h with h | ⟨r,h⟩
  · exact Or.inl (h.mono sub)
  · exact Or.inr ⟨r,h.mono sub⟩

private theorem nativeCanonical_between {s : Set ℝ} {a b : ℝ → ℝ}
    (fa : FixedRankCoordinateOn s a) (fb : FixedRankCoordinateOn s b)
    {v k : ℕ} (slot : MoveSlot v k) {u r t : ℝ}
    (hu : u ∈ s) (hr : r ∈ s) (ht : t ∈ s) (between : t ∈ Icc u r)
    (lo : slot.canonical (a u,b u) = (a u,b u))
    (hi : slot.canonical (a r,b r) = (a r,b r)) :
    slot.canonical (a t,b t) = (a t,b t) := by
  rw [canonical_eq_usage] at lo hi ⊢
  apply Prod.ext
  · by_cases h : slot.usage.1 = true
    · simp [h]
    · have h₁ : a u ∈ ({0} : Set ℝ) := by
        simpa [h, eq_comm] using congrArg Prod.fst lo
      have h₂ : a r ∈ ({0} : Set ℝ) := by
        simpa [h, eq_comm] using congrArg Prod.fst hi
      have h₃ := fixedRankCoordinate_interval_on fa hu hr ht between ordConnected_singleton h₁ h₂
      simpa [h, eq_comm] using h₃
  · by_cases h : slot.usage.2 = true
    · simp [h]
    · have h₁ : b u ∈ ({0} : Set ℝ) := by
        simpa [h, eq_comm] using congrArg Prod.snd lo
      have h₂ : b r ∈ ({0} : Set ℝ) := by
        simpa [h, eq_comm] using congrArg Prod.snd hi
      have h₃ := fixedRankCoordinate_interval_on fb hu hr ht between ordConnected_singleton h₁ h₂
      simpa [h, eq_comm] using h₃

private theorem moveSlot_valid_of_landmarks
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (slot : MoveSlot F.ref.vertices k)
    (p q : I × (ℝ × ℝ))
    (weak : ∀ a b, slot.landmarks D F p a ≤ slot.landmarks D F p b ↔
      slot.landmarks D F q a ≤ slot.landmarks D F q b)
    (rank₁ : p.2.1 ∈ Ioo 0 (1-D.s) → q.2.1 ∈ Ioo 0 (1-D.s))
    (rank₂ : p.2.2 ∈ Ioo 0 (1-D.s) → q.2.2 ∈ Ioo 0 (1-D.s))
    (valid : slot.valid D (F.history p.1).skeleton p.2) :
    slot.valid D (F.history q.1).skeleton q.2 := by
  let T := (F.history p.1).skeleton
  let U := (F.history q.1).skeleton
  have parent (i : Fin (F.ref.vertices+1)) : T.parent i = U.parent i := by rfl
  have address (a : AddressSlot F.ref.vertices) (v₀ v₁ : ℝ) (l : Landmarks F.ref.vertices)
      (ran : v₀ ∈ Ioo 0 (1-D.s) → v₁ ∈ Ioo 0 (1-D.s))
      (he₀ : (a.point D T v₀).2 = slot.landmarks D F p l)
      (he₁ : (a.point D U v₁).2 = slot.landmarks D F q l)
      (h : legalChoice D T (a.choice v₀)) : legalChoice D U (a.choice v₁) := by
    cases a with
    | structural i => trivial
    | free i =>
      change v₀ ∈ Ioo 0 (1-D.s) ∧ legalAddress T (i,freeQuantile D v₀) at h
      change v₁ ∈ Ioo 0 (1-D.s) ∧ legalAddress U (i,freeQuantile D v₁)
      refine ⟨ran h.1,?_⟩
      have lower (j : Fin (F.ref.vertices+1)) : T.level j ≤ freeQuantile D v₀ ↔
          U.level j ≤ freeQuantile D v₁ := by
        change freeQuantile D v₀ = _ at he₀
        change freeQuantile D v₁ = _ at he₁
        rw [he₀,he₁]
        exact weak (.inl j) l
      have upper (j : Fin (F.ref.vertices+1)) : freeQuantile D v₀ ≤ T.level j ↔
          freeQuantile D v₁ ≤ U.level j := by
        change freeQuantile D v₀ = _ at he₀
        change freeQuantile D v₁ = _ at he₁
        rw [he₀,he₁]
        exact weak l (.inl j)
      rcases h.2 with eq | strict
      · exact Or.inl (le_antisymm ((upper i).mp eq.le) ((lower i).mp eq.ge))
      · right
        rw [← parent i]
        exact ⟨lt_of_not_ge (fun h => strict.1.not_ge ((upper (T.parent i)).mpr h)),
          lt_of_not_ge (fun h => strict.2.not_ge ((lower i).mpr h))⟩
  have left := address slot.left p.2.1 q.2.1 (.inr 1) rank₁ rfl rfl
  have right := address slot.right p.2.2 q.2.2 (.inr 2) rank₂ rfl rfl
  have extra : (slot.left.point D T p.2.1).2 < freeQuantile D p.2.2 →
      (slot.left.point D U q.2.1).2 < freeQuantile D q.2.2 := by
    intro hp
    exact lt_of_not_ge (fun h => hp.not_ge ((weak (.inr 3) (.inr 1)).mpr h))
  cases slot with
  | oldPair _ => trivial
  | oldFresh i a => exact left valid
  | same a => exact left valid
  | separate a b => exact ⟨left valid.1,right valid.2⟩
  | branch a => exact ⟨left valid.1,rank₂ valid.2.1,extra valid.2.2⟩

private theorem pattern_compare_of_eq {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (slot : MoveSlot F.ref.vertices k) (p : I × (ℝ × ℝ))
    (pat : MovePattern F.ref.vertices) (e : slot.pattern D F p = pat) :
    ∀ a b, slot.landmarks D F p a ≤ slot.landmarks D F p b ↔ pat.2 a b = true := by
  intro a b
  exact (Bool.decide_iff (p := _)).symm.trans (iff_of_eq (congrArg (fun key : MovePattern F.ref.vertices =>
    key.2 a b = true) e))

private theorem pattern_eq_of_compare {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (slot : MoveSlot F.ref.vertices k) (p : I × (ℝ × ℝ))
    (pat : MovePattern F.ref.vertices)
    (legal : decide (slot.valid D (F.history p.1).skeleton p.2) = pat.1)
    (ord : ∀ a b, slot.landmarks D F p a ≤ slot.landmarks D F p b ↔ pat.2 a b = true) :
    slot.pattern D F p = pat := by
  refine Prod.ext legal ?_
  funext a b
  change decide (slot.landmarks D F p a ≤ slot.landmarks D F p b) = pat.2 a b
  by_cases h : pat.2 a b = true
  · exact (decide_eq_true ((ord a b).mpr h)).trans h.symm
  · exact (decide_eq_false (fun e => h ((ord a b).mp e))).trans (Bool.eq_false_of_not_eq_true h).symm

private theorem valid_rank_ranges {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    (slot : MoveSlot v k) (p : ℝ × ℝ) (h : slot.valid D T p) :
    (slot.usage.1 = true → p.1 ∈ Ioo 0 (1-D.s)) ∧
      (slot.usage.2 = true → p.2 ∈ Ioo 0 (1-D.s)) := by
  have address (a : AddressSlot v) (r : ℝ) (h : legalChoice D T (a.choice r)) :
      a.usesRank = true → r ∈ Ioo 0 (1-D.s) := by
    cases a with
    | structural _ => simp [AddressSlot.usesRank]
    | free _ => exact fun _ => h.1
  cases slot with
  | oldPair _ => simp [MoveSlot.usage]
  | oldFresh i a | same a => exact ⟨address a _ h,by simp [MoveSlot.usage]⟩
  | separate a b => exact ⟨address a _ h.1,address b _ h.2⟩
  | branch a => exact ⟨address a _ h.1,fun _ => h.2.1⟩

private theorem rankRanges_between {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    (slot : MoveSlot v k) {s : Set ℝ} (f : ℝ → ℝ × ℝ)
    (fix₁ : FixedRankCoordinateOn s (fun t => (f t).1))
    (fix₂ : FixedRankCoordinateOn s (fun t => (f t).2)) {u v' t : ℝ}
    (hu : u ∈ s) (hv : v' ∈ s) (ht : t ∈ s) (hmid : t ∈ Icc u v')
    (can : slot.canonical (f u) = f u) (valid : slot.valid D T (f v')) :
    ((f u).1 ∈ Ioo 0 (1-D.s) → (f t).1 ∈ Ioo 0 (1-D.s)) ∧
      ((f u).2 ∈ Ioo 0 (1-D.s) → (f t).2 ∈ Ioo 0 (1-D.s)) := by
  rw [canonical_eq_usage] at can
  have rights := valid_rank_ranges slot (f v') valid
  refine ⟨fun h₁ => ?_,fun h₂ => ?_⟩
  · have used : slot.usage.1 = true := by
      by_contra no
      have e : 0 = (f u).1 := by simpa only [no,ite_false] using congrArg Prod.fst can
      exact h₁.1.ne e
    exact fixedRankCoordinate_interval_on fix₁ hu hv ht hmid ordConnected_Ioo h₁ (rights.1 used)
  · have used : slot.usage.2 = true := by
      by_contra no
      have e : 0 = (f u).2 := by simpa only [no,ite_false] using congrArg Prod.snd can
      exact h₂.1.ne e
    exact fixedRankCoordinate_interval_on fix₂ hu hv ht hmid ordConnected_Ioo h₂ (rights.2 used)

theorem canonicalScheduledRow_occupied_ordConnected
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (g : AllGeometry choices) {F : HistoryFamily I k} (J : RowIndex choices F)
    (x : I) (r v : ℝ → ℝ × ℝ) (s : Set ℝ) (ordered : s.OrdConnected)
    (r₁ : FixedRankCoordinateOn s (fun t => (r t).1))
    (r₂ : FixedRankCoordinateOn s (fun t => (r t).2))
    (v₁ : FixedRankCoordinateOn s (fun t => (v t).1))
    (v₂ : FixedRankCoordinateOn s (fun t => (v t).2)) :
    {t ∈ s | ((x,r t),v t) ∈ J.occupied}.OrdConnected := by
  classical
  constructor
  intro u hu b hb t ht
  obtain ⟨huS,huO⟩ := hu
  obtain ⟨hbS,hbO⟩ := hb
  let s₀ := Icc u b
  have sub : s₀ ⊆ s := ordered.out huS hbS
  have uI : u ∈ s₀ := ⟨le_rfl,ht.1.trans ht.2⟩
  have bI : b ∈ s₀ := ⟨ht.1.trans ht.2,le_rfl⟩
  have mr₁ := fixedRankCoordinate_mono r₁ sub
  have mr₂ := fixedRankCoordinate_mono r₂ sub
  have mv₁ := fixedRankCoordinate_mono v₁ sub
  have mv₂ := fixedRankCoordinate_mono v₂ sub
  let P := J.lift ⟨((x,r u),v u),huO⟩
  let Q := J.lift ⟨((x,r b),v b),hbO⟩
  have pFirst : P.val.1.val = (x,r u) := congrArg Prod.fst (J.flatten_lift _)
  have qFirst : Q.val.1.val = (x,r b) := congrArg Prod.fst (J.flatten_lift _)
  have pSecond : P.val.2 = v u := congrArg Prod.snd (J.flatten_lift _)
  have qSecond : Q.val.2 = v b := congrArg Prod.snd (J.flatten_lift _)
  have pSupp : P ∈ J.support := J.lift_support _
  have qSupp : Q ∈ J.support := J.lift_support _
  have pCan₁ : J.left.canonical (r u) = r u := by simpa only [pFirst] using pSupp.1
  have qCan₁ : J.left.canonical (r b) = r b := by simpa only [qFirst] using qSupp.1
  have pCan₂ : J.right.canonical (v u) = v u := by simpa only [pSecond] using pSupp.2.1
  have qCan₂ : J.right.canonical (v b) = v b := by simpa only [qSecond] using qSupp.2.1
  have pVal₁ : J.left.valid D (F.history x).skeleton (r u) := by
    have h := valid_of_weight_ne J.left _ (left_ne_zero_of_mul pSupp.2.2)
    simpa only [pFirst] using h
  have qVal₁ : J.left.valid D (F.history x).skeleton (r b) := by
    have h := valid_of_weight_ne J.left _ (left_ne_zero_of_mul qSupp.2.2)
    simpa only [qFirst] using h
  have pPat₁ : J.left.pattern D F (x,r u) = J.first.val := pFirst ▸ P.val.1.property
  have qPat₁ : J.left.pattern D F (x,r b) = J.first.val := qFirst ▸ Q.val.1.property
  have L₁ (l : Landmarks F.ref.vertices) : FixedRankLevelOn D s₀
      (fun t => J.left.landmarks D F (x,r t) l) := landmarks_fixed_on J.left x r s₀ mr₁ mr₂ l
  have ord₁ := fixedRankWeakOrder_ordConnected ordConnected_Icc
    (fun l t => J.left.landmarks D F (x,r t) l) L₁ (fun a b => J.first.val.2 a b = true)
  have h₁ (w : ℝ) (hw : w ∈ s₀) :
      ∀ a b, J.left.landmarks D F (x,r w) a ≤ J.left.landmarks D F (x,r w) b ↔
        J.first.val.2 a b = true :=
    (ord₁.out ⟨uI,pattern_compare_of_eq J.left _ _ pPat₁⟩
      ⟨bI,pattern_compare_of_eq J.left _ _ qPat₁⟩ hw).2
  have leftValid (w : ℝ) (hw : w ∈ s₀) : J.left.valid D (F.history x).skeleton (r w) := by
    obtain ⟨m₁,m₂⟩ := rankRanges_between J.left r r₁ r₂ huS hbS (sub hw) hw pCan₁ qVal₁
    exact moveSlot_valid_of_landmarks J.left (x,r u) (x,r w)
      (fun a b => (h₁ u uI a b).trans (h₁ w hw a b).symm) m₁ m₂ pVal₁
  have leftPat (w : ℝ) (hw : w ∈ s₀) : J.left.pattern D F (x,r w) = J.first.val := by
    apply pattern_eq_of_compare J.left _ _ _ (h₁ w hw)
    exact (decide_eq_true (leftValid w hw)).trans
      ((congrArg Prod.fst pPat₁).symm.trans (decide_eq_true pVal₁)).symm
  let A (w : ℝ) : J.firstFiber := if hw : w ∈ s₀ then ⟨(x,r w),leftPat w hw⟩ else J.firstCell.ref
  have on (w : ℝ) (hw : w ∈ s₀) : (A w).val = (x,r w) := congrArg Subtype.val (dite_eq_left hw)
  have Au : A u = P.val.1 := Subtype.ext ((on u uI).trans pFirst.symm)
  have Ab : A b = Q.val.1 := Subtype.ext ((on b bI).trans qFirst.symm)
  have validFirst (q : J.firstFiber) :
      J.left.valid D (F.history q.val.1).skeleton q.val.2 := by
    have legal : J.left.valid D (F.history P.val.1.val.1).skeleton P.val.1.val.2 := by
      rw [pFirst]
      exact pVal₁
    exact (sameDecision _ _ (congrArg Prod.fst (q.property.trans P.val.1.property.symm))).mpr legal
  have level₁ (i : Fin (F.ref.vertices+1)) : FixedRankLevelOn D s₀
      (fun w => (F.history (A w).val.1).skeleton.level i) :=
    Or.inr ⟨(F.history x).skeleton.level i,fun w hw =>
      congrArg (fun z => (F.history z.1).skeleton.level i) (on w hw)⟩
  let H := J.firstCell.output
  have level₂ (i : Fin (H.ref.vertices+1)) : FixedRankLevelOn D s₀
      (fun w => (H.history (A w)).skeleton.level i) :=
    canonicalMoveCell_output_fixedRankLevel_on g J.first validFirst A s₀ level₁
      (fixedRankCoordinate_congr mr₁ (fun w hw => congrArg (fun z => z.2.1) (on w hw)))
      (fixedRankCoordinate_congr mr₂ (fun w hw => congrArg (fun z => z.2.2) (on w hw))) i
  have pVal₂ : J.right.valid D (H.history (A u)).skeleton (v u) := by
    rw [Au,← pSecond]
    exact valid_of_weight_ne J.right _ (right_ne_zero_of_mul pSupp.2.2)
  have qVal₂ : J.right.valid D (H.history (A b)).skeleton (v b) := by
    rw [Ab,← qSecond]
    exact valid_of_weight_ne J.right _ (right_ne_zero_of_mul qSupp.2.2)
  have pPat₂ : J.right.pattern D H (A u,v u) = J.second.val := by
    rw [Au,← pSecond]
    exact P.property
  have qPat₂ : J.right.pattern D H (A b,v b) = J.second.val := by
    rw [Ab,← qSecond]
    exact Q.property
  have L₂ (l : Landmarks H.ref.vertices) : FixedRankLevelOn D s₀
      (fun t => J.right.landmarks D H (A t,v t) l) :=
    canonicalMoveLandmark_fixedRankLevel_on J.right (fun w => (A w,v w)) s₀ level₂ mv₁ mv₂ l
  have ord₂ := fixedRankWeakOrder_ordConnected ordConnected_Icc
    (fun l t => J.right.landmarks D H (A t,v t) l) L₂ (fun a b => J.second.val.2 a b = true)
  have h₂ (w : ℝ) (hw : w ∈ s₀) :
      ∀ a b, J.right.landmarks D H (A w,v w) a ≤ J.right.landmarks D H (A w,v w) b ↔
        J.second.val.2 a b = true :=
    (ord₂.out ⟨uI,pattern_compare_of_eq J.right _ _ pPat₂⟩
      ⟨bI,pattern_compare_of_eq J.right _ _ qPat₂⟩ hw).2
  have rightValid (w : ℝ) (hw : w ∈ s₀) : J.right.valid D (H.history (A w)).skeleton (v w) := by
    obtain ⟨m₁,m₂⟩ := rankRanges_between J.right v v₁ v₂ huS hbS (sub hw) hw pCan₂ qVal₂
    exact moveSlot_valid_of_landmarks J.right (A u,v u) (A w,v w)
      (fun a b => (h₂ u uI a b).trans (h₂ w hw a b).symm) m₁ m₂ pVal₂
  have rightPat (w : ℝ) (hw : w ∈ s₀) : J.right.pattern D H (A w,v w) = J.second.val := by
    apply pattern_eq_of_compare J.right _ _ _ (h₂ w hw)
    exact (decide_eq_true (rightValid w hw)).trans
      ((congrArg Prod.fst pPat₂).symm.trans (decide_eq_true pVal₂)).symm
  let U : J.secondFiber := ⟨(A t,v t),rightPat t ht⟩
  have Aflat : J.flatten U = ((x,r t),v t) := Prod.ext (on t ht) rfl
  have can₁ : J.left.canonical (r t) = r t :=
    nativeCanonical_between r₁ r₂ J.left huS hbS (sub ht) ht pCan₁ qCan₁
  have can₂ : J.right.canonical (v t) = v t :=
    nativeCanonical_between v₁ v₂ J.right huS hbS (sub ht) ht pCan₂ qCan₂
  let k₁ (w : ℝ) := (J.left.sample (r w)).coefficient D (F.history x).skeleton
  let k₂ (w : ℝ) := (J.right.sample (v w)).coefficient D (H.history (A w)).skeleton
  have mon₁ : CdfMonomialOn D s₀ k₁ 2 :=
    scheduledMoveWeight_monomial_on (fun _ => (F.history x).skeleton) J.left r
      (outgoingCount (F.history x).skeleton) (fun _ _ _ => rfl)
      (fun i => Or.inr ⟨(F.history x).skeleton.level i,fun _ _ => rfl⟩)
      mr₁ (fun w hw => legal_of_valid _ _ (leftValid w hw))
  have mon₂ : CdfMonomialOn D s₀ k₂ 2 :=
    scheduledMoveWeight_monomial_on (fun w => (H.history (A w)).skeleton) J.right v
      (outgoingCount H.ref.skeleton) (fun _ _ _ => rfl) level₂ mv₁
      (fun w hw => legal_of_valid _ _ (rightValid w hw))
  have pCoeff : J.coefficient P = k₁ u * k₂ u := by
    unfold RowIndex.coefficient k₁ k₂
    rw [pFirst,pSecond,Au]
  have uCoeff : J.coefficient U = k₁ t * k₂ t := by
    unfold RowIndex.coefficient k₁ k₂
    change (J.left.sample (A t).val.2).coefficient D (F.history (A t).val.1).skeleton *
      (J.right.sample (v t)).coefficient D (H.history (A t)).skeleton = _
    rw [on t ht]
  have nonzero : J.coefficient U ≠ 0 := by
    obtain ⟨c,e,_,eq⟩ := mon₁.mul mon₂
    have ep := eq uI
    have eu := eq ht
    have hN : |k₁ u * k₂ u| > 0 := abs_pos.mpr (pCoeff ▸ pSupp.2.2)
    have hm : |k₁ u * k₂ u| ≤ |k₁ t * k₂ t| := by
      dsimp only at ep eu
      rw [ep,eu,abs_mul,abs_mul,
        abs_of_nonneg (pow_nonneg (cdfPaid_nonneg D u) _),abs_of_nonneg (pow_nonneg (cdfPaid_nonneg D t) _)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cdfPaid_nonneg D u) (cdfPaid_mono D ht.1) _) (abs_nonneg _)
    exact uCoeff ▸ abs_pos.mp (hN.trans_le hm)
  refine ⟨sub ht,U,⟨?_,can₂,nonzero⟩,Aflat⟩
  change J.left.canonical (A t).val.2 = (A t).val.2
  rw [on t ht]
  exact can₁

end SKUpper.Route
