module
public import SKUpper.Route.Marked.NativeShapePartition

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (ScheduledMoveRows rankPairLaw)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem addressParams_prefix (a : ReservedAddressShape) (xs ys : List ℝ)
    (h : a.rankCount ≤ xs.length) : a.slotParams (xs ++ ys) = a.slotParams xs := by
  cases a with
  | structural => rfl
  | free i =>
    cases xs with
    | nil => simp [ReservedAddressShape.rankCount] at h
    | cons w ws => rfl

theorem slotParams_prefix (s : ReservedMoveShape) (xs ys : List ℝ)
    (h : s.rankCount ≤ xs.length) : s.slotParams (xs ++ ys) = s.slotParams xs := by
  cases s with
  | oldPair => rfl
  | oldFresh _ a | same a =>
    exact congrArg (fun r => (r,0)) (addressParams_prefix a xs ys h)
  | separate a b =>
    have hab : a.rankCount + b.rankCount ≤ xs.length := h
    have ha : a.rankCount ≤ xs.length := by omega
    have hb : b.rankCount ≤ (xs.drop a.rankCount).length := by simp only [List.length_drop]; omega
    simp only [ReservedMoveShape.slotParams, List.drop_append_of_le_length ha,
      addressParams_prefix a xs ys ha, addressParams_prefix b _ ys hb]
  | branch a =>
    have hab : a.rankCount + 1 ≤ xs.length := h
    have ha : a.rankCount ≤ xs.length := by omega
    have hb : 0 < (xs.drop a.rankCount).length := by simp only [List.length_drop]; omega
    simp only [ReservedMoveShape.slotParams, List.drop_append_of_le_length ha, addressParams_prefix a xs ys ha]
    generalize he : xs.drop a.rankCount = rs at *
    cases rs with
    | nil => simp at hb
    | cons r rs => rfl

theorem shapePoint_append {I : Type} (x : I) (a b : ReservedMoveShape)
    (w : Fin a.rankCount → ℝ) (v : Fin b.rankCount → ℝ) :
    shapePoint x a b (reservedRankAppendV4 a.rankCount b.rankCount (w,v)) =
      ((x,shapeParams a w),shapeParams b v) := by
  unfold shapePoint shapeParams
  rw [reservedRankAppendV4_list, slotParams_prefix _ _ _ (by simp)]
  have h : (List.ofFn w ++ List.ofFn v).drop a.rankCount = List.ofFn v := by
    simpa only [List.length_ofFn] using
      (show (List.ofFn w ++ List.ofFn v).drop (List.ofFn w).length = List.ofFn v from List.drop_left)
  rw [h]

def shapePair (a b : ReservedMoveShape) : (Fin (a.rankCount + b.rankCount) → ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
  Prod.map (shapeParams a) (shapeParams b) ∘ (reservedRankAppendV4 _ _).symm

theorem shapePair_preserving (D : Trial) (a b : ReservedMoveShape) :
    MeasurePreserving (shapePair a b) (reservedRankLawV4 D (a.rankCount + b.rankCount))
      ((rankPairLaw D (shapeUsage a)).prod (rankPairLaw D (shapeUsage b))) := by
  let _ := Marked.freeRanks_finite D
  exact ((shapeParams_preserving D a).prod (shapeParams_preserving D b)).comp
    ((reservedRankAppendV4_preserving D _ _).symm (reservedRankAppendV4 _ _))

theorem shapePoint_eq_pair {I : Type} (x : I) (a b : ReservedMoveShape)
    (w : Fin (a.rankCount + b.rankCount) → ℝ) :
    shapePoint x a b w = ((x,(shapePair a b w).1),(shapePair a b w).2) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (reservedRankAppendV4 a.rankCount b.rankCount).surjective w
  rw [shapePoint_append]
  simp [shapePair, Prod.map]

namespace RowIndex

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)
  (g : AllGeometry choices) (f : ScheduledMoveRows.Readout (pipeline choices g F))

theorem measurable_payoff (h : Measurable ((J.row g).occupied.indicator (fun z =>
    f z.1.1 ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2)))) :
    Measurable (J.payoff g f) := by
  convert (J.measurable_maskedCoefficient g).mul h using 1
  funext z
  by_cases hz : z ∈ (J.row g).occupied <;> simp [payoff, hz]

def integral (x : I) : ℝ :=
  ∫ w, ∫ v, J.payoff g f ((x,w),v) ∂rankPairLaw D J.right.usage ∂rankPairLaw D J.left.usage

theorem integrable_shapePayoff (hm : Measurable (J.payoff g f))
    (hB : ∃ B, ∀ z, |J.payoff g f z| ≤ B)
    (x : I) (a b : ReservedMoveShape) :
    Integrable (fun w => J.payoff g f (shapePoint x a b w)) (reservedRankLawV4 D (a.rankCount + b.rankCount)) := by
  let _ := Marked.freeRanks_finite D
  obtain ⟨B,hB⟩ := hB
  let p (z : (ℝ × ℝ) × (ℝ × ℝ)) := ((x,z.1),z.2)
  have hp : Measurable p := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have he : shapePoint x a b = p ∘ shapePair a b := funext (shapePoint_eq_pair x a b)
  rw [he]
  exact Integrable.of_bound ((hm.comp hp).comp (shapePair_preserving D a b).measurable).aestronglyMeasurable
    B (.of_forall fun w => by
      rw [Real.norm_eq_abs]
      change |J.payoff g f (p (shapePair a b w))| ≤ B
      exact hB _)

theorem integral_shapePayoff (hm : Measurable (J.payoff g f))
    (hB : ∃ B, ∀ z, |J.payoff g f z| ≤ B)
    (x : I) (a b : ReservedMoveShape) (hKey : J.shapeKey = (a,b)) :
    (∫ w, J.payoff g f (shapePoint x a b w) ∂reservedRankLawV4 D (a.rankCount + b.rankCount)) =
      J.integral g f x := by
  let _ := Marked.freeRanks_finite D
  let p (z : (ℝ × ℝ) × (ℝ × ℝ)) := ((x,z.1),z.2)
  let Y := J.payoff g f ∘ p
  have hp : Measurable p := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hY : Measurable Y := hm.comp hp
  have hInt : Integrable Y ((rankPairLaw D (shapeUsage a)).prod (rankPairLaw D (shapeUsage b))) := by
    obtain ⟨B,hB⟩ := hB
    exact Integrable.of_bound hY.aestronglyMeasurable B (.of_forall fun z => by
      rw [Real.norm_eq_abs]
      change |J.payoff g f (p z)| ≤ B
      exact hB _)
  have ha : J.left.rankShape = a := congrArg Prod.fst hKey
  have hb : J.right.rankShape = b := congrArg Prod.snd hKey
  have hl : shapeUsage a = J.left.usage := ha ▸ shapeUsage_rankShape J.left
  have hr : shapeUsage b = J.right.usage := hb ▸ shapeUsage_rankShape J.right
  let μ := reservedRankLawV4 D (a.rankCount + b.rankCount)
  have hpair := shapePair_preserving D a b
  have hint : (∫ z, Y z ∂μ.map (shapePair a b)) = ∫ w, Y (shapePair a b w) ∂μ :=
    integral_map hpair.measurable.aemeasurable hY.aestronglyMeasurable
  rw [hpair.map_eq] at hint
  simp_rw [shapePoint_eq_pair]
  change (∫ w, Y (shapePair a b w) ∂μ) = _
  rw [← hint]
  unfold integral
  simpa only [Y, p, Function.comp_apply, hl, hr] using integral_prod Y hInt

end RowIndex

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)
  (f : ScheduledMoveRows.Readout (pipeline choices g F))

theorem nativeValue_eq_sum_rows
    (hm : ∀ J : RowIndex choices F, Measurable (J.payoff g f))
    (hb : ∀ J : RowIndex choices F, ∃ B, ∀ z, |J.payoff g f z| ≤ B) (x : I) :
    let _ := Fintype.ofFinite (RowIndex choices F)
    ScheduledMoveRows.nativeValue (pipeline choices g F) f x =
      ∑ J : RowIndex choices F, J.integral g f x := by
  let _ := Fintype.ofFinite (RowIndex choices F)
  let S := (Finset.univ : Finset (RowIndex choices F)).image fun J => J.shapeKey.2
  let A := connectedAt choices g F x
  let d (a b : ReservedMoveShape) (J : RowIndex choices F) (w : Fin (a.rankCount+b.rankCount) → ℝ) :=
    if J.shapeKey = (a,b) then J.payoff g f (shapePoint x a b w) else 0
  let term (a b : ReservedMoveShape) (J : RowIndex choices F) : ℝ :=
    ∫ w, d a b J w ∂reservedRankLawV4 D (a.rankCount+b.rankCount)
  have hfun (a b : ReservedMoveShape) : reservedConnectedRankChartV4 A (f x) a b =
      fun w => ∑ J : RowIndex choices F, d a b J w := funext (shapeChart_eq_sum g F f x a b)
  have hInt (a b : ReservedMoveShape) (J : RowIndex choices F) :
      Integrable (d a b J) (reservedRankLawV4 D (a.rankCount+b.rankCount)) := by
    by_cases h : J.shapeKey = (a,b)
    · simpa only [d, ite_eq_left h] using J.integrable_shapePayoff g f (hm J) (hb J) x a b
    · simp [d, h]
  have hIn (a : ReservedMoveIndexV4 A.base.vertices k) (b : ReservedMoveShape) (_ : b ∈ S) :
      Integrable (reservedConnectedRankChartV4 A (f x) (reservedMoveShapeV4 a) b)
        (reservedRankLawV4 D ((reservedMoveShapeV4 a).rankCount + b.rankCount)) := by
    rw [hfun]
    exact integrable_finsetSum _ (fun J _ => hInt _ _ J)
  have hOut (a : ReservedMoveIndexV4 A.base.vertices k) (b : ReservedMoveShape) (h : b ∉ S) :
      reservedConnectedRankChartV4 A (f x) (reservedMoveShapeV4 a) b = 0 := by
    rw [hfun]
    funext w
    apply Finset.sum_eq_zero
    intro J _
    have hn : J.shapeKey ≠ (reservedMoveShapeV4 a,b) := by
      intro he
      apply h
      exact Finset.mem_image.mpr ⟨J,Finset.mem_univ J,congrArg Prod.snd he⟩
    exact ite_eq_right hn
  change A.integral (f x) = ∑ J : RowIndex choices F, J.integral g f x
  rw [reservedConnectedAppendsIntegral_eq_chartsV4 A (f x) S hOut hIn]
  calc
    _ = ∑ a : ReservedMoveIndexV4 A.base.vertices k, ∑ b ∈ S,
        ∑ J : RowIndex choices F, term (reservedMoveShapeV4 a) b J := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hfun, integral_finsetSum _ (fun J _ => hInt _ _ J)]
    _ = ∑ a : ReservedMoveIndexV4 A.base.vertices k, ∑ J : RowIndex choices F,
        ∑ b ∈ S, term (reservedMoveShapeV4 a) b J := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ J : RowIndex choices F, ∑ a : ReservedMoveIndexV4 A.base.vertices k,
        ∑ b ∈ S, term (reservedMoveShapeV4 a) b J := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      let a : ReservedMoveIndexV4 A.base.vertices k := indexOfSlot J.left
      let b := J.shapeKey.2
      have ha : reservedMoveShapeV4 a = J.shapeKey.1 := indexOfSlot_rankShape J.left
      have hmem : b ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ J)
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · rw [Finset.sum_eq_single_of_mem b hmem]
        · have hk : J.shapeKey = (reservedMoveShapeV4 a,b) := Prod.ext ha.symm rfl
          simpa only [term,d,ite_eq_left hk] using
            J.integral_shapePayoff g f (hm J) (hb J) x (reservedMoveShapeV4 a) b hk
        · intro b' _ hn
          have hk : J.shapeKey ≠ (reservedMoveShapeV4 a,b') := fun h => hn (congrArg Prod.snd h).symm
          simp [term,d,hk]
      · intro a' _ hn
        apply Finset.sum_eq_zero
        intro b' _
        have hk : J.shapeKey ≠ (reservedMoveShapeV4 a',b') := fun h => hn
          (reservedMoveShapeV4_injective ((congrArg Prod.fst h).symm.trans ha.symm))
        simp [term,d,hk]

theorem supports_scheduledRows
    (hm : ∀ J : RowIndex choices F,
      Measurable ((J.row g).occupied.indicator (fun z =>
        f z.1.1 ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2))))
    (hb : ∀ J : RowIndex choices F, ∃ B, ∀ z, |J.payoff g f z| ≤ B) :
    (scheduledRows choices g F).Supports f := by
  let _ := Fintype.ofFinite (RowIndex choices F)
  let e := Fintype.equivFin (RowIndex choices F)
  refine ⟨fun i => hm (e.symm i), fun i => hb (e.symm i), fun x => ?_⟩
  rw [nativeValue_eq_sum_rows g F f (fun J => J.measurable_payoff g f (hm J)) hb x]
  change (∑ J : RowIndex choices F, J.integral g f x) =
    ∑ i : Fin (Fintype.card (RowIndex choices F)), (e.symm i).integral g f x
  exact (e.symm.sum_comp (fun J : RowIndex choices F => J.integral g f x)).symm

end SKUpper.Marked.NativeSchedule
