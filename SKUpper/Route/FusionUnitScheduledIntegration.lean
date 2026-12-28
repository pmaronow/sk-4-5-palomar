module
public import SKUpper.Marked.UnweightedScheduledShapes
public import SKUpper.Route.FusionUnitScheduledMasks
public import SKUpper.Route.FusionUnitSectionCoordinates
public import SKUpper.Route.FusionUnitBudget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route

open Marked.NativeSchedule
open Marked.NativeSchedule.RowIndex (transferSlot)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem sample_canonical {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) :
    s.sample (s.canonical w) = s.sample w := by
  cases s with
  | oldPair _ => rfl
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

private theorem canonical_canonical {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) :
    s.canonical (s.canonical w) = s.canonical w := by
  calc
    _ = MoveSlot.args (s.sample (s.canonical w)) := (MoveSlot.args_sample ..).symm
    _ = s.canonical w := by rw [sample_canonical, MoveSlot.args_sample]

private theorem sample_ofMove_args {v k : ℕ} (u : WithinMove v k) :
    (MoveSlot.ofMove u).sample (MoveSlot.args u) = u := by
  cases u with
  | oldPair _ _ _ => rfl
  | oldFresh _ a | same a | branch a _ => rcases a with _ | ⟨_,_⟩ <;> rfl
  | separate a b => rcases a with _ | ⟨_,_⟩ <;> rcases b with _ | ⟨_,_⟩ <;> rfl

private theorem second_bareWeight_transport {k : ℕ} {H : HistoryTree k}
    {A B : AddressedAppend H} (e : A = B) (D : Trial)
    (s : MoveSlot B.after.vertices B.arity) (w : ℝ × ℝ) :
    fusionUnitCoefficient D A.after.skeleton ((transferSlot e s).sample w) =
      fusionUnitCoefficient D B.after.skeleton (s.sample w) := by
  cases e
  rfl

section Scheduled

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)
  (f : ScheduledMoveRows.Readout (pipeline choices g F))

abbrev FusionRanks (I : Type) := (I × (ℝ × ℝ)) × (ℝ × ℝ)

local instance rowIndexFintype : Fintype (RowIndex choices F) := Fintype.ofFinite _

def fusionUnitScheduledInner (x : I) (u : WithinMove (F.history x).vertices k) : ℝ :=
  fusionUnitMoveIntegral (D := D) (u.apply ((pipeline choices g F).first x)).after (f x u)

def fusionUnitScheduledValue (x : I) : ℝ :=
  fusionUnitMoveIntegral (D := D) (F.history x) (fusionUnitScheduledInner g F f x)

namespace FusionUnitRow

def secondWeight (J : RowIndex choices F) (z : FusionRanks I) : ℝ :=
  if h : z ∈ J.canonicalDomain then
    let p := J.canonicalLift ⟨z,h⟩
    fusionUnitCoefficient D (J.firstCell.output.history p.val.1).skeleton
      (J.right.sample p.val.2)
  else 0

theorem measurable_secondWeight (J : RowIndex choices F) :
    Measurable (secondWeight F J) :=
  J.measurable_canonicalRead _
    (J.right.measurable_unitCoefficient J.firstCell.output measurable_subtype_coe.fst
      measurable_subtype_coe.snd)

def secondDensity (J : RowIndex choices F) (z : FusionRanks I) : ℝ :=
  secondWeight F J z * J.unweightedPayoff g f z

theorem measurable_secondDensity (J : RowIndex choices F)
    (hm : Measurable (J.unweightedPayoff g f)) : Measurable (secondDensity g F f J) :=
  (measurable_secondWeight F J).mul hm

private theorem secondWeight_eq {J : RowIndex choices F} {z : FusionRanks I}
    (h : z ∈ J.canonicalDomain) :
    secondWeight F J z =
      fusionUnitCoefficient D (J.firstAppend g z.1.1 z.1.2).after.skeleton
        ((J.secondSlot g z.1.1 z.1.2).sample z.2) := by
  let p := J.canonicalLift ⟨z,h⟩
  have hp : J.flatten p = z := J.flatten_canonicalLift ⟨z,h⟩
  have hc : J.left.canonical p.val.1.val.2 = p.val.1.val.2 :=
    (J.canonicalLift_mem ⟨z,h⟩).1
  have hg : J.firstGuard p.val.1.val := ⟨p.val.1.property,hc⟩
  unfold secondWeight
  rw [dite_eq_left h]
  change fusionUnitCoefficient D (J.firstCell.output.history p.val.1).skeleton (J.right.sample p.val.2) = _
  rw [← hp]
  change _ = fusionUnitCoefficient D (J.firstAppend g p.val.1.val.1 p.val.1.val.2).after.skeleton
    ((J.secondSlot g p.val.1.val.1 p.val.1.val.2).sample p.val.2)
  rw [RowIndex.secondSlot, dite_eq_left hg]
  exact (second_bareWeight_transport (J.firstAppend_eq g p.val.1 hc) D J.right p.val.2).symm

private theorem secondDensity_zero (J : RowIndex choices F) {z : FusionRanks I}
    (h : z ∉ J.canonicalDomain) : secondDensity g F f J z = 0 := by
  simp [secondDensity, secondWeight, h]

end FusionUnitRow

private theorem key_rowAt (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (hw : l.canonical w = w)
    (s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity)
    (v : ℝ × ℝ) : (rowAt g F l x w hw s v).shapeKey = (l.rankShape,s.rankShape) :=
  Prod.ext rfl (transferSlot_rankShape (sampledFirst_eq g F l x w hw).symm s)

private theorem key_secondSlot {J : RowIndex choices F} {z : FusionRanks I}
    (h : z ∈ J.canonicalDomain) : (J.secondSlot g z.1.1 z.1.2).rankShape = J.right.rankShape := by
  obtain ⟨p,hp,he⟩ := h
  rw [← he]
  exact J.secondSlot_rankShape g p.val.1 hp.1

private theorem canonical_sum {a b : ReservedMoveShape} {z : FusionRanks I}
    (J : RowIndex choices F) (hk : J.shapeKey = (a,b)) (hz : z ∈ J.canonicalDomain)
    (E : RowIndex choices F → ℝ) (hoff : ∀ K, z ∉ K.canonicalDomain → E K = 0) :
    (∑ K : RowIndex choices F, if K.shapeKey = (a,b) then E K else 0) = E J := by
  rw [Finset.sum_eq_single_of_mem J (Finset.mem_univ J)]
  · rw [ite_eq_left hk]
  · intro K _ hn
    by_cases hK : K.shapeKey = (a,b)
    · rw [ite_eq_left hK, hoff K (fun hm => hn
        (K.eq_of_canonicalDomain_shapes J z hm hz (hK.trans hk.symm)))]
    · rw [ite_eq_right hK]

private theorem raw_read_eq_sum (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (hw : l.canonical w = w)
    (s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity)
    (v : ℝ × ℝ) :
    f x (l.sample w) (s.sample v) =
      ∑ J : RowIndex choices F, if J.shapeKey = (l.rankShape,s.rankShape) then
        J.unweightedPayoff g f ((x,w),s.canonical v) else 0 := by
  let u := s.canonical v
  let J := rowAt g F l x w hw s u
  have hz := rowAt_canonicalDomain g F l x w hw s u (canonical_canonical s v)
  have hzero (K : RowIndex choices F) (h : ((x,w),u) ∉ K.canonicalDomain) :
      K.unweightedPayoff g f ((x,w),u) = 0 := by
    rw [RowIndex.unweightedPayoff, indicator_of_notMem h]
  rw [canonical_sum F J (key_rowAt g F l x w hw s u) hz _ hzero]
  rw [RowIndex.unweightedPayoff, indicator_of_mem hz]
  change _ = f x (l.sample w) (((rowAt g F l x w hw s u).secondSlot g x w).sample u)
  rw [rowAt_secondSlot, sample_canonical]

private theorem innerSections (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f)) :
    ∀ x u, FusionUnitMoveMeasurableV5 (D := D) (u.apply ((pipeline choices g F).first x)).after
      (f x u) := by
  intro x
  suffices ∀ (l : MoveSlot F.ref.vertices k) (w : ℝ × ℝ), l.canonical w = w →
      FusionUnitMoveMeasurableV5 (D := D) (sampledFirst g F l x w).after (f x (l.sample w)) by
    intro u
    let l := MoveSlot.ofMove u
    let w := MoveSlot.args u
    have he : l.sample w = u := sample_ofMove_args u
    have hw : l.canonical w = w := by rw [← MoveSlot.args_sample, he]
    rw [← he]
    exact this l w hw
  intro l w hw
  apply fusionUnitMoveMeasurable_of_slotMeasurable
  intro s
  simp_rw [raw_read_eq_sum g F f l x w hw s]
  apply Finset.measurable_fun_sum
  intro J _
  by_cases hk : J.shapeKey = (l.rankShape,s.rankShape)
  · simpa only [ite_eq_left hk, Function.comp_def] using
      (hm J).comp (measurable_const.prodMk (measurable_canonical s))
  · simp only [ite_eq_right hk]
    exact measurable_const

private theorem bare_abs_le_one {v n : ℕ} (D : Trial) (T : MarkedSkeleton v n)
    (u : WithinMove v n) : |fusionUnitCoefficient D T u| ≤ 1 := by
  cases u <;> simp only [fusionUnitCoefficient, fusionUnitAddressWeight,
    fusionUnitFutureWeight]
  all_goals try split_ifs
  all_goals norm_num

private theorem secondDensity_abs_le {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ x u v, |f x u v| ≤ M) (J : RowIndex choices F) (z : FusionRanks I) :
    |FusionUnitRow.secondDensity g F f J z| ≤ M := by
  by_cases hz : z ∈ J.canonicalDomain
  · rw [FusionUnitRow.secondDensity, FusionUnitRow.secondWeight_eq g F hz,
      RowIndex.unweightedPayoff, indicator_of_mem hz, abs_mul]
    exact (mul_le_mul_of_nonneg_right (bare_abs_le_one D _ _) (abs_nonneg _)).trans
      (by simpa only [one_mul] using bound z.1.1 _ _)
  · simpa only [FusionUnitRow.secondDensity_zero g F f J hz, abs_zero] using hM

private theorem paid_read_eq_sum (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (hw : l.canonical w = w)
    (s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity)
    (v : ℝ × ℝ) :
    fusionUnitCoefficient D (sampledFirst g F l x w).after.skeleton (s.sample v) *
        f x (l.sample w) (s.sample v) =
      ∑ J : RowIndex choices F, if J.shapeKey = (l.rankShape,s.rankShape) then
        FusionUnitRow.secondDensity g F f J ((x,w),s.canonical v) else 0 := by
  let u := s.canonical v
  let J := rowAt g F l x w hw s u
  have hz := rowAt_canonicalDomain g F l x w hw s u (canonical_canonical s v)
  rw [canonical_sum F J (key_rowAt g F l x w hw s u) hz _
    (fun K h => FusionUnitRow.secondDensity_zero g F f K h)]
  rw [FusionUnitRow.secondDensity, FusionUnitRow.secondWeight_eq g F hz,
    RowIndex.unweightedPayoff, indicator_of_mem hz]
  change _ = fusionUnitCoefficient D (sampledFirst g F l x w).after.skeleton
      (((rowAt g F l x w hw s u).secondSlot g x w).sample u) *
    f x (l.sample w) (((rowAt g F l x w hw s u).secondSlot g x w).sample u)
  rw [rowAt_secondSlot, sample_canonical]

private theorem second_shape_of_mem (J : RowIndex choices F)
    (l : MoveSlot F.ref.vertices k) (hl : J.left = l) (x : I) (w v : ℝ × ℝ)
    (hz : ((x,w),v) ∈ J.canonicalDomain) :
    ∃ s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity,
      J.right.rankShape = s.rankShape := by
  subst l
  exact ⟨J.secondSlot g x w, (key_secondSlot g F hz).symm⟩

private theorem inner_eq_row_sum
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M)
    (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ) (hw : l.canonical w = w) :
    fusionUnitScheduledInner g F f x (l.sample w) =
      ∑ J : RowIndex choices F, if J.left = l then
        ∫ v, FusionUnitRow.secondDensity g F f J ((x,w),J.right.canonical v)
          ∂rankPairLaw D J.right.usage else 0 := by
  let U := sampledFirst g F l x w
  let S := MoveSlot U.after.vertices U.arity
  let d (s : S) (J : RowIndex choices F) (v : ℝ × ℝ) :=
    if J.shapeKey = (l.rankShape,s.rankShape) then
      FusionUnitRow.secondDensity g F f J ((x,w),s.canonical v) else 0
  have hInt (s : S) (J : RowIndex choices F) : Integrable (d s J) (rankPairLaw D s.usage) := by
    by_cases hk : J.shapeKey = (l.rankShape,s.rankShape)
    · have ht : Measurable (d s J) := by
        simpa only [d, ite_eq_left hk, Function.comp_def] using
          (FusionUnitRow.measurable_secondDensity g F f J (hm J)).comp
            (measurable_const.prodMk (measurable_canonical s))
      exact Integrable.of_bound ht.aestronglyMeasurable M (.of_forall fun v => by
        rw [Real.norm_eq_abs]
        simpa only [d, ite_eq_left hk] using secondDensity_abs_le g F f hM bound J ((x,w),s.canonical v))
    · simpa only [d, ite_eq_right hk] using (integrable_const (μ := rankPairLaw D s.usage) (0 : ℝ))
  let term (s : S) (J : RowIndex choices F) := ∫ v, d s J v ∂rankPairLaw D s.usage
  calc
    fusionUnitScheduledInner g F f x (l.sample w) =
        ∑ s : S, ∫ v, ∑ J : RowIndex choices F, d s J v ∂rankPairLaw D s.usage := by
      unfold fusionUnitScheduledInner
      rw [fusionUnitMoveIntegral_eq_rankSlots U.after (f x (l.sample w))
        (innerSections g F f hm x (l.sample w)) hM (bound x (l.sample w))]
      apply Finset.sum_congr rfl
      intro s _
      exact integral_congr_ae (.of_forall (paid_read_eq_sum g F f l x w hw s))
    _ = ∑ s : S, ∑ J : RowIndex choices F, term s J := by
      apply Finset.sum_congr rfl
      intro s _
      exact integral_finsetSum _ (fun J _ => hInt s J)
    _ = ∑ J : RowIndex choices F, ∑ s : S, term s J := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      by_cases hl : J.left = l
      · rw [ite_eq_left hl]
        by_cases hs : ∃ s : S, J.right.rankShape = s.rankShape
        · obtain ⟨s,hs⟩ := hs
          have hk : J.shapeKey = (l.rankShape,s.rankShape) :=
            Prod.ext (congrArg MoveSlot.rankShape hl) hs
          have hu : J.right.usage = s.usage := by
            simpa only [shapeUsage_rankShape] using congrArg shapeUsage hs
          have hc (v : ℝ × ℝ) : J.right.canonical v = s.canonical v := by
            simp only [canonical_eq_usage, hu]
          rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
          · simp only [term, d, ite_eq_left hk, hu, hc]
          · intro t _ ht
            have hn : J.shapeKey ≠ (l.rankShape,t.rankShape) := by
              intro he
              exact ht (rankShape_injective ((congrArg Prod.snd he).symm.trans hs))
            simp [term, d, hn]
        · have hzero : ∀ v : ℝ × ℝ, ((x,w),v) ∉ J.canonicalDomain := fun v hz =>
            hs (second_shape_of_mem g F J l hl x w v hz)
          have hz (s : S) : J.shapeKey ≠ (l.rankShape,s.rankShape) :=
            fun he => hs ⟨s,congrArg Prod.snd he⟩
          have hDensity (v : ℝ × ℝ) : FusionUnitRow.secondDensity g F f J ((x,w),v) = 0 :=
            FusionUnitRow.secondDensity_zero g F f J (hzero v)
          simp [term, d, hz, hDensity]
      · rw [ite_eq_right hl]
        have hz (s : S) : J.shapeKey ≠ (l.rankShape,s.rankShape) :=
          fun he => hl (rankShape_injective (congrArg Prod.fst he))
        simp [term, d, hz]

private theorem inner_slot_measurable
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M)
    (l : MoveSlot F.ref.vertices k) :
    Measurable (fun t : I × (ℝ × ℝ) => fusionUnitScheduledInner g F f t.1 (l.sample t.2)) := by
  have he (t : I × (ℝ × ℝ)) :
      fusionUnitScheduledInner g F f t.1 (l.sample t.2) =
        ∑ J : RowIndex choices F, if J.left = l then
          ∫ v, FusionUnitRow.secondDensity g F f J ((t.1,l.canonical t.2),J.right.canonical v)
          ∂rankPairLaw D J.right.usage else 0 := by
    simpa only [sample_canonical] using
      inner_eq_row_sum g F f hm hM bound l t.1 (l.canonical t.2) (canonical_canonical l t.2)
  simp_rw [he]
  apply Finset.measurable_fun_sum
  intro J _
  by_cases hl : J.left = l
  · simp only [ite_eq_left hl]
    have hd := (FusionUnitRow.measurable_secondDensity g F f J (hm J)).comp
      (((measurable_fst.comp measurable_fst).prodMk
        ((measurable_canonical l).comp (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_canonical J.right).comp measurable_snd))
    exact hd.stronglyMeasurable.integral_prod_right'.measurable
  · simp only [ite_eq_right hl]
    exact measurable_const

theorem fusionUnitScheduled_borel
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M) :
    (∀ x u, FusionUnitMoveMeasurableV5 (D := D) (u.apply ((pipeline choices g F).first x)).after (f x u)) ∧
    (∀ x, FusionUnitMoveMeasurableV5 (D := D) (F.history x) (fusionUnitScheduledInner g F f x)) ∧
    Measurable (fusionUnitScheduledValue g F f) := by
  have hInner := innerSections g F f hm
  have hSlot := inner_slot_measurable g F f hm hM bound
  have hOuter (x : I) : FusionUnitMoveMeasurableV5 (D := D) (F.history x)
      (fusionUnitScheduledInner g F f x) := by
    apply fusionUnitMoveMeasurable_of_slotMeasurable
    intro l
    have hpair : Measurable (fun w : ℝ × ℝ => (x,w)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (hSlot l).comp hpair
  let B := (7 * ((k + 2 : ℕ) : ℝ)^2 + 4 * ((k + 2 : ℕ) : ℝ)) * M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBound (x : I) (u : WithinMove (F.history x).vertices k) :
      |fusionUnitScheduledInner g F f x u| ≤ B := by
    let U := u.apply ((pipeline choices g F).first x)
    have hconst := abs_fusionUnitMoveIntegral_le (D := D) U.after (f x u) hM (bound x u)
    refine hconst.trans (mul_le_mul_of_nonneg_right ?_ hM)
    have hk := (Marked.addressedAppend_arity_bounds U).2
    have ha : (U.arity : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hk
    gcongr
  refine ⟨hInner, hOuter, ?_⟩
  have he (x : I) : fusionUnitScheduledValue g F f x =
      ∑ l : MoveSlot F.ref.vertices k, ∫ w,
        fusionUnitCoefficient D (F.history x).skeleton (l.sample w) *
          fusionUnitScheduledInner g F f x (l.sample w) ∂rankPairLaw D l.usage :=
    fusionUnitMoveIntegral_eq_rankSlots (F.history x) _ (hOuter x) hB (hBound x)
  rw [funext he]
  exact Finset.measurable_fun_sum _ (fun l _ =>
    ((l.measurable_unitCoefficient F measurable_fst measurable_snd).mul
      (hSlot l)).stronglyMeasurable.integral_prod_right'.measurable)

end Scheduled

end SKUpper.Route
