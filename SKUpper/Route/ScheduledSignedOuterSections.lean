module
public import SKUpper.Route.ScheduledSignedSections
public import SKUpper.Marked.NativeHistorySchedule
import all SKUpper.Route.FusionUnitScheduledIntegration
import all SKUpper.Route.ScheduledSignedSections
import all SKUpper.Route.FusionUnitSectionCoordinates
import SKUpper.Assemblies.VI.ReservedSourceBoundsV4

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route

open Marked.NativeSchedule
open Marked.NativeSchedule.RowIndex (transferSlot)
open PrivateForkGeometry (withinMoveSectionTestsV6)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open private SKUpper.Route.raw_read_eq_sum from SKUpper.Route.FusionUnitScheduledIntegration
open private SKUpper.Route.sample_canonical from SKUpper.Route.FusionUnitScheduledIntegration
open private SKUpper.Route.canonical_canonical from SKUpper.Route.FusionUnitScheduledIntegration
open private SKUpper.Route.rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections
open private SKUpper.Route.measurable_discreteRead from SKUpper.Route.FusionUnitSectionCoordinates

private theorem measurable_withinMove_on_shape {Y : Type} [MeasurableSpace Y] {v k : ℕ}
    (D : Trial) (T : ScheduledSkeleton Y v k) (hk : 0 < k)
    (f : Y → WithinMove v k → ℝ)
    (hm : ∀ s : MoveSlot v k, Measurable (fun z : Y × (ℝ × ℝ) => f z.1 (s.sample z.2))) :
    Measurable (fun y => rankedSourceEvaluation D (T.skeleton y) (withinMoveSectionTestsV6 (f y))) := by
  let _ : MeasurableSpace (MoveSlot v k) := ⊤
  let _ : DiscreteMeasurableSpace (MoveSlot v k) := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (AddressSlot v) := ⊤
  let _ : DiscreteMeasurableSpace (AddressSlot v) := ⟨fun _ => trivial⟩
  have hs : Measurable (AddressSlot.ofChoice (v := v)) :=
    measurable_fun_sum (measurable_of_countable _)
      ((measurable_of_countable AddressSlot.free).comp measurable_fst)
  have hr : Measurable (AddressSlot.rank (v := v)) := measurable_fun_sum measurable_const measurable_snd
  have read {Z : Type} [MeasurableSpace Z] {y : Z → Y} {s : Z → MoveSlot v k}
      {w : Z → ℝ × ℝ} (hy : Measurable y) (hs : Measurable s) (hw : Measurable w) :
      Measurable (fun z => f (y z) ((s z).sample (w z))) :=
    measurable_discreteRead hs (hy.prodMk hw)
      (f := fun s p => f p.1 (s.sample p.2)) hm
  have ea (a : AddressChoice v) : (AddressSlot.ofChoice a).sample (AddressSlot.rank a) = a :=
    AddressSlot.choice_ofChoice a
  apply jointRankedEvaluation D T hk
  · intro i j
    by_cases hij : i ≠ j
    · have hpair : Measurable (fun y : Y => (y,((0,0) : ℝ × ℝ))) :=
        measurable_id.prodMk measurable_const
      simpa only [withinMoveSectionTestsV6, dite_eq_left hij, MoveSlot.sample, Function.comp_def] using
        ((hm (.oldPair ⟨(i,j),hij⟩)).comp hpair)
    · simp only [withinMoveSectionTestsV6, dite_eq_right hij]
      exact measurable_const
  · intro i
    have h := read (Z := Y × AddressChoice v) measurable_fst
      (((measurable_of_countable (MoveSlot.oldFresh i)).comp hs).comp measurable_snd)
      ((hr.comp measurable_snd).prodMk (measurable_const (a := (0 : ℝ))))
    simpa only [withinMoveSectionTestsV6, Function.comp_def, MoveSlot.sample, ea] using h
  · have h := read (Z := (Y × AddressChoice v) × AddressChoice v)
      (measurable_fst.comp measurable_fst)
      ((measurable_of_countable (fun a : AddressSlot v × AddressSlot v => MoveSlot.separate a.1 a.2)).comp
        ((hs.comp (measurable_snd.comp measurable_fst)).prodMk (hs.comp measurable_snd)))
      ((hr.comp (measurable_snd.comp measurable_fst)).prodMk (hr.comp measurable_snd))
    simpa only [withinMoveSectionTestsV6, Function.comp_def, MoveSlot.sample, ea] using h
  · have h := read (Z := Y × AddressChoice v) measurable_fst
      (((measurable_of_countable (MoveSlot.same (k := k))).comp hs).comp measurable_snd)
      ((hr.comp measurable_snd).prodMk (measurable_const (a := (0 : ℝ))))
    simpa only [withinMoveSectionTestsV6, Function.comp_def, MoveSlot.sample, ea] using h
  · have h := read (Z := (Y × AddressChoice v) × ℝ) (measurable_fst.comp measurable_fst)
      (((measurable_of_countable (MoveSlot.branch (k := k))).comp hs).comp
        (measurable_snd.comp measurable_fst))
      ((hr.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    simpa only [withinMoveSectionTestsV6, Function.comp_def, MoveSlot.sample, ea] using h
  · exact measurable_const

private def transferMove {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H} (e : A = B)
    (v : WithinMove B.after.vertices B.arity) : WithinMove A.after.vertices A.arity :=
  e.symm ▸ v

private theorem transferMove_sample {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (e : A = B) (s : MoveSlot B.after.vertices B.arity) (w : ℝ × ℝ) :
    transferMove e (s.sample w) = (transferSlot e s).sample w := by
  cases e
  rfl

private theorem withinMoveIntegral_transfer {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A B : AddressedAppend H} (e : A = B) (f : WithinMove A.after.vertices A.arity → ℝ) :
    withinMoveIntegral (D := D) B.after (fun v => f (transferMove e v)) =
      withinMoveIntegral (D := D) A.after f := by
  cases e
  rfl

section Schedule

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)
  (f : ScheduledMoveRows.Readout (pipeline choices g F))

local instance signedRowIndexFintype : Fintype (RowIndex choices F) := Fintype.ofFinite _

private def signedInner (x : I) (u : WithinMove (F.history x).vertices k) : ℝ :=
  withinMoveIntegral (D := D) (u.apply ((pipeline choices g F).first x)).after (f x u)

private def onFirstPattern {l : MoveSlot F.ref.vertices k} (c : Patterns D F l) (p : PatternFiber c)
    (u : WithinMove (cellOf choices c).output.ref.vertices (cellOf choices c).template.arity) : ℝ :=
  if h : l.canonical p.val.2 = p.val.2 then
    f p.val.1 (l.sample p.val.2) (transferMove (sourceAt_sample choices c p h) u)
  else 0

private theorem measurable_onFirstPattern
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {l : MoveSlot F.ref.vertices k} (c : Patterns D F l)
    (s : MoveSlot (cellOf choices c).output.ref.vertices (cellOf choices c).template.arity) :
    Measurable (fun z : PatternFiber c × (ℝ × ℝ) => onFirstPattern g F f c z.1 (s.sample z.2)) := by
  let read (z : PatternFiber c × (ℝ × ℝ)) := ∑ J : RowIndex choices F,
    if J.shapeKey = (l.rankShape,s.rankShape) then
      J.unweightedPayoff g f (z.1.val,s.canonical z.2) else 0
  have hread : Measurable read := by
    apply Finset.measurable_fun_sum
    intro J _
    by_cases hk : J.shapeKey = (l.rankShape,s.rankShape)
    · simpa only [ite_eq_left hk, Function.comp_def] using
        (hm J).comp ((measurable_subtype_coe.comp measurable_fst).prodMk
          ((measurable_canonical s).comp measurable_snd))
    · simp only [ite_eq_right hk]
      exact measurable_const
  have hw : Measurable (fun z : PatternFiber c × (ℝ × ℝ) => z.1.val.2) :=
    measurable_subtype_coe.snd.comp measurable_fst
  have hc : MeasurableSet {z : PatternFiber c × (ℝ × ℝ) | l.canonical z.1.val.2 = z.1.val.2} :=
    measurableSet_eq_fun ((measurable_canonical l).comp hw) hw
  have hh : Measurable (fun z : PatternFiber c × (ℝ × ℝ) =>
      if l.canonical z.1.val.2 = z.1.val.2 then read z else (0 : ℝ)) :=
    Measurable.ite hc hread (measurable_const (a := (0 : ℝ)))
  convert hh using 1
  funext z
  by_cases h : l.canonical z.1.val.2 = z.1.val.2
  · rw [onFirstPattern, dite_eq_left h, ite_eq_left h, transferMove_sample]
    let e := sourceAt_sample choices c z.1 h
    exact (raw_read_eq_sum g F f l z.1.val.1 z.1.val.2 h (transferSlot e s) z.2).trans
      (by simp only [read, transferSlot_rankShape, transferSlot_canonical])
  · simp only [onFirstPattern, dite_eq_right h, ite_eq_right h]

private theorem measurable_firstPatternIntegral
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {l : MoveSlot F.ref.vertices k} (c : Patterns D F l) :
    Measurable (fun p : PatternFiber c =>
      withinMoveIntegral (D := D) ((cellOf choices c).output.history p) (onFirstPattern g F f c p)) := by
  let C := cellOf choices c
  let T := C.output.scheduledSkeleton
  have hk := Nat.zero_lt_of_lt C.template.first.isLt
  exact measurable_withinMove_on_shape D T hk (onFirstPattern g F f c)
    (measurable_onFirstPattern g F f hm c)

private theorem firstPatternIntegral_eq {l : MoveSlot F.ref.vertices k} (c : Patterns D F l)
    (p : PatternFiber c) (hp : l.canonical p.val.2 = p.val.2) :
    withinMoveIntegral (D := D) ((cellOf choices c).output.history p) (onFirstPattern g F f c p) =
      signedInner g F f p.val.1 (l.sample p.val.2) := by
  have hf : onFirstPattern g F f c p = fun v =>
      f p.val.1 (l.sample p.val.2) (transferMove (sourceAt_sample choices c p hp) v) := by
    funext v
    rw [onFirstPattern, dite_eq_left hp]
  rw [hf]
  exact withinMoveIntegral_transfer (D := D) (sourceAt_sample choices c p hp)
    (f p.val.1 (l.sample p.val.2))

private theorem measurable_signedInner_slot
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    (l : MoveSlot F.ref.vertices k) :
    Measurable (fun p : I × (ℝ × ℝ) => signedInner g F f p.1 (l.sample p.2)) := by
  let _ := Fintype.ofFinite (Patterns D F l)
  let patternSet (c : Patterns D F l) : Set (I × (ℝ × ℝ)) :=
    {p | l.pattern D F p = c.val}
  let partialRead (c : Patterns D F l) (p : I × (ℝ × ℝ)) :=
    if hp : p ∈ patternSet c then
      withinMoveIntegral (D := D) ((cellOf choices c).output.history ⟨p,hp⟩)
        (onFirstPattern g F f c ⟨p,hp⟩)
    else 0
  have hread (c : Patterns D F l) : Measurable (partialRead c) := by
    have hs : MeasurableSet (patternSet c) :=
      measurableSet_eq_fun (l.measurable_pattern D F) measurable_const
    apply measurable_of_restrict_of_restrict_compl hs
    · change Measurable (fun p : PatternFiber c => partialRead c p.val)
      have he (p : PatternFiber c) : partialRead c p.val =
          withinMoveIntegral (D := D) ((cellOf choices c).output.history p) (onFirstPattern g F f c p) :=
        dite_eq_left (show p.val ∈ patternSet c from p.property)
      simp_rw [he]
      exact measurable_firstPatternIntegral g F f hm c
    · let Q : Set (I × (ℝ × ℝ)) := (patternSet c)ᶜ
      change Measurable (fun p : Q => partialRead c p.val)
      have he (p : Q) : partialRead c p.val = 0 := dite_eq_right p.property
      simp_rw [he]
      exact measurable_const
  have hSum : Measurable (fun p => ∑ c : Patterns D F l, partialRead c p) :=
    Finset.measurable_fun_sum _ (fun c _ => hread c)
  have hp (p : I × (ℝ × ℝ)) :
      (∑ c : Patterns D F l, partialRead c p) = partialRead (pointPattern D F l p) p := by
    rw [Finset.sum_eq_single_of_mem (pointPattern D F l p) (Finset.mem_univ _)]
    intro c _ hc
    have hn : p ∉ patternSet c := fun he => hc (Subtype.ext he.symm)
    simp only [partialRead, dite_eq_right hn]
  have he (p : I × (ℝ × ℝ)) :
      (∑ c : Patterns D F l, partialRead c (p.1,l.canonical p.2)) =
        signedInner g F f p.1 (l.sample p.2) := by
    rw [hp]
    dsimp only [partialRead]
    rw [dite_eq_left (show (p.1,l.canonical p.2) ∈
      patternSet (pointPattern D F l (p.1,l.canonical p.2)) from rfl)]
    rw [← sample_canonical l p.2]
    exact firstPatternIntegral_eq g F f (pointPattern D F l (p.1,l.canonical p.2))
      ⟨(p.1,l.canonical p.2),rfl⟩ (canonical_canonical l p.2)
  simpa only [Function.comp_def, he] using
    hSum.comp (measurable_fst.prodMk ((measurable_canonical l).comp measurable_snd))

theorem scheduledSignedOuterIntegrable_of_rawRows
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M) :
    ∀ x, ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D) (F.history x)
      (fun u => withinMoveIntegral (D := D) (u.apply ((pipeline choices g F).first x)).after (f x u)) := by
  intro x
  change ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D) (F.history x) (signedInner g F f x)
  have hSlots (l : MoveSlot (F.history x).vertices k) :
      Measurable (fun w => signedInner g F f x (l.sample w)) := by
    have hPair : Measurable (fun w : ℝ × ℝ => (x,w)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_signedInner_slot g F f hm l).comp hPair
  have hBorel :=
    fusionUnitMoveMeasurable_of_slotMeasurable (D := D) (F.history x) (signedInner g F f x) hSlots
  let B := (4 * ((k+2 : ℕ) : ℝ)^2 + 2 * ((k+2 : ℕ) : ℝ) + 1) * M
  apply signedWithinMoveIntegrable_of_rankedSections (F.history x) (signedInner g F f x)
    (rankedSections_of_borel (F.history x) (signedInner g F f x) hBorel)
    (M := B) (by unfold B; positivity)
  intro u
  let U := u.apply ((pipeline choices g F).first x)
  have hFinite := reservedWithinMoveIntegral_abs_leV4 (D := D) U.after
    (Nat.zero_lt_of_lt U.first.isLt) (f x u) hM (fun v _ => bound x u v)
  refine hFinite.trans (mul_le_mul_of_nonneg_right ?_ hM)
  have hn := (Marked.addressedAppend_arity_bounds U).2
  have ha : (U.arity : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  gcongr

end Schedule

theorem scheduledSignedAppendIntegrable_of_rawRows
    {I : Type} [MeasurableSpace I] {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (F : HistoryFamily I 4)
    (f : ScheduledMoveRows.Readout (pipeline choices g F))
    (hm : ∀ J : RowIndex choices F, Measurable (J.unweightedPayoff g f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M) (x : I) :
    ProtectedReuseChoiceV2.AppendIntegrable (connectedAt choices g F x) (f x) :=
  ⟨scheduledSignedInnerIntegrable_of_rawRows g F f hm hM bound x,
    scheduledSignedOuterIntegrable_of_rawRows g F f hm hM bound x⟩

end SKUpper.Route
