module
public import SKUpper.Route.ScheduledSignedOuterSections
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
public import SKUpper.Assemblies.VI.ReservedInvertibleRankTransportV13
import all SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Route.FusionUnitScheduledIntegration
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical BigOperators
namespace SKUpper.Route.MarkedHeat
open Marked.NativeSchedule

open private SKUpper.Route.measurable_withinMove_on_shape from SKUpper.Route.ScheduledSignedOuterSections
open private SKUpper.Route.sample_canonical SKUpper.Route.canonical_canonical
  from SKUpper.Route.FusionUnitScheduledIntegration

theorem measurable_scheduledAppend_slot {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (choices : SourceChoices D) (F : HistoryFamily I k)
    (P : (x : I) → AddressedAppend (F.history x) → ℝ)
    (s : MoveSlot F.ref.vertices k)
    (hP : ∀ c : Patterns D F s,
      Measurable (fun p : PatternFiber c => P p.val.1 ((cellOf choices c).append p))) :
    Measurable (fun p : I × (ℝ × ℝ) =>
      P p.1 ((s.sample p.2).apply (H := F.history p.1) (sourceAt choices F p.1))) := by
  let _ := Fintype.ofFinite (Patterns D F s)
  let cellSet (c : Patterns D F s) : Set (I × (ℝ × ℝ)) := {p | s.pattern D F p = c.val}
  let piece (c : Patterns D F s) (p : I × (ℝ × ℝ)) : ℝ :=
    if hp : p ∈ cellSet c then P p.1 ((cellOf choices c).append ⟨p,hp⟩) else 0
  have hPiece (c : Patterns D F s) : Measurable (piece c) := by
    have hc : MeasurableSet (cellSet c) :=
      measurableSet_eq_fun (s.measurable_pattern D F) measurable_const
    apply measurable_of_restrict_of_restrict_compl hc
    · change Measurable (fun p : PatternFiber c => piece c p.val)
      simp_rw [show ∀ p : PatternFiber c, piece c p.val = P p.val.1 ((cellOf choices c).append p) from
        fun p => dite_eq_left p.property]
      exact hP c
    · let outside := (cellSet c)ᶜ
      change Measurable (fun p : outside => piece c p.val)
      simp_rw [show ∀ p : outside, piece c p.val = 0 from fun p => dite_eq_right p.property]
      exact measurable_const
  have hSum : Measurable (fun p => ∑ c : Patterns D F s, piece c p) :=
    Finset.measurable_fun_sum _ (fun c _ => hPiece c)
  have hRead (p : I × (ℝ × ℝ)) :
      (∑ c : Patterns D F s, piece c (p.1,s.canonical p.2)) =
        P p.1 ((s.sample p.2).apply (H := F.history p.1) (sourceAt choices F p.1)) := by
    let y := (p.1,s.canonical p.2)
    let c := pointPattern D F s y
    have hy : y ∈ cellSet c := rfl
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · change piece c y = _
      simp only [piece,dite_eq_left hy]
      rw [← sample_canonical s p.2,
        sourceAt_sample choices c ⟨y,hy⟩ (canonical_canonical s p.2)]
    · intro b _ hb
      exact dite_eq_right (fun h => hb (Subtype.ext h.symm))
  convert hSum.comp (measurable_fst.prodMk ((measurable_canonical s).comp measurable_snd)) using 1
  funext p
  exact (hRead p).symm

theorem measurable_scheduledAppend_integral {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (choices : SourceChoices D) (F : HistoryFamily I k) (hk : 0 < k)
    (P : (x : I) → AddressedAppend (F.history x) → ℝ)
    (hP : ∀ (s : MoveSlot F.ref.vertices k) (c : Patterns D F s),
      Measurable (fun p : PatternFiber c => P p.val.1 ((cellOf choices c).append p))) :
    Measurable (fun x => withinMoveIntegral (D := D) (F.history x)
      (fun v => P x (v.apply (H := F.history x) (sourceAt choices F x)))) :=
  measurable_withinMove_on_shape D F.scheduledSkeleton hk
    (fun x v => P x (v.apply (H := F.history x) (sourceAt choices F x)))
    (fun s => measurable_scheduledAppend_slot choices F P s (hP s))

theorem canonicalWithinMoveIntegral_eq {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (hk : 0 < k)
    (A : AddressedSource D H) (B : AddressedSource D J)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (P : AddressedAppend H → ℝ) (Q : AddressedAppend J → ℝ)
    (h : ∀ {U : AddressedAppend H} {V : AddressedAppend J}, ReservedAppendRelabelV8 R U V → P U = Q V) :
    withinMoveIntegral (D := D) H (fun u => P (u.apply A)) =
      withinMoveIntegral (D := D) J (fun v => Q (v.apply B)) := by
  apply R.moveTransport.within_eq_of_inverse_congrV13 R.hasRankInverseV13
  exact (reservedWithinMove_ae_legalV9 D H hk).mono fun u hu =>
    h (reservedCanonicalMoveRelabelV9 R A B hA hB u hu)

def rankHistoryRelabelRefl {k : ℕ} (H : HistoryTree k) :
    ReservedSkeletonRelabelV7 H.skeleton H.skeleton :=
  ⟨Equiv.refl _, Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem measurable_actualAppend_integral {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (choices : SourceChoices D) (geometry : AllGeometry choices) (F : HistoryFamily I k) (hk : 0 < k)
    (P : (x : I) → AddressedAppend (F.history x) → ℝ)
    (hP : ∀ (s : MoveSlot F.ref.vertices k) (c : Patterns D F s),
      Measurable (fun p : PatternFiber c => P p.val.1 ((cellOf choices c).append p)))
    (hRelabel : ∀ (x : I) {U V : AddressedAppend (F.history x)},
      ReservedAppendRelabelV8 (rankHistoryRelabelRefl (F.history x)) U V → P x U = P x V) :
    Measurable (fun x => withinMoveIntegral (D := D) (F.history x)
      (fun v => P x (v.apply (choices k (F.history x))))) := by
  convert measurable_scheduledAppend_integral choices F hk P hP using 1
  funext x
  exact canonicalWithinMoveIntegral_eq (rankHistoryRelabelRefl (F.history x)) hk
    (choices k (F.history x)) (sourceAt choices F x) (geometry k (F.history x))
    (sourceAt_geometry choices geometry F x) (P x) (P x) (hRelabel x)

theorem measurable_actualDoubleAppend_integral {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (choices : SourceChoices D) (geometry : AllGeometry choices) (F : HistoryFamily I k) (hk : 0 < k)
    (P : (x : I) → (U : AddressedAppend (F.history x)) → AddressedAppend U.after → ℝ)
    (hP : ∀ (s : MoveSlot F.ref.vertices k) (c : Patterns D F s)
      (r : MoveSlot (cellOf choices c).template.after.vertices (cellOf choices c).template.arity)
      (d : Patterns D (cellOf choices c).output r),
        Measurable (fun p : PatternFiber d =>
          P p.val.1.val.1 ((cellOf choices c).append p.val.1) ((cellOf choices d).append p)))
    (hInner : ∀ (x : I) (U : AddressedAppend (F.history x)) {V W : AddressedAppend U.after},
      ReservedAppendRelabelV8 (rankHistoryRelabelRefl U.after) V W → P x U V = P x U W)
    (hOuter : ∀ (x : I) {U V : AddressedAppend (F.history x)},
      ReservedAppendRelabelV8 (rankHistoryRelabelRefl (F.history x)) U V →
      withinMoveIntegral (D := D) U.after (fun u => P x U (u.apply (choices U.arity U.after))) =
      withinMoveIntegral (D := D) V.after (fun v => P x V (v.apply (choices V.arity V.after)))) :
    Measurable (fun x => withinMoveIntegral (D := D) (F.history x) (fun u =>
      let U := u.apply (choices k (F.history x))
      withinMoveIntegral (D := D) U.after (fun v => P x U (v.apply (choices U.arity U.after))))) := by
  let read (x : I) (U : AddressedAppend (F.history x)) :=
    withinMoveIntegral (D := D) U.after (fun v => P x U (v.apply (choices U.arity U.after)))
  apply measurable_actualAppend_integral choices geometry F hk read _ hOuter
  intro s c
  let C := cellOf choices c
  let Q (p : PatternFiber c) (B : AddressedAppend (C.output.history p)) :=
    P p.val.1 (C.append p) B
  exact measurable_actualAppend_integral choices geometry C.output (Nat.zero_lt_of_lt C.template.first.isLt)
    Q (hP s c) (fun p => hInner p.val.1 (C.append p))

end SKUpper.Route.MarkedHeat
