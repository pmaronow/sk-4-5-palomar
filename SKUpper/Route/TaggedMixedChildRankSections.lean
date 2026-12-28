module
public import SKUpper.Route.TaggedMixedChildTransport
public import SKUpper.Route.FreshReuseTailSections
import all SKUpper.Route.FreshReuseTailSections
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.ReservedPrivateForkChargeV6
import all SKUpper.Route.FusionUnitScheduledIntegration
import all SKUpper.Route.ScheduledSignedSections
import all SKUpper.Route.MeasuredProtectedComponents
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SKUpper.Route
open Marked.NativeSchedule
open PrivateForkGeometry (withinMoveSectionTestsV6)
open private FreshReuseTailSections.fixedFamily FreshReuseTailSections.fixedFamily_eq
    FreshReuseTailSections.sourceGeometry_cast FreshReuseTailSections.rankedSections_congr_legal
    from SKUpper.Route.FreshReuseTailSections
open private responseScalarRow_admissible varianceMap_order from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections
open private sample_canonical canonical_canonical from SKUpper.Route.FusionUnitScheduledIntegration
open private nativeChoices nativeGeometry from SKUpper.Route.MeasuredProtectedComponents

def taggedRawFour {k : ℕ} (D : Trial) {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin k) : ℝ :=
  taggedScalarSpinMoment D B.after.original (fun σ =>
    (Paper.spinSign (σ (B.keep.spin i) 0) * Paper.spinSign (σ (B.keep.spin j) 0)) *
    (Paper.spinSign (σ B.first 0) * Paper.spinSign (σ B.second 0)))

private theorem rawFour_measurable_on_cell {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {F : Marked.NativeSchedule.HistoryFamily Unit k} {s : SKUpper.Route.MoveSlot F.ref.vertices k}
    {c : Marked.NativeSchedule.Patterns D F s} (C : Marked.NativeSchedule.MoveCell c) (i j : Fin k) :
    Measurable (fun y : Marked.NativeSchedule.PatternFiber c => taggedRawFour D (C.append y) i j) := by
  let G := C.template.after.original
  let q (y : Marked.NativeSchedule.PatternFiber c) (r : ℕ) := varianceMap D (C.relevel y (G.level r))
  let R := responseScalarRow D
  have hVar := (varianceMap_order D hρ).1.monotone.measurable
  have hq (r : ℕ) : Measurable (fun y => q y r) := hVar.comp (C.measured (G.level r))
  let sign (a : SpinAddress G.tree) (z : Marked.RawSample 1 G.tree) :=
    Paper.spinSign (spinAt a z.2 0)
  have h (a) : Measurable (sign a) :=
    (measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
      ((measurable_observationLeafSpin G.tree a).comp measurable_snd)
  have hMeas := Marked.scheduledRecordIntegral R (responseScalarRow_admissible D hρ) q hq G.tree
    (((h (G.labels (C.template.keep.spin i))).mul (h (G.labels (C.template.keep.spin j)))).mul
      ((h (G.labels C.template.first)).mul (h (G.labels C.template.second))))
  exact hMeas

private theorem rawFour_sourceAt_borel {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    (choices : SourceChoices D) (F : Marked.NativeSchedule.HistoryFamily Unit k) (i j : Fin k) :
    FusionUnitMoveMeasurableV5 (D := D) (F.history ())
      (fun v => taggedRawFour D (v.apply (Marked.NativeSchedule.sourceAt choices F ())) i j) := by
  apply fusionUnitMoveMeasurable_of_slotMeasurable
  intro s
  let Part := Marked.NativeSchedule.Patterns D F s
  let _ := Fintype.ofFinite Part
  let rank (w : ℝ × ℝ) : Unit × (ℝ × ℝ) := ((),s.canonical w)
  have hrank : Measurable rank := measurable_const.prodMk (Marked.NativeSchedule.measurable_canonical s)
  let K (a : Part) : Set (ℝ × ℝ) := {w | s.pattern D F (rank w) = a.val}
  have hK (a : Part) : MeasurableSet (K a) :=
    measurableSet_eq_fun ((s.measurable_pattern D F).comp hrank) measurable_const
  let value (a : Part) (y : Marked.NativeSchedule.PatternFiber a) := taggedRawFour D ((Marked.NativeSchedule.cellOf choices a).append y) i j
  have hvalue (a : Part) : Measurable (value a) :=
    rawFour_measurable_on_cell hρ (Marked.NativeSchedule.cellOf choices a) i j
  let row (a : Part) (w : ℝ × ℝ) := if h : w ∈ K a then value a ⟨rank w,h⟩ else 0
  have hrow (a : Part) : Measurable (row a) := by
    let read (w : K a) : Marked.NativeSchedule.PatternFiber a := ⟨rank w.val,w.property⟩
    have hread : Measurable read := (hrank.comp measurable_subtype_coe).subtype_mk
    exact ((hvalue a).comp hread).dite measurable_const (hK a)
  have heq (w : ℝ × ℝ) :
      taggedRawFour D ((s.sample w).apply (Marked.NativeSchedule.sourceAt choices F ())) i j =
        ∑ a : Part, row a w := by
    let a : Part := Marked.NativeSchedule.pointPattern D F s (rank w)
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · let y : Marked.NativeSchedule.PatternFiber a := ⟨rank w,rfl⟩
      have h : w ∈ K a := rfl
      have happ := Marked.NativeSchedule.sourceAt_sample choices a y (canonical_canonical s w)
      rw [show row a w = value a y from dite_eq_left h]
      rw [← sample_canonical s w, happ]
    · intro b _ hne
      have h : w ∉ K b := fun hb => hne (Subtype.ext hb.symm)
      exact dite_eq_right h
  simp_rw [heq]
  exact Finset.measurable_fun_sum _ (fun a _ => hrow a)

private theorem rawFour_eq_of_source {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (X Y : AddressedSource D H)
    (hX : CanonicalAppendGeometry X) (hY : CanonicalAppendGeometry Y) (i j : Fin k)
    (v : WithinMove H.vertices k) (hv : ReservedMoveLegalV4 D H v) :
    taggedRawFour D (v.apply X) i j = taggedRawFour D (v.apply Y) i j := by
  let R : ReservedSkeletonRelabelV7 H.skeleton H.skeleton :=
    ⟨Equiv.refl _,Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let w := v.mapNamesV6 R.spin R.rankEquiv
  have address (a : AddressChoice H.vertices) : R.rankEquiv a = a := by cases a <;> rfl
  have hw : w = v := by
    change v.mapNamesV6 R.spin R.rankEquiv = v
    cases v <;> simp [WithinMove.mapNamesV6, address, R]
  let rel := reservedCanonicalMoveRelabelV9 R X Y hX hY v hv
  let U := v.apply X
  let V := w.apply Y
  let E : ReservedSkeletonRelabelV7 U.after.skeleton V.after.skeleton := rel.geometry
  have hMeet (a b : Fin U.arity) :
      pairMeet U.after.original (a,b) = pairMeet V.after.original (E.spin a,E.spin b) := by
    have h₀ := sameOriginalTerminal_of_contraction U.after.vertices U.arity U.after.skeleton
      U.after.original ⟨U.after.contraction⟩ a b
    have h₁ := sameOriginalTerminal_of_contraction V.after.vertices V.arity V.after.skeleton
      V.after.original ⟨V.after.contraction⟩ (E.spin a) (E.spin b)
    have hs := E.addressMeet_eq (U.after.skeleton.terminal a,1) (U.after.skeleton.terminal b,1)
    change addressMeet V.after.skeleton (E.vertex (U.after.skeleton.terminal a),1)
        (E.vertex (U.after.skeleton.terminal b),1) = _ at hs
    rw [E.terminal,E.terminal] at hs
    exact h₀.trans (hs.symm.trans h₁.symm)
  let test (σ : Fin U.arity → Configuration 1) :=
    (Paper.spinSign (σ (U.keep.spin i) 0) * Paper.spinSign (σ (U.keep.spin j) 0)) *
    (Paper.spinSign (σ U.first 0) * Paper.spinSign (σ U.second 0))
  have h := taggedScalarSelectedMoment_congr_of_meets D hρ U.after.original V.after.original
    (Function.Embedding.refl _) E.spin.toEmbedding (Nat.zero_lt_of_lt U.first.isLt) hMeet test
  have hEq : taggedRawFour D U i j = taggedRawFour D V i j := by
    change taggedScalarSpinMoment D U.after.original test =
      taggedScalarSpinMoment D V.after.original (fun σ =>
        (Paper.spinSign (σ (E.spin (U.keep.spin i)) 0) *
          Paper.spinSign (σ (E.spin (U.keep.spin j)) 0)) *
        (Paper.spinSign (σ (E.spin U.first) 0) * Paper.spinSign (σ (E.spin U.second) 0))) at h
    rw [show E.spin (U.keep.spin i) = V.keep.spin i from rel.keepSpin i,
      show E.spin (U.keep.spin j) = V.keep.spin j from rel.keepSpin j,
      show E.spin U.first = V.first from rel.first,
      show E.spin U.second = V.second from rel.second] at h
    exact h
  exact hEq.trans (congrArg (fun z => taggedRawFour D (z.apply Y) i j) hw)

private theorem rawFour_sections_cast {D : Trial} {k : ℕ} {H J : HistoryTree k}
    (eq : H = J) (A : AddressedSource D H) (i j : Fin k)
    (h : Marked.RankedSourceSections D H.skeleton
      (withinMoveSectionTestsV6 (fun v => taggedRawFour D (v.apply A) i j))) :
    Marked.RankedSourceSections D J.skeleton
      (withinMoveSectionTestsV6 (fun v => taggedRawFour D (v.apply (eq ▸ A : AddressedSource D J)) i j)) := by
  cases eq
  exact h

theorem taggedRawFour_rankSections {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (i j : Fin k) :
    Marked.RankedSourceSections D H.skeleton
      (withinMoveSectionTestsV6 (fun v => taggedRawFour D (v.apply A) i j)) := by
  let F := FreshReuseTailSections.fixedFamily H
  let X := Marked.NativeSchedule.sourceAt (nativeChoices D) F ()
  let eq := FreshReuseTailSections.fixedFamily_eq H
  let Y : AddressedSource D H := eq ▸ X
  have hB := rawFour_sourceAt_borel hρ (nativeChoices D) F i j
  have hX := rankedSections_of_borel (F.history ()) _ hB
  have hY := rawFour_sections_cast eq X i j hX
  have hGeo : CanonicalAppendGeometry Y := FreshReuseTailSections.sourceGeometry_cast eq
    (Marked.NativeSchedule.sourceAt_geometry (nativeChoices D) (nativeGeometry D) F ())
  exact FreshReuseTailSections.rankedSections_congr_legal H (Nat.zero_lt_of_lt i.isLt)
    (fun v hv => rawFour_eq_of_source hρ A Y hGeom hGeo i j v hv) hY

theorem taggedRawFour_abs_le {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (i j : Fin k) :
    |taggedRawFour D B i j| ≤ 1 := by
  let R := responseScalarRow D
  let G := B.after.original
  let q := varianceMap D ∘ G.level
  obtain ⟨hmono,hzero,hone⟩ := varianceMap_order D hρ
  have h₁ : q 0 = 1 := by simp [q,G,G.schedule.2.1,hone]
  have h₀ : q G.depth = 0 := by simp [q,G,G.schedule.2.2,hzero]
  let law := rawLaw R q G.tree
  let _ : IsProbabilityMeasure law := (Marked.normalizedRowLawsV3.1 1 R
    (responseScalarRow_admissible D hρ)).2.2.2.2.2.2.2 G.depth q G.tree h₁
    (hmono.monotone.comp_antitone G.schedule.1) h₀
  let v (z : Marked.RawSample 1 G.tree) (a : Fin B.arity) :=
    Paper.spinSign (spinAt (G.labels a) z.2 0)
  let f (z : Marked.RawSample 1 G.tree) :=
    (v z (B.keep.spin i) * v z (B.keep.spin j)) * (v z B.first * v z B.second)
  have hf (z : Marked.RawSample 1 G.tree) : |f z| = 1 := by
    simp [f,v,abs_mul,Paper.abs_spinSign]
  change |∫ z, f z ∂law| ≤ 1
  exact abs_integral_le_integral_abs.trans (le_of_eq (by simp only [hf,integral_const,probReal_univ,one_smul]))

theorem taggedRawFour_separate_integrable {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) :
    Integrable (fun p : AddressChoice H.vertices × AddressChoice H.vertices =>
      taggedRawFour D (A.separate p.1 p.2) i j)
      ((addressRankMeasure D H.skeleton).prod (addressRankMeasure D H.skeleton)) := by
  let _ := Marked.finite_addressRankMeasure D H.skeleton
  have h : AEStronglyMeasurable (fun p : AddressChoice H.vertices × AddressChoice H.vertices =>
      taggedRawFour D (A.separate p.1 p.2) i j)
      ((addressRankMeasure D H.skeleton).prod (addressRankMeasure D H.skeleton)) :=
    (taggedRawFour_rankSections hρ A hGeom i j).2.1
  apply (integrable_const (1 : ℝ)).mono' h
  exact Filter.Eventually.of_forall fun p => by
    simpa only [Real.norm_eq_abs] using taggedRawFour_abs_le hρ (A.separate p.1 p.2) i j

theorem taggedRawFour_withinMoveIntegrable {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) :
    ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D) H
      (fun v => taggedRawFour D (v.apply A) i j) :=
  signedWithinMoveIntegrable_of_rankedSections H _ (taggedRawFour_rankSections hρ A hGeom i j)
    (by norm_num) (fun v => taggedRawFour_abs_le hρ (v.apply A) i j)

end SKUpper.Route
