module
public import SKUpper.Assemblies.VI.ReservedCanonicalRowMonomialV1
public import SKUpper.Assemblies.VI.ReservedSelectedNativeOutputV1
public import SKUpper.Route.Marked.NativeShapePartition
import all SKUpper.Assemblies.VI.ReservedCanonicalRowMonomialV1
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem fixedRankLevel_congr {D : Trial} {s : Set ℝ} {f h : ℝ → Level}
    (hh : FixedRankLevelOn D s h) (eq : EqOn f h s) : FixedRankLevelOn D s f := by
  rcases hh with hh | ⟨q,hq⟩
  · exact Or.inl (eq.trans hh)
  · exact Or.inr ⟨q,eq.trans hq⟩

private theorem fixedRankCoordinate_congr {s : Set ℝ} {f h : ℝ → ℝ}
    (hh : FixedRankCoordinateOn s h) (eq : EqOn f h s) : FixedRankCoordinateOn s f := by
  rcases hh with hh | ⟨r,hr⟩
  · exact Or.inl (eq.trans hh)
  · exact Or.inr ⟨r,eq.trans hr⟩

private theorem fixedRankLevel_quantile {D : Trial} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : FixedRankCoordinateOn s f) : FixedRankLevelOn D s (fun w => freeQuantile D (f w)) := by
  rcases hf with hp | ⟨r,hr⟩
  · exact Or.inl (fun _ hw => congrArg (freeQuantile D) (hp hw))
  · exact Or.inr ⟨freeQuantile D r,fun _ hw => congrArg (freeQuantile D) (hr hw)⟩

theorem canonicalMoveLandmark_fixedRankLevel_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {F : HistoryFamily I k}
    (slot : MoveSlot F.ref.vertices k) (p : ℝ → I × (ℝ × ℝ)) (s : Set ℝ)
    (base : ∀ j : Fin (F.ref.vertices+1), FixedRankLevelOn D s (fun w => (F.history (p w).1).skeleton.level j))
    (rank₁ : FixedRankCoordinateOn s (fun w => (p w).2.1))
    (rank₂ : FixedRankCoordinateOn s (fun w => (p w).2.2))
    (l : Landmarks F.ref.vertices) : FixedRankLevelOn D s (fun w => slot.landmarks D F (p w) l) := by
  have address (a : AddressSlot F.ref.vertices) (r : ℝ → ℝ) (hr : FixedRankCoordinateOn s r) :
      FixedRankLevelOn D s (fun w => (a.point D (F.history (p w).1).skeleton (r w)).2) := by
    cases a with
    | structural j => exact base j
    | free j => exact fixedRankLevel_quantile hr
  rcases l with l | l
  · exact base l
  · fin_cases l
    · exact Or.inr ⟨0,fun _ _ => rfl⟩
    · exact address slot.left _ rank₁
    · exact address slot.right _ rank₂
    · exact fixedRankLevel_quantile rank₂
    · exact Or.inr ⟨1,fun _ _ => rfl⟩

theorem canonicalMoveCell_output_fixedRankLevel_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (g : AllGeometry choices) {F : HistoryFamily I k} {slot : MoveSlot F.ref.vertices k}
    (c : Patterns D F slot)
    (valid : ∀ p : PatternFiber c, slot.valid D (F.history p.val.1).skeleton p.val.2)
    (p : ℝ → PatternFiber c) (s : Set ℝ)
    (base : ∀ j : Fin (F.ref.vertices+1), FixedRankLevelOn D s (fun w => (F.history (p w).val.1).skeleton.level j))
    (rank₁ : FixedRankCoordinateOn s (fun w => (p w).val.2.1))
    (rank₂ : FixedRankCoordinateOn s (fun w => (p w).val.2.2))
    (i : Fin ((cellOf choices c).output.ref.vertices+1)) :
    FixedRankLevelOn D s (fun w => ((cellOf choices c).output.history (p w)).skeleton.level i) := by
  obtain ⟨l,hl⟩ := canonicalMoveCell_output_levels g c valid i
  exact fixedRankLevel_congr (canonicalMoveLandmark_fixedRankLevel_on slot (fun w => (p w).val)
    s base rank₁ rank₂ l) (fun w _ => hl (p w))

theorem canonicalScheduledRow_finalVertexLevel_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (g : AllGeometry choices) {F : HistoryFamily I k}
    (J : RowIndex choices F) (x : I) (r v : ℝ → ℝ × ℝ) (s : Set ℝ)
    (domain : ∀ w ∈ s, ((x,r w),v w) ∈ J.occupied)
    (rank₁ : FixedRankCoordinateOn s (fun w => (r w).1))
    (rank₂ : FixedRankCoordinateOn s (fun w => (r w).2))
    (rank₃ : FixedRankCoordinateOn s (fun w => (v w).1))
    (rank₄ : FixedRankCoordinateOn s (fun w => (v w).2))
    (i : Fin (J.secondCell.output.ref.vertices+1)) (f : ℝ → Level)
    (read : ∀ w (hw : w ∈ s), f w =
      (J.secondCell.output.history (J.lift ⟨((x,r w),v w),domain w hw⟩)).skeleton.level i) :
    FixedRankLevelOn D s f := by
  classical
  by_cases live : s.Nonempty
  · let p (w : ℝ) : J.secondFiber :=
      if hw : w ∈ s then J.lift ⟨((x,r w),v w),domain w hw⟩ else J.secondCell.ref
    have on (w : ℝ) (hw : w ∈ s) : p w =
        J.lift ⟨((x,r w),v w),domain w hw⟩ := dite_eq_left hw
    have flat (w : ℝ) (hw : w ∈ s) : J.flatten (p w) = ((x,r w),v w) :=
      (congrArg J.flatten (on w hw)).trans (J.flatten_lift _)
    have hFirst (w : ℝ) (hw : w ∈ s) : (p w).val.1.val = (x,r w) :=
      congrArg Prod.fst (flat w hw)
    have hSecond (w : ℝ) (hw : w ∈ s) : (p w).val.2 = v w :=
      congrArg Prod.snd (flat w hw)
    obtain ⟨w₀,hw₀⟩ := live
    have supported : p w₀ ∈ J.support := by
      rw [on w₀ hw₀]
      exact J.lift_support _
    have valid₁ : ∀ u : J.firstFiber, J.left.valid D (F.history u.val.1).skeleton u.val.2 := by
      intro u
      have dec := sameDecision _ _
        (congrArg Prod.fst (u.property.trans (p w₀).val.1.property.symm))
      exact dec.mpr (valid_of_weight_ne _ _ (left_ne_zero_of_mul supported.2.2))
    have valid₂ : ∀ u : J.secondFiber,
        J.right.valid D (J.firstCell.output.history u.val.1).skeleton u.val.2 := by
      intro u
      have dec := sameDecision _ _
        (congrArg Prod.fst (u.property.trans (p w₀).property.symm))
      exact dec.mpr (valid_of_weight_ne _ _ (right_ne_zero_of_mul supported.2.2))
    have original (j : Fin (F.ref.vertices+1)) :
        FixedRankLevelOn D s (fun w => (F.history (p w).val.1.val.1).skeleton.level j) :=
      Or.inr ⟨(F.history x).skeleton.level j,fun w hw =>
        congrArg (fun z => (F.history z).skeleton.level j) (congrArg Prod.fst (hFirst w hw))⟩
    have firstLevels (j : Fin (J.firstCell.output.ref.vertices+1)) :
        FixedRankLevelOn D s (fun w => (J.firstCell.output.history (p w).val.1).skeleton.level j) := by
      exact canonicalMoveCell_output_fixedRankLevel_on g J.first valid₁ (fun w => (p w).val.1) s original
        (fixedRankCoordinate_congr rank₁ (fun w hw => congrArg (fun a => a.2.1) (hFirst w hw)))
        (fixedRankCoordinate_congr rank₂ (fun w hw => congrArg (fun a => a.2.2) (hFirst w hw))) j
    exact fixedRankLevel_congr (canonicalMoveCell_output_fixedRankLevel_on g J.second valid₂ p s firstLevels
      (fixedRankCoordinate_congr rank₃ (fun w hw => congrArg Prod.fst (hSecond w hw)))
      (fixedRankCoordinate_congr rank₄ (fun w hw => congrArg Prod.snd (hSecond w hw))) i)
      (fun w hw => (read w hw).trans (congrArg
        (fun p => (J.secondCell.output.history p).skeleton.level i) (on w hw).symm))
  · exact Or.inr ⟨0,fun w hw => (live ⟨w,hw⟩).elim⟩

end SKUpper.Route
