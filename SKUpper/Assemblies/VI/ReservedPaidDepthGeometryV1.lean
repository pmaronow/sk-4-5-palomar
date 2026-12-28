module
public import SKUpper.Assemblies.VI.ReservedCanonicalFinalRankReadoutsV1
public import SKUpper.Assemblies.III.CrossedReuseRanks
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open Set FourPapersCommon

namespace SKUpper.Route

open Marked.NativeSchedule

def PaidDepthOn {A : Type*} (s : Set ℝ) (Q : ℝ → ℕ → A) (p : ℝ → A) (d : ℕ) : Prop :=
  EqOn (fun w => Q w d) p s

theorem paidDepthOn_between {A : Type*} [PartialOrder A] {s : Set ℝ}
    {Q : ℝ → ℕ → A} {p : ℝ → A} (mono : ∀ w ∈ s, Antitone (Q w))
    {a d b : ℕ} (ha : PaidDepthOn s Q p a) (hb : PaidDepthOn s Q p b)
    (had : a ≤ d) (hdb : d ≤ b) : PaidDepthOn s Q p d := by
  intro w hw
  exact le_antisymm ((mono w hw had).trans_eq (ha hw)) ((hb hw).symm.trans_le (mono w hw hdb))

theorem paidDepthOn_advance_eq {A : Type*} [PartialOrder A] {s : Set ℝ}
    {Q : ℝ → ℕ → A} {p : ℝ → A} (mono : ∀ w ∈ s, Antitone (Q w))
    {a d b : ℕ} (ha : PaidDepthOn s Q p a) (hb : PaidDepthOn s Q p b)
    (ha' : a ≤ d) (hb' : d+1 ≤ b) {w : ℝ} (hw : w ∈ s) :
    Q w (d+1) = Q w d :=
  (paidDepthOn_between mono ha hb (ha'.trans (Nat.le_succ d)) hb' hw).trans
    (paidDepthOn_between mono ha hb ha' ((Nat.le_succ d).trans hb') hw).symm

theorem paidDepthOn_finiteInterval {A : Type*} [PartialOrder A] {s : Set ℝ}
    {Q : ℝ → ℕ → A} {p : ℝ → A} (mono : ∀ w ∈ s, Antitone (Q w))
    (n : ℕ) (somePaid : ∃ d ≤ n, PaidDepthOn s Q p d) :
    ∃ a b, a ≤ b ∧ b ≤ n ∧ ∀ d ≤ n, PaidDepthOn s Q p d ↔ a ≤ d ∧ d ≤ b := by
  classical
  let S := (Finset.range (n+1)).filter (PaidDepthOn s Q p)
  have mem (d : ℕ) : d ∈ S ↔ d ≤ n ∧ PaidDepthOn s Q p d := by
    simp [S]
  have live : S.Nonempty := by
    obtain ⟨d,hd,hp⟩ := somePaid
    exact ⟨d,(mem d).2 ⟨hd,hp⟩⟩
  let a := S.min' live
  let b := S.max' live
  have ha : a ∈ S := Finset.min'_mem S live
  have hb : b ∈ S := Finset.max'_mem S live
  refine ⟨a,b,Finset.min'_le S b hb,((mem b).1 hb).1,fun d hd => ?_⟩
  constructor
  · intro h
    have hmem := (mem d).2 ⟨hd,h⟩
    exact ⟨Finset.min'_le S d hmem,Finset.le_max' S d hmem⟩
  · rintro ⟨had,hdb⟩
    exact paidDepthOn_between mono ((mem a).1 ha).2 ((mem b).1 hb).2 had hdb

theorem canonicalFinalRow_commonDepth_level_eq_vertex
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    {F : HistoryFamily I k} (J : RowIndex choices F) (p : J.secondFiber)
    (u v : Fin J.secondCell.template.arity) :
    (J.secondCell.output.history p).original.level
      (observationCommonLevel J.secondCell.template.after.original.tree
        (J.secondCell.template.after.original.labels u) (J.secondCell.template.after.original.labels v)) =
      (J.secondCell.output.history p).skeleton.level
        (J.secondCell.template.after.testedVertex (u,v)) := by
  exact congrArg (J.secondCell.relevel p) (testedVertex_level J.secondCell.template.after (u,v)).symm

theorem canonicalScheduledRow_commonDepth_shapePoint_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (g : AllGeometry choices) {F : HistoryFamily I k} (J : RowIndex choices F)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (u v : Fin J.secondCell.template.arity) (f : ℝ → Level)
    (read : ∀ r (hr : r ∈ s), f r = J.fixedNativeClockV1 ⟨shapePoint x a b (w r),domain r hr⟩
      (observationCommonLevel J.secondCell.template.after.original.tree
        (J.secondCell.template.after.original.labels u) (J.secondCell.template.after.original.labels v))) :
    FixedRankLevelOn D s f := by
  exact canonicalScheduledRow_finalVertex_shapePoint_on g J x a b s w hw domain
    (J.secondCell.template.after.testedVertex (u,v)) f
    (fun r hr => (read r hr).trans (canonicalFinalRow_commonDepth_level_eq_vertex J _ u v))

end SKUpper.Route
