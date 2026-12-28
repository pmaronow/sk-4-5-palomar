module
public import SKUpper.Marked.CanonicalScheduledCells

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators
namespace SKUpper.Marked.NativeSchedule
open SKUpper.Route (MoveSlot ScheduledMoveRows)
set_option backward.isDefEq.respectTransparency false

def unweightedShapeChart {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (f : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (a b : ReservedMoveShape)
    (w : Fin (a.rankCount+b.rankCount) → ℝ) : ℝ :=
  match a.read (v := A.base.vertices) (k := k) (List.ofFn w) with
  | none => 0
  | some u =>
    match b.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
      ((List.ofFn w).drop a.rankCount) with
    | none => 0
    | some v => f u v

namespace RowIndex
variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

def unweightedPayoff (g : AllGeometry choices) (f : ScheduledMoveRows.Readout (pipeline choices g F))
    (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  J.canonicalDomain.indicator (fun z => f z.1.1 ((J.row g).firstMove z.1.1 z.1.2)
    ((J.row g).secondMove z.1.1 z.1.2 z.2)) z

end RowIndex

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)
  (f : ScheduledMoveRows.Readout (pipeline choices g F))
theorem unweightedShapeChart_eq_row_of_mem (x : I) (a b : ReservedMoveShape) (w : Fin (a.rankCount + b.rankCount) → ℝ)
    (J : RowIndex choices F) (hKey : J.shapeKey = (a,b)) (hmem : shapePoint x a b w ∈ J.canonicalDomain) :
    unweightedShapeChart (connectedAt choices g F x) (f x) a b w =
      J.unweightedPayoff g f (shapePoint x a b w) := by
  let ys := List.ofFn w
  let p := shapePoint x a b w
  have hl : J.left.rankShape = a := congrArg Prod.fst hKey
  have h₁ : a.rankCount ≤ ys.length := by simp [ys]
  have h₂ : b.rankCount ≤ (ys.drop a.rankCount).length := by simp [ys]
  have hImage := hmem
  obtain ⟨r, hr, he⟩ := hImage
  have hp : r.val.1.val = p.1 := congrArg Prod.fst he
  have ht := J.secondSlot_rankShape g r.val.1 hr.1
  have hs : (J.secondSlot g p.1.1 p.1.2).rankShape = b := by
    change (J.secondSlot g r.val.1.val.1 r.val.1.val.2).rankShape = _ at ht
    rw [hp] at ht
    exact ht.trans (congrArg Prod.snd hKey)
  let A := connectedAt choices g F x
  let test : (u : A.FirstChoice) → A.SecondChoice u → ℝ := f x
  let left : MoveSlot A.base.vertices k := J.left
  have hleft : left.rankShape = a := hl
  change unweightedShapeChart A test a b w = _
  unfold unweightedShapeChart
  try dsimp only
  have hread : a.read (v := A.base.vertices) (k := k) (List.ofFn w) =
      some (left.sample (a.slotParams ys)) := read_slotShape left hleft ys h₁
  rw [hread]
  try dsimp only
  let u := left.sample (a.slotParams ys)
  let U := u.apply A.first
  let right : MoveSlot U.after.vertices U.arity := J.secondSlot g p.1.1 p.1.2
  have hright : right.rankShape = b := hs
  have hread₂ : b.read (v := U.after.vertices) (k := U.arity) ((List.ofFn w).drop a.rankCount) =
      some (right.sample (b.slotParams (ys.drop a.rankCount))) :=
    read_slotShape right hright (ys.drop a.rankCount) h₂
  rw [hread₂]
  try dsimp only
  rw [RowIndex.unweightedPayoff, Set.indicator_of_mem hmem]
  rfl

theorem exists_canonicalDomain_of_unweightedShape_nonzero (x : I) (a b : ReservedMoveShape)
    (w : Fin (a.rankCount + b.rankCount) → ℝ)
    (h : unweightedShapeChart (connectedAt choices g F x) (f x) a b w ≠ 0) :
    ∃ J : RowIndex choices F, J.shapeKey = (a,b) ∧ shapePoint x a b w ∈ J.canonicalDomain := by
  let ys := List.ofFn w
  have h₁ : a.rankCount ≤ ys.length := by simp [ys]
  have h₂ : b.rankCount ≤ (ys.drop a.rankCount).length := by simp [ys]
  let A := connectedAt choices g F x
  unfold unweightedShapeChart at h
  cases ha : a.read (v := A.base.vertices) (k := k) ys with
  | none => simp [ys,ha] at h
  | some u =>
    obtain ⟨l, hl, hu⟩ := exists_slot_of_read ha h₁
    subst u
    let w₁ := a.slotParams ys
    let w₂ := b.slotParams (ys.drop a.rankCount)
    let U := sampledFirst g F l x w₁
    cases hb : b.read (v := U.after.vertices) (k := U.arity) (ys.drop a.rankCount) with
    | none => simp [ys, w₁, U, A, ha, hb] at h
    | some v =>
      obtain ⟨s, hs, hv⟩ := exists_slot_of_read hb h₂
      subst v
      have hc₁ : l.canonical w₁ = w₁ := by
        simpa only [w₁, hl] using canonical_shapeParams l ys
      have hc₂ : s.canonical w₂ = w₂ := by
        simpa only [w₂, hs] using canonical_shapeParams s (ys.drop a.rankCount)
      let J := rowAt g F l x w₁ hc₁ s w₂
      refine ⟨J, Prod.ext hl ((transferSlot_rankShape (sampledFirst_eq g F l x w₁ hc₁).symm s).trans hs), ?_⟩
      exact rowAt_canonicalDomain g F l x w₁ hc₁ s w₂ hc₂

theorem unweightedShapeChart_eq_sum (x : I) (a b : ReservedMoveShape) (w : Fin (a.rankCount + b.rankCount) → ℝ) :
    let _ := Fintype.ofFinite (RowIndex choices F)
    unweightedShapeChart (connectedAt choices g F x) (f x) a b w =
      ∑ J : RowIndex choices F, if J.shapeKey = (a,b) then J.unweightedPayoff g f (shapePoint x a b w) else 0 := by
  let _ := Fintype.ofFinite (RowIndex choices F)
  let p := shapePoint x a b w
  change unweightedShapeChart (connectedAt choices g F x) (f x) a b w =
    ∑ J : RowIndex choices F, if J.shapeKey = (a,b) then J.unweightedPayoff g f p else 0
  by_cases h : ∃ J : RowIndex choices F, J.shapeKey = (a,b) ∧ p ∈ J.canonicalDomain
  · obtain ⟨J, hkey, hmem⟩ := h
    rw [unweightedShapeChart_eq_row_of_mem g F f x a b w J hkey hmem]
    have hsum : (∑ K : RowIndex choices F,
        if K.shapeKey = (a,b) then K.unweightedPayoff g f p else 0) = J.unweightedPayoff g f p := by
      rw [Finset.sum_eq_single_of_mem J (Finset.mem_univ J)]
      · rw [ite_eq_left hkey]
      · intro K _ hK
        by_cases hk : K.shapeKey = (a,b)
        · have hn : p ∉ K.canonicalDomain := fun hp => hK (K.eq_of_canonicalDomain_shapes J p hp hmem (hk.trans hkey.symm))
          simp [hk, RowIndex.unweightedPayoff, hn]
        · simp [hk]
    exact hsum.symm
  · have hz : unweightedShapeChart (connectedAt choices g F x) (f x) a b w = 0 :=
      not_ne_iff.mp (fun hn => h (exists_canonicalDomain_of_unweightedShape_nonzero g F f x a b w hn))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro K _
    by_cases hk : K.shapeKey = (a,b)
    · have hn : p ∉ K.canonicalDomain := fun hp => h ⟨K,hk,hp⟩
      simp [hk, RowIndex.unweightedPayoff, hn]
    · simp [hk]

end SKUpper.Marked.NativeSchedule
