module
public import SKUpper.Route.Marked.NativeShapePartition
public import SKUpper.Marked.NativeScheduledRowSelect

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Marked.NativeSchedule
open SKUpper.Route (MoveSlot)
set_option backward.isDefEq.respectTransparency false

namespace RowIndex
variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

def canonicalSupport : Set J.secondFiber := {p |
  J.left.canonical p.val.1.val.2 = p.val.1.val.2 ∧ J.right.canonical p.val.2 = p.val.2}

theorem measurableSet_canonicalSupport : MeasurableSet J.canonicalSupport :=
  (measurableSet_eq_fun ((measurable_canonical J.left).comp measurable_subtype_coe.fst.subtype_coe.snd)
    measurable_subtype_coe.fst.subtype_coe.snd).inter
    (measurableSet_eq_fun ((measurable_canonical J.right).comp measurable_subtype_coe.snd)
      measurable_subtype_coe.snd)

def canonicalDomain : Set ((I × (ℝ × ℝ)) × (ℝ × ℝ)) := J.flatten '' J.canonicalSupport

theorem measurableSet_canonicalDomain : MeasurableSet J.canonicalDomain :=
  J.measurableEmbedding_flatten.measurableSet_image.mpr J.measurableSet_canonicalSupport

theorem occupied_subset_canonicalDomain : J.occupied ⊆ J.canonicalDomain :=
  Set.image_mono fun _ hp => ⟨hp.1,hp.2.1⟩

def canonicalLift (z : J.canonicalDomain) : J.secondFiber := z.property.choose

theorem flatten_canonicalLift (z : J.canonicalDomain) : J.flatten (J.canonicalLift z) = z.val :=
  z.property.choose_spec.2

theorem canonicalLift_mem (z : J.canonicalDomain) : J.canonicalLift z ∈ J.canonicalSupport :=
  z.property.choose_spec.1

theorem measurable_canonicalLift : Measurable J.canonicalLift := by
  apply J.measurableEmbedding_flatten.measurable_comp_iff.mp
  rw [show J.flatten ∘ J.canonicalLift = Subtype.val from funext J.flatten_canonicalLift]
  exact measurable_subtype_coe

theorem eq_of_canonicalDomain_shapes (K : RowIndex choices F) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ))
    (hJ : z ∈ J.canonicalDomain) (hK : z ∈ K.canonicalDomain)
    (hKey : J.shapeKey = K.shapeKey) : J = K := by
  obtain ⟨p, _, hp⟩ := hJ
  obtain ⟨q, _, hq⟩ := hK
  have h : J.flatten p = K.flatten q := hp.trans hq.symm
  have h₁ : p.val.1.val = q.val.1.val := congrArg Prod.fst h
  have h₂ : p.val.2 = q.val.2 := congrArg Prod.snd h
  rcases J with ⟨l,c,r,a⟩
  rcases K with ⟨l',c',r',a'⟩
  have hl : l = l' := rankShape_injective (congrArg Prod.fst hKey)
  subst l'
  have hc : c = c' := Subtype.ext (p.val.1.property.symm.trans ((congrArg (l.pattern D F) h₁).trans q.val.1.property))
  subst c'
  have hr : r = r' := rankShape_injective (congrArg Prod.snd hKey)
  subst r'
  have he : p.val.1 = q.val.1 := Subtype.ext h₁
  have ha : a = a' := Subtype.ext (p.property.symm.trans
    ((congrArg (r.pattern D (cellOf choices c).output) (Prod.ext he h₂)).trans q.property))
  subst a'
  rfl

theorem measurable_canonicalRead (read : J.secondFiber → ℝ) (hm : Measurable read) :
    Measurable (fun z => if h : z ∈ J.canonicalDomain then read (J.canonicalLift ⟨z,h⟩) else 0) :=
  (hm.comp J.measurable_canonicalLift).dite measurable_const J.measurableSet_canonicalDomain

end RowIndex

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)

theorem rowAt_canonicalDomain (l : MoveSlot F.ref.vertices k) (x : I) (w : ℝ × ℝ)
    (h₁ : l.canonical w = w)
    (s : MoveSlot (sampledFirst g F l x w).after.vertices (sampledFirst g F l x w).arity)
    (v : ℝ × ℝ) (h₂ : s.canonical v = v) :
    ((x,w),v) ∈ (rowAt g F l x w h₁ s v).canonicalDomain := by
  let J := rowAt g F l x w h₁ s v
  let p : J.secondFiber := ⟨(⟨(x,w),rfl⟩,v),rfl⟩
  exact ⟨p, ⟨h₁,(transferSlot_canonical (sampledFirst_eq g F l x w h₁).symm s v).trans h₂⟩,rfl⟩

end SKUpper.Marked.NativeSchedule
