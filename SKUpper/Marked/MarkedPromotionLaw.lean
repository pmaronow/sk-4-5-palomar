module
public import SKUpper.Marked.NativePromotion
public import SKUpper.Marked.SubdivisionObservedLaw

public section
namespace SKUpper.Subdivision
open SourceConstruction

theorem nativePromotion_observations {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1) :
    MarkedSubdivisionOn (nativePromotion H a lo hi) := by
  unfold nativePromotion
  intro glue m s R hR path mark
  simp only [promotion,history,Function.id_comp,Function.comp_id,Prod.mk.eta]
  rw [show (fun z : ObservedTreeSample m k s => z) = id from rfl,MeasureTheory.Measure.map_id]
  have cut := exists_cut (d:=H.original.depth) H.original.level (q:=a.2)
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact lt_of_le_of_lt (show (0 : Level) ≤ _ from
      (H.skeleton.level _).property.1) lo)
  exact nativeSplitObservations glue m k R hR H.original cut.choose a.2 cut.choose_spec.1 cut.choose_spec.2 s path mark

theorem strictInteriorPromotionNative : StrictInteriorPromotionStatement :=
  fun _ H a lo hi => ⟨nativePromotion H a lo hi, nativePromotion_observations H a lo hi⟩

end SKUpper.Subdivision
