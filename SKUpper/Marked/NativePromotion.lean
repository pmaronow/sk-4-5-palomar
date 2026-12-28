module
public import SKUpper.Marked.SubdivisionContraction

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open SourceConstruction

def nativePromotion {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1) :
    Promotion H a := by
  have h := exists_cut (d:=H.original.depth) H.original.level (q:=a.2)
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact lt_of_le_of_lt (show (0 : Level) ≤ _ from
      (H.skeleton.level _).property.1) lo)
  let n := h.choose
  have hl := h.choose_spec.1
  have hu := h.choose_spec.2
  exact promotion H a lo hi (nativeContraction H a lo hi n hl hu)

theorem strictInteriorPromotion_of_observations
    (h : NativeSplitObservationsStatement) : StrictInteriorPromotionStatement :=
  strictInteriorPromotion_of_nativeSplit nativeSplitContraction h

end SKUpper.Subdivision
