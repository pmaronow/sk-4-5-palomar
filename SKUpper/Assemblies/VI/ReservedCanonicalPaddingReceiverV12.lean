module
public import SKUpper.Assemblies.VI.ReservedCanonicalAttachmentSitesV12

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

theorem reservedCanonicalInterior_vertex_iff_usedV12 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (F : AddressedSource D H) (HF : CanonicalAppendGeometry F)
    (u : WithinMove H.vertices k) (paid : ReservedMoveLegalV4 D H u)
    (a : TreeAddress H.vertices) (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2)
    (hi : a.2 < H.skeleton.level a.1) :
    (∃ i, Located (u.apply F) a i) ↔ a ∈ u.oldSitesV12 (D := D) (H := H) := by
  let A := u.apply F
  let sites := u.oldSitesV12 (D := D) (H := H)
  have ha : legalAddress H.skeleton a := Or.inr ⟨lo,hi⟩
  obtain ⟨present,extra,cover,outside⟩ := reservedCanonicalOldSiteCoverV12 F HF u paid
  constructor
  · rintro ⟨j,hj⟩
    have atSite {b : TreeAddress H.vertices} (h : b ∈ sites) (loc : Located A b j) : a ∈ sites :=
      (A.keep.point_injective _ _ ha (present b h).1 (hj.trans loc.symm)).symm ▸ h
    rcases cover j with ⟨i,hi'⟩ | ⟨b,hb,hloc⟩ | hx
    · have keep : Located A (i,H.skeleton.level i) j := hi' ▸ A.keep.keep_vertex i
      have eq := A.keep.point_injective _ _ ha (Or.inl rfl) (hj.trans keep.symm)
      exact (hi.ne (by rw [eq])).elim
    · exact atSite hb hloc
    · rcases outside j hx with ⟨b,hb,hloc⟩ | off
      · exact atSite hb hloc
      · exact (off a ha hj).elim
  · exact fun h => (present a h).2

theorem reservedCanonicalUnusedSite_interiorV12 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (F : AddressedSource D H) (HF : CanonicalAppendGeometry F)
    (u : WithinMove H.vertices k) (paid : ReservedMoveLegalV4 D H u)
    (a : TreeAddress H.vertices) (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2)
    (hi : a.2 < H.skeleton.level a.1) (unused : a ∉ u.oldSitesV12 (D := D) (H := H)) :
    let A := u.apply F
    let b := A.keep.point a
    A.after.skeleton.level (A.after.skeleton.parent b.1) < b.2 ∧ b.2 < A.after.skeleton.level b.1 := by
  let A := u.apply F
  let b := A.keep.point a
  have ha : legalAddress H.skeleton a := Or.inr ⟨lo,hi⟩
  exact (A.keep.legality a ha).resolve_left fun he =>
    unused ((reservedCanonicalInterior_vertex_iff_usedV12 F HF u paid a lo hi).1
      ⟨b.1,Prod.ext rfl he⟩)

def reservedCanonicalUnusedSite_promotionV12 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (F : AddressedSource D H) (HF : CanonicalAppendGeometry F)
    (u : WithinMove H.vertices k) (paid : ReservedMoveLegalV4 D H u)
    (a : TreeAddress H.vertices) (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2)
    (hi : a.2 < H.skeleton.level a.1) (unused : a ∉ u.oldSitesV12 (D := D) (H := H)) :
    SourceConstruction.Promotion (u.apply F).after ((u.apply F).keep.point a) :=
  Subdivision.nativePromotion (u.apply F).after ((u.apply F).keep.point a)
    (reservedCanonicalUnusedSite_interiorV12 F HF u paid a lo hi unused).1
    (reservedCanonicalUnusedSite_interiorV12 F HF u paid a lo hi unused).2

def reservedCanonicalUnusedSite_rankTransportV12 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (F : AddressedSource D H) (HF : CanonicalAppendGeometry F)
    (u : WithinMove H.vertices k) (paid : ReservedMoveLegalV4 D H u)
    (a : TreeAddress H.vertices) (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2)
    (hi : a.2 < H.skeleton.level a.1) (unused : a ∉ u.oldSitesV12 (D := D) (H := H)) :
    ReservedMoveTransportV6 D (reservedCanonicalUnusedSite_promotionV12 F HF u paid a lo hi unused).after
      (u.apply F).after :=
  Subdivision.nativePromotion_moveTransportV6 D _ _
    (reservedCanonicalUnusedSite_interiorV12 F HF u paid a lo hi unused).1
    (reservedCanonicalUnusedSite_interiorV12 F HF u paid a lo hi unused).2

end SKUpper
