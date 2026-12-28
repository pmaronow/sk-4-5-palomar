module
public import SKUpper.Marked.NativePromotion
public import SKUpper.Marked.FuturePromotion
public import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import all SKUpper.Marked.GenealogyProtected

@[expose] public section
noncomputable section
namespace SKUpper.SourceConstruction

theorem nativeStructuralPromotion : StructuralInteriorPromotionStatement :=
  fun _ H a lo hi => ⟨Subdivision.nativePromotion H a lo hi⟩

theorem oldFreshInteriorNative : OldFreshInteriorStatement := oldFreshInterior_of_structuralPromotion nativeStructuralPromotion
theorem separateInteriorNative : SeparateInteriorStatement := separateInterior_of_structuralPromotion nativeStructuralPromotion
theorem sameInteriorNative : SameInteriorStatement := sameInterior_of_structuralPromotion nativeStructuralPromotion
theorem strictFutureNative : StrictFutureStatement := strictFuture_of_structuralPromotion nativeStructuralPromotion

theorem sourceGeometryNative (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ∃ A : AddressedSource D H, CanonicalAppendGeometry A :=
  sourceGeometry_of_remaining oldFreshInteriorNative separateInteriorNative sameInteriorNative strictFutureNative D H hk

def connectedNative (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) : ConnectedAppends D k where
  base := H
  first := (sourceGeometryNative D H hk).choose
  firstGeometry := (sourceGeometryNative D H hk).choose_spec
  second := fun u =>
    let B := u.apply (sourceGeometryNative D H hk).choose
    (sourceGeometryNative D B.after (Nat.zero_lt_of_lt B.first.isLt)).choose
  secondGeometry := fun u =>
    let B := u.apply (sourceGeometryNative D H hk).choose
    (sourceGeometryNative D B.after (Nat.zero_lt_of_lt B.first.isLt)).choose_spec

theorem protectedChoiceNative (D : Trial) {p q : Level} (hq : 0 < q) (h : q ≤ p)
    (hp : p < 1) : Nonempty (protectedAppendsChoice D p q) := by
  rcases h.eq_or_lt with rfl | h
  · let J := ProtectedGenealogy.tiedHistory protectedLabels hq hp
    refine ⟨connectedNative D J (by decide), ?_, ?_, ?_, rfl⟩
    · let schedule := (Marked.protectedSchedule_antitone_iff q q).2 le_rfl
      exact ⟨schedule, ProtectedGenealogy.tiedHistory_original protectedLabels hq hp schedule⟩
    · exact ⟨⟨0,none,1⟩,List.mem_cons_self,rfl,rfl,rfl⟩
    · exact ⟨⟨1,none,1⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,rfl⟩
  · let J := ProtectedGenealogy.strictHistory protectedLabels hq h hp
    refine ⟨connectedNative D J (by decide), ?_, ?_, ?_, rfl⟩
    · let schedule := (Marked.protectedSchedule_antitone_iff p q).2 h.le
      exact ⟨schedule, ProtectedGenealogy.strictHistory_original protectedLabels hq h hp schedule⟩
    · exact ⟨⟨0,none,1⟩,List.mem_cons_self,rfl,rfl,ProtectedGenealogy.strictHistory_early protectedLabels hq h hp⟩
    · exact ⟨⟨1,none,2⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,ProtectedGenealogy.strictHistory_late protectedLabels hq h hp⟩

end SKUpper.SourceConstruction
