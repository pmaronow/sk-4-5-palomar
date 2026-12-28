module
public import SKUpper.Statements.VI.ReservedExteriorAnalyticV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open FourPapersCommon
open scoped BigOperators Classical
namespace SKUpper

private def nativeFieldPaths : {d : ℕ} → FiniteTerminalGenealogy d → List (List FieldStep)
  | _, .leaf => [[]]
  | _, .advance T => [] :: (nativeFieldPaths T).map (.advance :: ·)
  | _, .fork T U => [] :: ((nativeFieldPaths T).map (.left :: ·) ++ (nativeFieldPaths U).map (.right :: ·))

private theorem fieldPath_mem {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) {j : ℕ}
    (h : fieldNodeDepth T p = some j) : p ∈ nativeFieldPaths T := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => simp [nativeFieldPaths]
    | cons head tail => cases head <;> simp [fieldNodeDepth] at h
  | advance T ih =>
    cases p with
    | nil => simp [nativeFieldPaths]
    | cons head tail =>
      cases head <;> simp [fieldNodeDepth] at h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tail, ih tail h, rfl⟩)
  | fork T U ihT ihU =>
    cases p with
    | nil => simp [nativeFieldPaths]
    | cons head tail =>
      cases head <;> simp [fieldNodeDepth] at h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨tail, ihT tail h, rfl⟩))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨tail, ihU tail h, rfl⟩))

private theorem protectedBaseCard_le {H : HistoryTree 4} {p q : Level}
    (h : IsProtectedOriginal p q H.original) : H.vertices + 1 ≤ 20 := by
  let paths := (nativeFieldPaths H.original.tree).toFinset
  have onto : Function.Surjective (fun u : paths => (H.contraction.point u).1) := by
    intro i
    obtain ⟨p,j,hp,e⟩ := H.contraction.onto i
    exact ⟨⟨p,List.mem_toFinset.mpr (fieldPath_mem _ p hp)⟩, congrArg Prod.fst e⟩
  have n : H.vertices + 1 ≤ paths.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_surjective _ onto
  obtain ⟨hs, e⟩ := h
  have eq := congrArg (fun G : OriginalTree 4 => (nativeFieldPaths G.tree).length) e
  have len : (nativeFieldPaths H.original.tree).length ≤ 20 := by
    rw [eq]
    change (nativeFieldPaths protectedTree).length ≤ 20
    decide
  exact n.trans ((List.toFinset_card_le _).trans len)

private theorem appendArity_le {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) :
    A.arity ≤ k + 2 := by
  let draw : Fin k ⊕ Fin 2 → Fin A.arity :=
    Sum.elim A.keep.spin (fun j => if j = 0 then A.first else A.second)
  have hDraw : Function.Surjective draw := by
    intro i
    rcases A.exhaustive i with ⟨j, rfl⟩ | rfl | rfl
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr 0, by simp [draw]⟩
    · exact ⟨.inr 1, by simp [draw]⟩
  simpa using Fintype.card_le_of_surjective draw hDraw

private theorem appendVertexCard_le {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (attachments : List (TreeAddress H.vertices)) (extra : List (Fin (A.after.vertices+1)))
    (h : OnlyAppendVertices A attachments extra) :
    A.after.vertices+1 ≤ H.vertices+1 + attachments.length + extra.length := by
  let old := Finset.univ.image A.keep.vertex
  let insertions := (attachments.map fun b => (A.keep.point b).1).toFinset
  let new := extra.toFinset
  have cover : (Finset.univ : Finset (Fin (A.after.vertices + 1))) ⊆ old ∪ insertions ∪ new := by
    intro i _
    rcases h i with ⟨j,e⟩ | ⟨b,hb,e⟩ | he
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,e⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨b,hb,congrArg Prod.fst e⟩)))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr he)
  have ho : old.card ≤ H.vertices+1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin (H.vertices+1)))) (f := A.keep.vertex))
  have hi : insertions.card ≤ attachments.length := by
    simpa only [List.length_map] using (List.toFinset_card_le (attachments.map (fun b => (A.keep.point b).1)))
  have hn : new.card ≤ extra.length := extra.toFinset_card_le
  have hcard := Finset.card_le_card cover
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans ((Finset.card_union_le _ _).trans
    (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ho hi)) hn))

private theorem legal_of_moveWeight_ne {D : Trial} {k : ℕ} (H : HistoryTree k)
    (u : WithinMove H.vertices k) (h : u.coefficient D H.skeleton ≠ 0) : ReservedMoveLegalV4 D H u := by
  cases u with
  | oldPair i j hij => trivial
  | oldFresh i b =>
    change legalChoice D H.skeleton b
    by_contra hb
    simp [WithinMove.coefficient,addressCoefficient,hb] at h
  | same b =>
    change legalChoice D H.skeleton b
    by_contra hb
    simp [WithinMove.coefficient,addressCoefficient,hb] at h
  | separate b c =>
    change legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c
    constructor
    · by_contra hb
      simp [WithinMove.coefficient,addressCoefficient,hb] at h
    · by_contra hc
      simp [WithinMove.coefficient,addressCoefficient,hc] at h
  | branch b w =>
    change legalChoice D H.skeleton b ∧ w ∈ Ioo 0 (1-D.s) ∧
      (choiceAddress D H.skeleton b).2 < freeQuantile D w
    by_cases hr : w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w
    · refine ⟨?_,hr⟩
      by_contra hb
      simp [WithinMove.coefficient,addressCoefficient,hr,hb] at h
    · apply (h ?_).elim
      change (if w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w then
        addressCoefficient D H.skeleton b else 0) = 0
      rw [ite_eq_right hr]

private theorem legalAppendVertex_le {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geometry : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : ReservedMoveLegalV4 D H u) : (u.apply A).after.vertices+1 ≤ H.vertices+1 + 4 := by
  cases u with
  | oldPair i j hij =>
    have hm := appendVertexCard_le _ _ _ (geometry.1 i j hij).2.2.1
    simp only [List.length_nil,add_zero] at hm
    exact hm.trans (Nat.le_add_right _ _)
  | oldFresh i b =>
    obtain ⟨v, _, _, _, hV, _⟩ := geometry.2.1 i b hu
    have hm := appendVertexCard_le _ _ _ hV
    simp only [List.length_singleton] at hm
    simp only [WithinMove.apply]
    omega
  | separate b c =>
    obtain ⟨v,w, _, _, _, _, _, hV, _⟩ := geometry.2.2.1 b c hu.1 hu.2
    have hm := appendVertexCard_le _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega
  | same b =>
    obtain ⟨v, _, _, _, _, hV, _⟩ := geometry.2.2.2.1 b hu
    have hm := appendVertexCard_le _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega
  | branch b w =>
    obtain ⟨v,z, _, _, _, _, _, _, _, _, hV, _⟩ := geometry.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    have hm := appendVertexCard_le _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega

def reservedCoherentAddressShapeKeysV4 : Finset ReservedAddressShape :=
  ((Finset.range 24).image ReservedAddressShape.structural) ∪ (Finset.range 24).image ReservedAddressShape.free

def reservedCoherentMoveShapeKeysV4 : Finset ReservedMoveShape :=
  (((Finset.range 6) ×ˢ (Finset.range 6)).image (fun p => .oldPair p.1 p.2)) ∪
  (((Finset.range 6) ×ˢ reservedCoherentAddressShapeKeysV4).image (fun p => .oldFresh p.1 p.2)) ∪
  ((reservedCoherentAddressShapeKeysV4 ×ˢ reservedCoherentAddressShapeKeysV4).image (fun p => .separate p.1 p.2)) ∪
  reservedCoherentAddressShapeKeysV4.image ReservedMoveShape.same ∪ reservedCoherentAddressShapeKeysV4.image ReservedMoveShape.branch

def reservedShapeKeyProductV4 (moves : Finset ReservedMoveShape) : Finset ReservedSourceKeyV2 :=
  ((Finset.univ : Finset Bool) ×ˢ moves ×ˢ moves ×ˢ
    (Finset.univ : Finset Bool) ×ˢ ({.prefix,.thermal} : Finset OverlapPart)).image
      (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩)

def reservedCoherentShapeKeysV4 : Finset ReservedSourceKeyV2 :=
  reservedShapeKeyProductV4 reservedCoherentMoveShapeKeysV4

private theorem addressShape_mem {v : ℕ} (hv : v+1 ≤ 24) (s : ReservedAddressShape)
    (ranks : List ℝ) {u : AddressChoice v} (h : s.read ranks = some u) : s ∈ reservedCoherentAddressShapeKeysV4 := by
  cases s with
  | structural i =>
    have hi : i < v+1 := by
      by_contra hn
      simp [ReservedAddressShape.read,hn] at h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (hi.trans_le hv),rfl⟩)
  | free i =>
    have hi : i < v+1 := by
      by_contra hn
      simp [ReservedAddressShape.read,hn] at h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (hi.trans_le hv),rfl⟩)

private theorem moveShape_mem {v k : ℕ} (hv : v+1 ≤ 24) (hk : k ≤ 6) (s : ReservedMoveShape)
    (ranks : List ℝ) {u : WithinMove v k} (h : s.read ranks = some u) : s ∈ reservedCoherentMoveShapeKeysV4 := by
  have put (i : ℕ) (hi : i < k) : i ∈ Finset.range 6 := Finset.mem_range.mpr (hi.trans_le hk)
  unfold reservedCoherentMoveShapeKeysV4
  cases s with
  | oldPair i j =>
    have hi : i < k := by by_contra hn; simp [ReservedMoveShape.read,hn] at h
    have hj : j < k := by by_contra hn; simp [ReservedMoveShape.read,hi,hn] at h
    simp only [Finset.mem_union]
    left; left; left; left
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨put i hi,put j hj⟩,rfl⟩
  | oldFresh i a =>
    have hi : i < k := by by_contra hn; simp [ReservedMoveShape.read,hn] at h
    cases hr : a.read (v := v) ranks with
    | none => simp [ReservedMoveShape.read,hi,hr] at h
    | some u =>
      simp only [Finset.mem_union]
      left; left; left; right
      exact Finset.mem_image.mpr ⟨(i,a),Finset.mem_product.mpr ⟨put i hi,addressShape_mem hv _ _ hr⟩,rfl⟩
  | separate a b =>
    cases ha : a.read (v := v) ranks with
    | none => simp [ReservedMoveShape.read,ha] at h
    | some u =>
      cases hb : b.read (v := v) (ranks.drop a.rankCount) with
      | none => simp [ReservedMoveShape.read,ha,hb] at h
      | some v =>
        simp only [Finset.mem_union]
        left; left; right
        exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
          ⟨addressShape_mem hv _ _ ha,addressShape_mem hv _ _ hb⟩,rfl⟩
  | same a =>
    cases hr : a.read (v := v) ranks with
    | none => simp [ReservedMoveShape.read,hr] at h
    | some u =>
      simp only [Finset.mem_union]
      left; right
      exact Finset.mem_image.mpr ⟨a,addressShape_mem hv _ _ hr,rfl⟩
  | branch a =>
    cases hr : a.read (v := v) ranks with
    | none => simp [ReservedMoveShape.read,hr] at h
    | some u =>
      simp only [Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨a,addressShape_mem hv _ _ hr,rfl⟩

private theorem mem_shape_product (moves : Finset ReservedMoveShape) (key : ReservedSourceKeyV2)
    (h1 : key.first ∈ moves) (h2 : key.second ∈ moves) : key ∈ reservedShapeKeyProductV4 moves := by
  unfold reservedShapeKeyProductV4
  apply Finset.mem_image.mpr
  refine ⟨(key.tied,key.first,key.second,key.originalFirst,key.freshPart),?_,rfl⟩
  have part : key.freshPart ∈ ({.prefix,.thermal} : Finset OverlapPart) := by
    cases key.freshPart <;> simp
  simp [Finset.mem_product,h1,h2,part]

attribute [local irreducible] reservedCoherentShapeKeysV4 reservedShapeKeyProductV4
  reservedCoherentMoveShapeKeysV4

theorem reservedOccupiedKey_memV4 {D : Trial} {exterior : Set (Level × Level)}
    (P : ReservedPairedAppendsV3 D exterior) {key : ReservedSourceKeyV2} {y : key.Labels}
    (hy : y ∈ P.occupied key) : key ∈ reservedCoherentShapeKeysV4 := by
  change y.1 ∈ exterior ∧ _ at hy
  have hz := hy.1
  have occupied : ∃ M : Marked.SourceMoves D 4, P.moves key y = some M ∧
      key.outside D y.1 M * M.coefficient ≠ 0 := by
    obtain ⟨M,hM,nz,_⟩ := hy.2
    exact ⟨M,hM,nz⟩
  obtain ⟨M,hM,nz⟩ := occupied
  let A := P.appends key.tied ⟨y.1,hz⟩
  let ranks := List.ofFn y.2
  have hA : A.base.vertices+1 ≤ 20 := by
    cases hc : key.tied
    · simpa [A, ReservedPairedAppendsV3.appends, hc] using
        protectedBaseCard_le (P.strict ⟨y.1,hz⟩).property.1
    · simpa [A, ReservedPairedAppendsV3.appends, hc] using
        protectedBaseCard_le (P.tied ⟨y.1,hz⟩).property.1
  unfold ReservedPairedAppendsV3.moves at hM
  rw [dite_eq_left hz] at hM
  change (do
    let u ← key.first.read (v := A.base.vertices) (k := 4) ranks
    let v ← key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
      (ranks.drop key.first.rankCount)
    pure ⟨A.base,A.first,u,A.second u,v⟩) = some M at hM
  cases hu : key.first.read (v := A.base.vertices) (k := 4) ranks with
  | none => simp [hu] at hM
  | some u =>
    cases hv : key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
      (ranks.drop key.first.rankCount) with
    | none => simp [hu,hv] at hM
    | some v =>
      simp [hu,hv] at hM
      subst M
      have hw : u.coefficient D A.base.skeleton ≠ 0 := by
        intro zero
        apply nz
        change _ * (u.coefficient D A.base.skeleton * _) = 0
        rw [zero,zero_mul,mul_zero]
      have hSize := (legalAppendVertex_le A.first A.firstGeometry u (legal_of_moveWeight_ne _ _ hw)).trans
        (show A.base.vertices+1 + 4 ≤ 24 from by omega)
      have h1 := moveShape_mem (hA.trans (by decide)) (by decide : 4 ≤ 6) key.first ranks hu
      have h2 := moveShape_mem hSize (appendArity_le (u.apply A.first)) key.second _ hv
      unfold reservedCoherentShapeKeysV4
      exact mem_shape_product reservedCoherentMoveShapeKeysV4 key h1 h2

end SKUpper
