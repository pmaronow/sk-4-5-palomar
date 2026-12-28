module
public import SKUpper.Assemblies.VI.ReservedCanonicalMarkListsV11

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

theorem ReservedAppendRelabelV8.newChoiceMarks_eqV11 {k l : ℕ} {D : Trial}
    {H : HistoryTree k} {J : HistoryTree l}
    {R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton} {A : AddressedAppend H} {B : AddressedAppend J}
    (S : ReservedAppendRelabelV8 R A B) (b : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) {u : Fin (A.after.vertices+1)} {v : Fin (B.after.vertices+1)}
    (hu : Located A (choiceAddress D H.skeleton b) u)
    (hv : Located B (choiceAddress D J.skeleton (R.rankEquiv b)) v)
    {n m : ℕ} (nm : n = m) :
    (newChoiceMark n u b).map (reservedCarryMarkV11 S.geometry.vertex) =
      newChoiceMark m v (R.rankEquiv b) := by
  rw [← R.address_choice] at hv
  exact reservedNewChoiceMark_carryV11 R.vertex S.geometry.vertex n m nm u v
    (S.located_eq (reservedLegalChoice_addressV9 D H.skeleton b hb) hu hv) b

theorem reservedCanonicalAppendMarksV11 {k l : ℕ} {D : Trial} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (strict : Bool) (prior : ReservedMatchedMarksV11 strict R) (next : H.nextMark = J.nextMark)
    (u : WithinMove H.vertices k) (hu : ReservedMoveLegalV4 D H u)
    (S : ReservedAppendRelabelV8 R (u.apply F) ((u.mapNamesV6 R.spin R.rankEquiv).apply G)) :
    ReservedMatchedMarksV11 strict S.geometry ∧
      (u.apply F).after.nextMark = ((u.mapNamesV6 R.spin R.rankEquiv).apply G).after.nextMark := by
  have finish {a : List (HistoryMark ((u.apply F).after.vertices))}
      {b : List (HistoryMark (((u.mapNamesV6 R.spin R.rankEquiv).apply G).after.vertices))}
      (left : AppendMarks (u.apply F) a) (right : AppendMarks ((u.mapNamesV6 R.spin R.rankEquiv).apply G) b)
      (same : a.map (reservedCarryMarkV11 S.geometry.vertex) = b) :
      ReservedMatchedMarksV11 strict S.geometry ∧
        (u.apply F).after.nextMark = ((u.mapNamesV6 R.spin R.rankEquiv).apply G).after.nextMark := by
    refine ⟨S.matchedMarks_appendV11 strict prior left right same,?_⟩
    rw [left.1,right.1,next]
  cases u with
  | oldPair i j ne =>
    have left := (hF.1 i j ne).2.2.2
    have right := (hG.1 (R.spin i) (R.spin j) (fun he => ne (R.spin.injective he))).2.2.2
    exact finish left right rfl
  | oldFresh i b =>
    obtain ⟨x,hx,_,_,_,left⟩ := hF.2.1 i b hu
    obtain ⟨y,hy,_,_,_,right⟩ := hG.2.1 (R.spin i) (R.rankEquiv b) ((R.legal_rank_iff D b).2 hu)
    exact finish left right (S.newChoiceMarks_eqV11 b hu hx hy next)
  | separate b c =>
    obtain ⟨x,x',hx,hx',_,_,_,_,left⟩ := hF.2.2.1 b c hu.1 hu.2
    obtain ⟨y,y',hy,hy',_,_,_,_,right⟩ := hG.2.2.1 (R.rankEquiv b) (R.rankEquiv c)
      ((R.legal_rank_iff D b).2 hu.1) ((R.legal_rank_iff D c).2 hu.2)
    apply finish left right
    let E : ReservedAppendRelabelV8 R (F.separate b c) (G.separate (R.rankEquiv b) (R.rankEquiv c)) := S
    exact (List.map_append ..).trans (congrArg₂ List.append (E.newChoiceMarks_eqV11 b hu.1 hx hy next)
      (E.newChoiceMarks_eqV11 c hu.2 hx' hy' (congrArg (·+1) next)))
  | same b =>
    obtain ⟨x,hx,_,_,_,_,left⟩ := hF.2.2.2.1 b hu
    obtain ⟨y,hy,_,_,_,_,right⟩ := hG.2.2.2.1 (R.rankEquiv b) ((R.legal_rank_iff D b).2 hu)
    exact finish left right (S.newChoiceMarks_eqV11 b hu hx hy next)
  | branch b w =>
    obtain ⟨x,z,hx,_,zt,_,_,first,_,_,_,left⟩ := hF.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    have future : (choiceAddress D J.skeleton (R.rankEquiv b)).2 < freeQuantile D w :=
      (R.rankLevel D b) ▸ hu.2.2
    obtain ⟨y,z',hy,_,zt',_,_,first',_,_,_,right⟩ := hG.2.2.2.2.1 (R.rankEquiv b) w
      ((R.legal_rank_iff D b).2 hu.1) hu.2.1 future
    let E : ReservedAppendRelabelV8 R (F.branch b w) (G.branch (R.rankEquiv b) w) := S
    have branch := E.future_eq first first' (zt.trans zt'.symm)
    apply finish left right
    refine (List.map_append ..).trans (congrArg₂ List.append (E.newChoiceMarks_eqV11 b hu.1 hx hy next) ?_)
    change ([⟨H.nextMark+1,some w,E.geometry.vertex z⟩] :
      List (HistoryMark (G.branch (R.rankEquiv b) w).after.vertices)) = [⟨J.nextMark+1,some w,z'⟩]
    rw [branch,next]

end SKUpper
