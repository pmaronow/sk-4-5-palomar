module
public import SKUpper.Assemblies.III.SingleForkRawParityV4
public import SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import all SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import all SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.W.K_III_6_tagged_masked_sections_V3_7ce1b60fd66f.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import all SKUpper.Assemblies.III.SingleForkRawParityV4

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy Set
open scoped Classical

namespace SKUpper.Route

open private pairMeet_flip pairMeet_diag from SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
open private keeps_level located_level from SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical
open private Marked.FiveScore.oldExit_contacts Marked.FiveScore.terminalMeet Marked.FiveScore.oldTerminal
  from SKUpper.MarkedAdapters.RoundedRankLawV4
open private Marked.FiveScore.vertexAddress Marked.FiveScore.meet_to_terminal_of_path
  from SKUpper.MarkedAdapters.RoundedRankGeometryV4
open private keptPairMeet keepTestedVertex
  from SKUpper.Assemblies.III.TaggedEarlierV3
open private terminalAbove from SKUpper.Assemblies.III.CrossedReuseRanks
open private branch_no_tag first_tag_kept
  from SKUpper.W.K_III_6_tagged_masked_sections_V3_7ce1b60fd66f.Main
open private TagAnchor TagAnchor.keep TagAnchor.tag_iff singleFork_tagAnchor
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
open private singleForkAddressOccurrencesV4_nonneg singleForkVertexWeightV4_nonneg
  from SKUpper.Assemblies.III.SingleForkRawParityV4

def rawPairCrossesOldFork {k : ℕ} (G : OriginalTree k) (q : Level)
    (s t : Fin k) (p : Fin k × Fin k) : Prop :=
  (q < pairMeet G (p.1,s) ∧ q < pairMeet G (p.2,t)) ∨
    (q < pairMeet G (p.1,t) ∧ q < pairMeet G (p.2,s))

private def forkCones {k : ℕ} (H : HistoryTree k) (q : Level) (s t : Fin k) : Prop :=
  ∀ x : Fin k, q ≤ pairMeet H.original (x,s) →
    q < pairMeet H.original (x,s) ∨ q < pairMeet H.original (x,t)

private theorem atFork_of_contact {k : ℕ} (H : HistoryTree k) (s t x : Fin k)
    (h : pairMeet H.original (s,t) ≤ pairMeet H.original (x,s)) :
    onAncestry H.skeleton (H.testedVertex (s,t)) (H.skeleton.terminal x) := by
  let a := H.testedVertex (s,t)
  let b := H.testedVertex (x,s)
  have ha := (commonPoint_ancestry H s t).1
  have hb := commonPoint_ancestry H x s
  have hab : onAncestry H.skeleton a b := by
    rcases ancestry_comparable ha hb.2 with hab | hba
    · exact hab
    · by_cases he : b = a
      · rw [he]
        exact anc_refl H.skeleton a
      · have hlt : pairMeet H.original (x,s) < pairMeet H.original (s,t) := by
          calc
            pairMeet H.original (x,s) = H.skeleton.level b := (testedVertex_level H _).symm
            _ < H.skeleton.level a := anc_lt H.skeleton hba he
            _ = pairMeet H.original (s,t) := testedVertex_level H _
        exact (hlt.not_ge h).elim
  exact anc_trans H.skeleton hab hb.1

private theorem fresh_contact_to_old {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {c : TreeAddress H.vertices} {i : Fin (B.after.vertices+1)} {x : Fin B.arity}
    (hc : legalAddress H.skeleton c) (placed : Located B c i) (fresh : FreshExit B i x) (a : Fin k) :
    pairMeet B.after.original (x,B.keep.spin a) = addressMeet H.skeleton c (H.skeleton.terminal a,1) := by
  rw [pairMeet, sameOriginalTerminal_of_contraction _ _ _ _ ⟨B.after.contraction⟩]
  simpa only [Marked.FiveScore.terminalMeet,Marked.FiveScore.vertexAddress,
    Marked.FiveScore.oldTerminal,B.after.skeleton.ends] using
    (Marked.FiveScore.oldExit_contacts B hc placed fresh a).2

private theorem fresh_on_original_cone {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {q : Level} (hq : q < 1) (s t : Fin k) (home : pairMeet H.original (s,t) = q)
    (cones : forkCones H q s t)
    {c : TreeAddress H.vertices} {j : Fin (B.after.vertices+1)} {x : Fin B.arity}
    (hc : legalAddress H.skeleton c) (placed : Located B c j) (fresh : FreshExit B j x)
    (off : c ≠ (H.testedVertex (s,t),H.skeleton.level (H.testedVertex (s,t))))
    (active : q ≤ pairMeet B.after.original (x,B.keep.spin s)) :
    q < pairMeet B.after.original (x,B.keep.spin s) ∨
      q < pairMeet B.after.original (x,B.keep.spin t) := by
  let i := H.testedVertex (s,t)
  let i' := B.keep.vertex i
  have home' : pairMeet B.after.original (B.keep.spin s,B.keep.spin t) = q :=
    (keptPairMeet B s t).trans home
  have hi : B.after.skeleton.level i' = q :=
    (keeps_level B i).trans ((testedVertex_level H (s,t)).trans home)
  have hx : onAncestry B.after.skeleton i' (B.after.skeleton.terminal x) := by
    change onAncestry B.after.skeleton (B.keep.vertex (H.testedVertex (s,t))) _
    rw [← keepTestedVertex]
    exact atFork_of_contact B.after _ _ _ (home'.symm ▸ active)
  have hj : B.after.skeleton.level j = c.2 := located_level B hc placed
  have above : q < c.2 := by
    by_contra hn
    have hle := le_of_not_gt hn
    have hTop : B.after.skeleton.level j ≠ 1 := by
      rw [hj]
      exact (hle.trans_lt hq).ne
    have hExit := fresh.2
    rw [ite_eq_right hTop] at hExit
    have hne : i' ≠ B.after.skeleton.terminal x := fun he =>
      hq.ne (hi.symm.trans (he ▸ B.after.skeleton.ends x))
    have hanc : onAncestry B.after.skeleton i' j := by
      rcases anc_step B.after.skeleton hx with he | hp
      · exact (hne he).elim
      · exact hExit.2.1 ▸ hp
    have hEqual : i' = j := by
      by_contra hne
      have hlt := anc_lt B.after.skeleton hanc hne
      rw [hi,hj] at hlt
      exact hn hlt
    apply off
    exact B.keep.point_injective c (i,H.skeleton.level i) hc (Or.inl rfl)
      (placed.trans (hEqual ▸ (B.keep.keep_vertex i).symm))
  obtain ⟨y,hy⟩ := terminalAbove H.skeleton c.1
  have hMeet : pairMeet B.after.original (x,B.keep.spin y) = c.2 :=
    (fresh_contact_to_old B hc placed fresh y).trans
      (Marked.FiveScore.meet_to_terminal_of_path H.skeleton c (H.skeleton.terminal y) hy)
  have near : q < pairMeet B.after.original (x,B.keep.spin y) := hMeet.symm ▸ above
  have hy' : q ≤ pairMeet H.original (y,s) := by
    rw [← keptPairMeet B y s]
    have h := pairMeet_three_lower B.after.original (B.keep.spin y) x (B.keep.spin s)
    rw [pairMeet_flip B.after.original (B.keep.spin y) x] at h
    exact (le_min near.le active).trans h
  rcases cones y hy' with hs | ht
  · exact Or.inl ((lt_min near ((keptPairMeet B y s).symm ▸ hs)).trans_le
      (pairMeet_three_lower B.after.original x (B.keep.spin y) (B.keep.spin s)))
  · exact Or.inr ((lt_min near ((keptPairMeet B y t).symm ▸ ht)).trans_le
      (pairMeet_three_lower B.after.original x (B.keep.spin y) (B.keep.spin t)))

private theorem uncharged_append_cones {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    (geom : CanonicalAppendGeometry A) {q : Level} (hq : q < 1) (s t : Fin k)
    (home : pairMeet H.original (s,t) = q) (cones : forkCones H q s t)
    (u : WithinMove H.vertices k) (hu : singleForkLegalMoveV4 D H u)
    (tagged : atOriginalTag (u.apply A).after ((u.apply A).first,(u.apply A).second) q)
    (zero : singleForkAddressOccurrencesV4
      (singleForkVertexWeightV4 D H.skeleton (H.testedVertex (s,t))) u = 0) :
    forkCones (u.apply A).after q ((u.apply A).keep.spin s) ((u.apply A).keep.spin t) := by
  let B := u.apply A
  let i := H.testedVertex (s,t)
  let w := singleForkVertexWeightV4 D H.skeleton i
  have kept (x : Fin k) (hx : q ≤ pairMeet B.after.original (B.keep.spin x,B.keep.spin s)) :
      q < pairMeet B.after.original (B.keep.spin x,B.keep.spin s) ∨
        q < pairMeet B.after.original (B.keep.spin x,B.keep.spin t) := by
    rw [keptPairMeet] at hx
    rw [keptPairMeet,keptPairMeet]
    exact cones x hx
  have keptBy (x : Fin B.arity) (a : Fin k) (e : x = B.keep.spin a)
      (hx : q ≤ pairMeet B.after.original (x,B.keep.spin s)) :
      q < pairMeet B.after.original (x,B.keep.spin s) ∨
        q < pairMeet B.after.original (x,B.keep.spin t) := by
    subst x
    exact kept a hx
  have haddr (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
      legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
    cases b with
    | inl i => exact Or.inl rfl
    | inr z => exact hb.2
  have off (b : AddressChoice H.vertices) (hb : w b = 0) :
      choiceAddress D H.skeleton b ≠ (i,H.skeleton.level i) := by
    intro he
    simp [w,singleForkVertexWeightV4,he] at hb
  have wnonneg (b : AddressChoice H.vertices) : 0 ≤ w b := by
    unfold w singleForkVertexWeightV4
    split <;> norm_num
  have fresh (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
      (hw : w b = 0) {j : Fin (B.after.vertices+1)} {x : Fin B.arity}
      (p : Located B (choiceAddress D H.skeleton b) j) (h : FreshExit B j x)
      (hx : q ≤ pairMeet B.after.original (x,B.keep.spin s)) :
      q < pairMeet B.after.original (x,B.keep.spin s) ∨ q < pairMeet B.after.original (x,B.keep.spin t) :=
    fresh_on_original_cone B hq s t home cones (haddr b hb) p h (off b hw) hx
  intro x hx
  rcases B.exhaustive x with ⟨a,rfl⟩ | h | h
  · exact kept a hx
  all_goals
    subst x
    cases u with
    | oldPair a b e =>
      obtain ⟨h₁,h₂,_,_⟩ := geom.1 a b e
      first | exact keptBy _ a h₁ hx | exact keptBy _ b h₂ hx
    | oldFresh a b =>
      obtain ⟨j,placed,h₁,exit,_,_⟩ := geom.2.1 a b hu
      first | exact keptBy _ a h₁ hx | exact fresh b hu zero placed exit hx
    | separate a b =>
      obtain ⟨i,j,h₁,h₂,f₁,f₂,_,_,_⟩ := geom.2.2.1 a b hu.1 hu.2
      have he : w a + w b = 0 := zero
      have ha : w a = 0 := by linarith [wnonneg a, wnonneg b]
      have hb : w b = 0 := by linarith [wnonneg a, wnonneg b]
      first | exact fresh a hu.1 ha h₁ f₁ hx | exact fresh b hu.2 hb h₂ f₂ hx
    | same a =>
      obtain ⟨i,h₁,f₁,f₂,_,_,_⟩ := geom.2.2.2.1 a hu
      first | exact fresh a hu zero h₁ f₁ hx | exact fresh a hu zero h₁ f₂ hx
    | branch a b =>
      exact (branch_no_tag geom (a := a) (w := b) (by exact hu) q tagged).elim

private theorem crossing_of_tagged {k : ℕ} (H : HistoryTree k) (q : Level) (s t : Fin k)
    (cones : forkCones H q s t)
    (anchor : ∀ x y, atOriginalTag H (x,y) q →
      q ≤ pairMeet H.original (x,s) ∧ q ≤ pairMeet H.original (y,s))
    (p : Fin k × Fin k) (tagged : atOriginalTag H p q) :
    rawPairCrossesOldFork H.original q s t p := by
  obtain ⟨hx,hy⟩ := anchor p.1 p.2 tagged
  rcases cones p.1 hx with hx | hx <;> rcases cones p.2 hy with hy | hy
  · have h := pairMeet_three_lower H.original p.1 s p.2
    rw [pairMeet_flip H.original s p.2, tagged.1] at h
    exact ((lt_min hx hy).not_ge h).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  · have h := pairMeet_three_lower H.original p.1 t p.2
    rw [pairMeet_flip H.original t p.2, tagged.1] at h
    exact ((lt_min hx hy).not_ge h).elim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in

theorem twiceTagged_uncharged_nativeCut {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) (hq : q < 1)
    (i : Fin (A.val.base.vertices+1)) (hpoint : A.val.base.contraction.point [.advance] = (i,q))
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : singleForkLegalMoveV4 D A.val.base u)
    (hv : singleForkLegalMoveV4 D (u.apply A.val.first).after v)
    (h₁ : atOriginalTag (A.val.summand u v).history (A.val.summand u v).first q)
    (h₂ : atOriginalTag (A.val.summand u v).history (A.val.summand u v).second q)
    (zero : singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.val.base.skeleton i) u +
      singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D (u.apply A.val.first).after.skeleton
        ((u.apply A.val.first).keep.vertex i)) v = 0) :
    let X := A.val.summand u v
    ∀ b : Fin 3, pairMeet X.history.original (X.pair 0 1 b) = q ∧
      rawPairCrossesOldFork X.history.original q (X.original 0) (X.original 1) (X.pair 0 1 b) := by
  let H := A.val.base
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  have hOrig : pairMeet H.original (0,1) = q := by
    rw [A.property.1.2]
    rfl
  have hi : H.testedVertex (0,1) = i := by
    have hPath : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1) =
        [.advance] := by rw [A.property.1.2]; rfl
    change (H.contraction.point (commonFieldPath H.original.tree
      (H.original.labels 0) (H.original.labels 1))).1 = _
    rw [hPath]
    exact congrArg Prod.fst hpoint
  have hz₁ := singleForkAddressOccurrencesV4_nonneg
    (singleForkVertexWeightV4_nonneg D H.skeleton i) u
  have hz₂ := singleForkAddressOccurrencesV4_nonneg
    (singleForkVertexWeightV4_nonneg D U.after.skeleton (U.keep.vertex i)) v
  have hzU : singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D H.skeleton
      (H.testedVertex (0,1))) u = 0 := by
    rw [hi]
    linarith
  have hzV : singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D U.after.skeleton
      (U.after.testedVertex (U.keep.spin 0,U.keep.spin 1))) v = 0 := by
    rw [keepTestedVertex,hi]
    linarith
  have hc : forkCones H q 0 1 := by
    intro x _
    fin_cases x
    · exact Or.inl ((pairMeet_diag H.original 0).symm ▸ hq)
    · exact Or.inr ((pairMeet_diag H.original 1).symm ▸ hq)
  have hKeepTag := first_tag_kept (A := A.val) (u := u) (v := v)
    (by cases v <;> exact hv) q
  have hTagU : atOriginalTag U.after (U.first,U.second) q := hKeepTag.1 h₁
  have hcU := uncharged_append_cones A.val.firstGeometry hq 0 1 hOrig hc u hu hTagU hzU
  have hOrigU : pairMeet U.after.original (U.keep.spin 0,U.keep.spin 1) = q :=
    (keptPairMeet U 0 1).trans hOrig
  have hcX : forkCones X.history q (X.original 0) (X.original 1) :=
    uncharged_append_cones (A.val.secondGeometry u) hq (U.keep.spin 0) (U.keep.spin 1)
      hOrigU hcU v hv h₂ hzV
  have hOrigX : pairMeet X.history.original (X.original 0,X.original 1) = q :=
    (keptPairMeet V _ _).trans hOrigU
  have HA := singleFork_tagAnchor A
  have HU := TagAnchor.keep A.val.firstGeometry u (by cases u <;> exact hu) HA
  have HX : TagAnchor X.history q (X.original 0) :=
    TagAnchor.keep (A.val.secondGeometry u) v (by cases v <;> exact hv) HU
  have act (x y : Fin X.arity) (h : atOriginalTag X.history (x,y) q) :
      q ≤ pairMeet X.history.original (x,X.original 0) ∧
        q ≤ pairMeet X.history.original (y,X.original 0) := by
    have hx := ((TagAnchor.tag_iff sameOriginalTerminal_of_contraction HX (x,y)).1 h).2
    rw [pairMeet_flip X.history.original (X.original 0) x] at hx
    have hp := pairMeet_three_lower X.history.original y x (X.original 0)
    rw [pairMeet_flip X.history.original y x, h.1] at hp
    exact ⟨hx,(le_min le_rfl hx).trans hp⟩
  change ∀ b : Fin 3, pairMeet X.history.original (X.pair 0 1 b) = q ∧
    rawPairCrossesOldFork X.history.original q (X.original 0) (X.original 1) (X.pair 0 1 b)
  intro b
  fin_cases b
  · refine ⟨hOrigX,Or.inl ⟨?_,?_⟩⟩
    · change q < pairMeet X.history.original (X.original 0,X.original 0)
      rwa [pairMeet_diag]
    · change q < pairMeet X.history.original (X.original 1,X.original 1)
      rwa [pairMeet_diag]
  · exact ⟨h₁.1,crossing_of_tagged X.history q (X.original 0) (X.original 1) hcX act X.first h₁⟩
  · exact ⟨h₂.1,crossing_of_tagged X.history q (X.original 0) (X.original 1) hcX act X.second h₂⟩

end SKUpper.Route
