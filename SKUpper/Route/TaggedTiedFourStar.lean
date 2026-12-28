module
public import SKUpper.Assemblies.VI.ReservedProtectedTiedSkeletonV8
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
public import SKUpper.Route.TaggedTiedFourOldSame
public import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route

open TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure TiedFourOriginalStar {k : ℕ} (H : HistoryTree k)
    (t : Fin (H.vertices+1)) (p : Level) (labels : Fin 4 ↪ Fin k) : Prop where
  level : H.skeleton.level t = p
  distinct : Function.Injective (H.skeleton.terminal ∘ labels)
  parent : ∀ i, H.skeleton.parent (H.skeleton.terminal (labels i)) = t
  meets : ∀ i j, i ≠ j → pairMeet H.original (labels i,labels j) = p

theorem protectedTie_fourOriginalStar {D : Trial} {p : Level}
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p) :
    TiedFourOriginalStar A.val.base (A.val.base.contraction.point [.advance]).1 p
      (Function.Embedding.refl (Fin 4)) := by
  let H := A.val.base
  let t := (H.contraction.point [.advance]).1
  have cut := commonTaggedFork_protected A
  obtain ⟨z,lev,_,hInj,parents,_⟩ := reservedProtectedTied_verticesV8 hp.1 hp.2 H
    A.property.1 A.property.2.1
  have e : z = t := ancestor_eq_of_level_eq
    (show onAncestry H.skeleton z (H.skeleton.terminal 0) from by
      rw [← parents 0]
      exact Subdivision.ancestry_parent H.skeleton (H.skeleton.terminal 0))
    (cut.descends 0) (lev.trans cut.level.symm)
  exact ⟨cut.level,hInj,fun i => (parents i).trans e,cut.meets⟩

theorem protectedTie_fourOriginalStar_afterOld {D : Trial} {p : Level}
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (i j : Fin 4) (hne : i ≠ j) :
    let U := A.val.first.oldPair i j hne
    let t := U.keep.vertex (A.val.base.contraction.point [.advance]).1
    TiedFourOriginalStar U.after t p ⟨U.keep.spin,U.keep.spin_injective⟩ := by
  intro U t
  let o := (A.val.base.contraction.point [.advance]).1
  have hStar := protectedTie_fourOriginalStar hp A
  have sub := EarlierFirstLaterSubtree.oldPair_keeps_laterSubtree A.val.firstGeometry o i j hne
  have lv := U.keep.same_time (o,A.val.base.skeleton.level o) (Or.inl rfl)
  rw [U.keep.keep_vertex] at lv
  refine ⟨lv.trans hStar.level,?_,?_,?_⟩
  · intro i j h
    change U.after.skeleton.terminal (U.keep.spin i) = U.after.skeleton.terminal (U.keep.spin j) at h
    rw [← U.keep.terminals,← U.keep.terminals] at h
    exact hStar.distinct (SourceConstruction.keep_vertex_injective U.keep h)
  · intro l
    let v := A.val.base.skeleton.terminal l
    have anc : onAncestry A.val.base.skeleton o v := by
      have he : A.val.base.skeleton.parent v = o := hStar.parent l
      have h := Subdivision.ancestry_parent A.val.base.skeleton v
      rwa [he] at h
    have hn : v ≠ o := by
      intro eq
      have he : p = (1 : Level) := hStar.level.symm.trans
        ((congrArg A.val.base.skeleton.level eq).symm.trans (A.val.base.skeleton.ends l))
      exact hp.2.ne (congrArg Subtype.val he)
    change U.after.skeleton.parent (U.after.skeleton.terminal (U.keep.spin l)) = _
    rw [← U.keep.terminals,sub.parent v anc hn]
    exact congrArg U.keep.vertex (hStar.parent l)
  · intro a b hab
    exact (keptPairMeet U a b).trans (hStar.meets a b hab)

private theorem star_terminal_no_ancestor {k : ℕ} {H : HistoryTree k} {t : Fin (H.vertices+1)} {p : Level}
    {labels : Fin 4 ↪ Fin k} (h : TiedFourOriginalStar H t p labels)
    {i j : Fin 4} (hne : i ≠ j) :
    ¬onAncestry H.skeleton (H.skeleton.terminal (labels i)) (H.skeleton.terminal (labels j)) := by
  intro anc
  have hb := ancestry_level_lt anc (fun he => hne (h.distinct he))
  rw [H.skeleton.ends,H.skeleton.ends] at hb
  exact hb.false

theorem TiedFourOriginalStar.addressMeet {k : ℕ} {H : HistoryTree k} {t : Fin (H.vertices+1)} {p : Level}
    {labels : Fin 4 ↪ Fin k} (h : TiedFourOriginalStar H t p labels)
    {i j : Fin 4} (hne : i ≠ j) (z w : Level) :
    SKUpper.addressMeet H.skeleton (H.skeleton.terminal (labels i),z)
      (H.skeleton.terminal (labels j),w) = p := by
  let a := H.skeleton.terminal (labels i)
  let b := H.skeleton.terminal (labels j)
  have he : a ≠ b := fun e => hne (h.distinct e)
  have qab : ¬ onAncestry H.skeleton a b := star_terminal_no_ancestor h hne
  have qba : ¬ onAncestry H.skeleton b a := star_terminal_no_ancestor h hne.symm
  have old : SKUpper.addressMeet H.skeleton (a,1) (b,1) = p :=
    (terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ (labels i) (labels j)).symm.trans
      (h.meets i j hne)
  change SKUpper.addressMeet H.skeleton (a,z) (b,w) = p
  simpa only [SKUpper.addressMeet,Prod.fst,Prod.snd,he,qab,qba,ite_false] using old

end SKUpper.Route
