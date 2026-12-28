module
public import SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open Set FourPapersCommon QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open private anc_lt addr_le from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private ancestryLevel_le from SKUpper.Assemblies.III.TaggedEarlierV3

private theorem taggedAddressMeet_parent_of_outside {v k : ℕ} (T : MarkedSkeleton v k)
    (a : TreeAddress v) (ha : legalAddress T a)
    {i : Fin (v+1)} (hi : ¬onAncestry T i a.1) (t : Level) :
    addressMeet T (i,t) a =
      addressMeet T (T.parent i,T.level (T.parent i)) a := by
  let p := T.parent i
  let b := a.1
  have hi' : ¬onAncestry T i b := hi
  have hib : i ≠ b := fun e => hi (e ▸ Subdivision.ancestry_refl T i)
  by_cases hbi : onAncestry T b i
  · have hbp : onAncestry T b p := Subdivision.ancestry_parent_of_ne T hbi hib.symm
    by_cases hpb : p = b
    · have hLevel : a.2 ≤ T.level p :=
        (addr_le T ha).trans (le_of_eq (congrArg T.level hpb.symm))
      change (if i = b then min t a.2 else if onAncestry T i b then t
        else if onAncestry T b i then a.2 else _) =
        if p = b then min (T.level p) a.2 else _
      simp only [ite_eq_right hib, ite_eq_right hi', ite_eq_left hbi, ite_eq_left hpb, min_eq_right hLevel]
    · have hpa : ¬onAncestry T p b := fun hh =>
        (anc_lt T hh hpb).not_ge (anc_lt T hbp (Ne.symm hpb)).le
      change (if i = b then min t a.2 else if onAncestry T i b then t
        else if onAncestry T b i then a.2 else _) =
        if p = b then min (T.level p) a.2 else if onAncestry T p b then _
        else if onAncestry T b p then a.2 else _
      simp only [ite_eq_right hib, ite_eq_right hi', ite_eq_left hbi, ite_eq_right hpb, ite_eq_right hpa, ite_eq_left hbp]
  · have hpb : p ≠ b := fun e => hbi (e ▸ Subdivision.ancestry_parent T i)
    have hbp : ¬onAncestry T b p :=
      fun h => hbi (Subdivision.ancestry_trans T h (Subdivision.ancestry_parent T i))
    let levels (x : Fin (v+1)) : Set ℝ :=
      {r | ∃ j, onAncestry T j x ∧ onAncestry T j b ∧ r = (T.level j : ℝ)}
    have hLevels : levels i = levels p := by
      ext r
      constructor
      · rintro ⟨j,hji,hjb,rfl⟩
        exact ⟨j,Subdivision.ancestry_parent_of_ne T hji (fun e => hi (e ▸ hjb)),hjb,rfl⟩
      · rintro ⟨j,hjp,hjb,rfl⟩
        exact ⟨j,Subdivision.ancestry_trans T hjp (Subdivision.ancestry_parent T i),hjb,rfl⟩
    unfold addressMeet
    simp only [show i = a.1 ↔ i = b from Iff.rfl, hib,
      show T.parent i = a.1 ↔ p = b from Iff.rfl, hpb, hi,
      show onAncestry T a.1 i ↔ onAncestry T b i from Iff.rfl, hbi,
      show onAncestry T a.1 (T.parent i) ↔ onAncestry T b p from Iff.rfl, hbp, ite_false]
    change projIcc 0 1 _ (sSup (levels i)) =
      if onAncestry T p b then T.level p else projIcc 0 1 _ (sSup (levels p))
    rw [hLevels]
    split
    · rename_i h
      have hm : (T.level p : ℝ) ∈ levels p := ⟨p,Subdivision.ancestry_refl T p,h,rfl⟩
      have hu : ∀ r ∈ levels p, r ≤ (T.level p : ℝ) := by
        rintro _ ⟨j,hjp,hjb,rfl⟩
        exact ancestryLevel_le hjp
      rw [le_antisymm (csSup_le ⟨_,hm⟩ hu) (le_csSup ⟨_,hu⟩ hm),
        projIcc_of_mem _ (T.level p).property]
    · rfl

theorem taggedAddressMeet_outsideChild {v k : ℕ} (T : MarkedSkeleton v k)
    (q c : Fin (v+1)) (hc : c ∈ taggedVertexChildren T q)
    (a b : TreeAddress v) (ha : legalAddress T a)
    (hOutside : ¬onAncestry T c a.1) (hInside : onAncestry T c b.1) :
    addressMeet T b a = addressMeet T (q,T.level q) a := by
  have hc' : c ≠ 0 ∧ T.parent c = q := by simpa [taggedVertexChildren] using hc
  obtain ⟨hc0,hParent⟩ := hc'
  obtain ⟨i,t⟩ := b
  induction i using (measure Fin.val).wf.induction generalizing t with
  | h i ih =>
    have hi0 : i ≠ 0 := by
      intro h
      subst i
      obtain ⟨n,_,he⟩ := hInside
      exact hc0 (he.symm.trans (T.ascend_eq_root 0 n (by simp)))
    have hout : ¬onAncestry T i a.1 :=
      fun h => hOutside (Subdivision.ancestry_trans T hInside h)
    rw [taggedAddressMeet_parent_of_outside T a ha hout]
    by_cases he : i = c
    · rw [he,hParent]
    · exact ih (T.parent i) (T.parentEarlier i hi0).1 _
        (Subdivision.ancestry_parent_of_ne T hInside (Ne.symm he))

end SKUpper.Route
