module
public import SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set
open SKUpper.Marked
open private vertexAddress vertexMeet_eq_commonSup commonLevels commonLevels_upperBound
  commonLevels_nonempty vertexMeet_swap ancestryLevel_le ancestorsComparable from SKUpper.MarkedAdapters.RoundedRankGeometryV4

namespace SKUpper.Route.MarkedHeat

private theorem coe_vertex_contact {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    (addressMeet T (vertexAddress T a) (vertexAddress T b) : ℝ) = sSup (commonLevels T a b) := by
  have hs : sSup (commonLevels T a b) ∈ Icc (0:ℝ) 1 := by
    obtain ⟨r,hr⟩ := commonLevels_nonempty T a b
    constructor
    · have hh := hr
      obtain ⟨i,_,_,he⟩ := hh
      exact ((T.level i).property.1.trans_eq he.symm).trans (le_csSup (commonLevels_upperBound T a b) hr)
    · apply csSup_le ⟨r,hr⟩
      rintro r ⟨i,_,_,rfl⟩
      exact (T.level i).property.2
  rw [vertexMeet_eq_commonSup,projIcc_of_mem _ hs]

private theorem ancestor_le_contact {v k : ℕ} (T : MarkedSkeleton v k) {i u w : Fin (v+1)}
    (hi : onAncestry T i u) (hj : onAncestry T i w) :
    T.level i ≤ addressMeet T (vertexAddress T u) (vertexAddress T w) := by
  change (T.level i : ℝ) ≤ _
  rw [coe_vertex_contact]
  exact le_csSup (commonLevels_upperBound T u w) ⟨i,hi,hj,rfl⟩

private theorem incomparable_levels {v k : ℕ} (T : MarkedSkeleton v k) {a b u w : Fin (v+1)}
    (ha : onAncestry T a u) (hb : onAncestry T b w) (hn : ¬onAncestry T a b) (hm : ¬onAncestry T b a) :
    commonLevels T u w = commonLevels T a b := by
  ext r
  constructor
  · rintro ⟨i,hi,hj,he⟩
    have left : onAncestry T i a := by
      rcases ancestorsComparable T hi ha with h|h
      · exact h
      rcases ancestorsComparable T hj hb with h'|h'
      · exact (hn (Subdivision.ancestry_trans T h h')).elim
      exact ((ancestorsComparable T h h').elim hn hm).elim
    have right : onAncestry T i b := by
      rcases ancestorsComparable T hj hb with h|h
      · exact h
      exact (hm (Subdivision.ancestry_trans T h left)).elim
    exact ⟨i,left,right,he⟩
  · rintro ⟨i,hi,hj,he⟩
    exact ⟨i,Subdivision.ancestry_trans T hi ha,Subdivision.ancestry_trans T hj hb,he⟩

private theorem incomparable_contact_le_parent {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v+1)}
    (hn : ¬onAncestry T a b) :
    addressMeet T (vertexAddress T a) (vertexAddress T b) ≤ T.level (T.parent a) := by
  change ((addressMeet T (vertexAddress T a) (vertexAddress T b) : Level) : ℝ) ≤ _
  rw [coe_vertex_contact]
  apply csSup_le (commonLevels_nonempty T a b)
  rintro r ⟨i,hi,hj,rfl⟩
  exact ancestryLevel_le T (Subdivision.ancestry_parent_of_ne T hi (fun h => hn (h ▸ hj)))

public theorem addressMeet_eq_clip_descendant_contact {v k : ℕ} (T : MarkedSkeleton v k)
    (a b : TreeAddress v) (u w : Fin (v+1))
    (ha : onAncestry T a.1 u) (hb : onAncestry T b.1 w)
    (alo : T.level (T.parent a.1) ≤ a.2) (ahi : a.2 ≤ T.level a.1)
    (blo : T.level (T.parent b.1) ≤ b.2) (bhi : b.2 ≤ T.level b.1) :
    addressMeet T a b = min (min a.2 b.2) (addressMeet T (u,T.level u) (w,T.level w)) := by
  change addressMeet T a b = min (min a.2 b.2) (addressMeet T (vertexAddress T u) (vertexAddress T w))
  by_cases e : a.1 = b.1
  · have h := ancestor_le_contact T ha (e ▸ hb)
    rw [addressMeet,ite_eq_left e,min_eq_left ((min_le_left _ _).trans (ahi.trans h))]
  by_cases h : onAncestry T a.1 b.1
  · have h₁ := ancestryLevel_le T (Subdivision.ancestry_parent_of_ne T h e)
    have h₂ := ancestor_le_contact T ha (Subdivision.ancestry_trans T h hb)
    simp only [addressMeet,ite_eq_right e,ite_eq_left h,min_eq_left (ahi.trans (h₁.trans blo))] at ⊢
    exact (min_eq_left (ahi.trans h₂)).symm
  by_cases g : onAncestry T b.1 a.1
  · have h₁ := ancestryLevel_le T (Subdivision.ancestry_parent_of_ne T g (Ne.symm e))
    have h₂ := ancestor_le_contact T (Subdivision.ancestry_trans T g ha) hb
    rw [addressMeet,ite_eq_right e,ite_eq_right h,ite_eq_left g,min_eq_right (bhi.trans (h₁.trans alo)),min_eq_left (bhi.trans h₂)]
  have same : addressMeet T (vertexAddress T u) (vertexAddress T w) =
      addressMeet T (vertexAddress T a.1) (vertexAddress T b.1) := by
    apply Subtype.ext
    rw [coe_vertex_contact,coe_vertex_contact,incomparable_levels T ha hb h g]
  have hx := (incomparable_contact_le_parent T h).trans alo
  have hy := (incomparable_contact_le_parent T g).trans blo
  have hsym : addressMeet T (vertexAddress T a.1) (vertexAddress T b.1) =
      addressMeet T (vertexAddress T b.1) (vertexAddress T a.1) := by
    exact vertexMeet_swap T _ _
  rw [same,min_eq_right (le_min hx (hsym ▸ hy))]
  simp [addressMeet, vertexAddress,e,h,g]

end SKUpper.Route.MarkedHeat
