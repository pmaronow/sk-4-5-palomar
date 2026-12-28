module
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterSignedRows
import SKUpper.Joint.ContractedMeets
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

public section
noncomputable section

open Set MeasureTheory SKUpper.Marked
open scoped Classical

namespace SKUpper.Route.EarlierFirstEndpointContacts

open EarlierFirstLaterSubtree (KeptLaterSubtree kept_ancestry)
open EarlierFirstLaterRankLaw (laterRanks keepRank kept_laterFree_eq)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem vertexMeet_real {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v + 1)) :
    (addressMeet T (atVertex T a) (atVertex T b) : ℝ) = sSup (commonLevels T a b) := by
  have eval {i : Fin (v + 1)} (ha : onAncestry T i a) (hb : onAncestry T i b)
      (h : ∀ j, onAncestry T j a → onAncestry T j b → T.level j ≤ T.level i) :
      sSup (commonLevels T a b) = T.level i :=
    le_antisymm (csSup_le (common_nonempty T a b) (by
      rintro _ ⟨j, hj, hj', rfl⟩
      exact h j hj hj')) (le_csSup (common_bdd T a b) ⟨i, ha, hb, rfl⟩)
  by_cases h : a = b
  · subst b
    rw [eval (anc_refl T a) (anc_refl T a) (fun _ h _ => anc_levels T h)]
    simp [addressMeet, atVertex]
  by_cases hab : onAncestry T a b
  · rw [eval (anc_refl T a) hab (fun _ h _ => anc_levels T h)]
    simp [addressMeet, atVertex, h, hab]
  by_cases hba : onAncestry T b a
  · rw [eval hba (anc_refl T b) (fun _ _ h => anc_levels T h)]
    simp [addressMeet, atVertex, h, hab, hba]
  exact meet_incomparable T _ _ hab hba

theorem oldFresh_contact {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {a : TreeAddress H.vertices} {u : Fin (B.after.vertices + 1)} {s : Fin B.arity}
    (ha : legalAddress H.skeleton a) (hU : Located B a u)
    (hExit : FreshExit B u s) (i : Fin k) :
    pairMeet B.after.original (s, B.keep.spin i) =
      addressMeet H.skeleton a (H.skeleton.terminal i,H.skeleton.level (H.skeleton.terminal i)) := by
  let T := B.after.skeleton
  let t := T.terminal s
  let l := T.terminal (B.keep.spin i)
  have hr := sameOriginalTerminal_of_contraction _ _ T B.after.original ⟨B.after.contraction⟩
    s (B.keep.spin i)
  change pairMeet B.after.original (s, B.keep.spin i) = addressMeet T (t, 1) (l, 1) at hr
  change pairMeet B.after.original (s,B.keep.spin i) =
    addressMeet H.skeleton a (atVertex H.skeleton (H.skeleton.terminal i))
  rw [hr, ← B.keep.ancestry _ _ ha (vertex_legal H.skeleton _), hU, old_located B i]
  change addressMeet T (t, 1) (l, 1) = addressMeet T (atVertex T u) (atVertex T l)
  rw [show (t, (1 : Level)) = atVertex T t from Prod.ext rfl (T.ends s).symm,
    show (l, (1 : Level)) = atVertex T l from Prod.ext rfl (T.ends (B.keep.spin i)).symm]
  rcases fresh_exit_at B hExit with he | ⟨_, hp, hOff⟩
  · change t = u at he
    rw [he]
  · change T.parent t = u at hp
    have hne : l ≠ t := by
      have h := outside_ne_kept B hOff (H.skeleton.terminal i)
      rwa [B.keep.terminals] at h
    apply Subtype.ext
    rw [vertexMeet_real, vertexMeet_real]
    congr 1
    ext r
    constructor
    · rintro ⟨j, h1, h2, rfl⟩
      have hj : j ≠ t := by
        intro he
        have h := anc_lt T (he ▸ h2) hne.symm
        change T.level t < T.level l at h
        rw [T.ends s, T.ends (B.keep.spin i)] at h
        exact (lt_irrefl _ h)
      exact ⟨j, hp ▸ ((anc_step T h1).resolve_left hj), h2, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      exact ⟨j, anc_trans T (hp.symm ▸ h1) (anc_parent T t), h2, rfl⟩

private theorem vertexMeet_trimFirst {v k : ℕ} (T : MarkedSkeleton v k)
    {a b p : Fin (v+1)} (hp : T.parent a = p) (hOutside : ¬ onAncestry T a b) :
    addressMeet T (atVertex T a) (atVertex T b) =
      addressMeet T (atVertex T p) (atVertex T b) := by
  apply Subtype.ext
  rw [vertexMeet_real,vertexMeet_real]
  congr 1
  ext r
  constructor
  · rintro ⟨i,hia,hib,rfl⟩
    have hne : i ≠ a := fun e => hOutside (e ▸ hib)
    exact ⟨i,hp ▸ ancestry_to_parent hia hne,hib,rfl⟩
  · rintro ⟨i,hip,hib,rfl⟩
    exact ⟨i,ancestry_trans hip (hp ▸ ancestry_parent T a),hib,rfl⟩

private theorem vertexMeet_swap {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    addressMeet T (atVertex T a) (atVertex T b) =
      addressMeet T (atVertex T b) (atVertex T a) := by
  apply Subtype.ext
  rw [vertexMeet_real,vertexMeet_real]
  congr 1
  ext r
  exact ⟨fun ⟨i,h₁,h₂,h₃⟩ => ⟨i,h₂,h₁,h₃⟩,fun ⟨i,h₁,h₂,h₃⟩ => ⟨i,h₂,h₁,h₃⟩⟩

private theorem terminal_no_ancestry {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v+1)} (h : T.level a = 1) (hn : a ≠ b) :
    ¬ onAncestry T a b := by
  intro e
  exact (h ▸ ancestry_level_lt e hn).not_ge (T.level b).property.2

theorem freshFresh_contact {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {a b : TreeAddress H.vertices} {u v : Fin (B.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hu : Located B a u) (hv : Located B b v)
    (hExitU : FreshExit B u B.first) (hExitV : FreshExit B v B.second)
    (hFields : DistinctExitFields B u v) :
    pairMeet B.after.original (B.first,B.second) = addressMeet H.skeleton a b := by
  let T := B.after.skeleton
  let x := T.terminal B.first
  let y := T.terminal B.second
  have hMeet := sameOriginalTerminal_of_contraction _ _ T B.after.original ⟨B.after.contraction⟩
    B.first B.second
  change pairMeet B.after.original (B.first,B.second) = addressMeet T (x,1) (y,1) at hMeet
  rw [hMeet,← B.keep.ancestry _ _ ha hb,hu,hv]
  change addressMeet T (x,1) (y,1) = addressMeet T (atVertex T u) (atVertex T v)
  rw [show (x,(1 : Level)) = atVertex T x from Prod.ext rfl (T.ends B.first).symm,
    show (y,(1 : Level)) = atVertex T y from Prod.ext rfl (T.ends B.second).symm]
  have trimU : addressMeet T (atVertex T x) (atVertex T y) =
      addressMeet T (atVertex T u) (atVertex T y) := by
    rcases fresh_exit_at B hExitU with h | ⟨_,hp,hOff⟩
    · rw [show x = u from h]
    · have hNe : x ≠ y := by
        intro e
        have hTop := (hFields e).2
        have hn : u ≠ x := by
          intro ee
          apply hOff a ha
          change Located B a x
          rw [← ee]
          exact hu
        have hl := ancestry_level_lt (hp ▸ ancestry_parent T x) hn
        exact (hTop ▸ hl).not_ge (T.level x).property.2
      exact vertexMeet_trimFirst T hp (terminal_no_ancestry T (T.ends B.first) hNe)
  rw [trimU,vertexMeet_swap T u y,vertexMeet_swap T u v]
  rcases fresh_exit_at B hExitV with h | ⟨_,hp,hOff⟩
  · rw [show y = v from h]
  · have hn : y ≠ u := by
      intro e
      apply hOff a ha
      change Located B a y
      rw [e]
      exact hu
    exact vertexMeet_trimFirst T hp (terminal_no_ancestry T (T.ends B.second) hn)

theorem keptRank_legal_point {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {late : Fin (H.vertices+1)} (h : KeptLaterSubtree B late)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hl : b ∈ laterRanks D H.skeleton late) :
    legalChoice D B.after.skeleton (keepRank B b) ∧
      B.keep.point (choiceAddress D H.skeleton b) = choiceAddress D B.after.skeleton (keepRank B b) := by
  cases b with
  | inl i => exact ⟨trivial,B.keep.keep_vertex i⟩
  | inr iw =>
    obtain ⟨i,w⟩ := iw
    let x := freeQuantile D w
    let T := H.skeleton
    let S := B.after.skeleton
    let a : TreeAddress H.vertices := (i,x)
    let c := B.keep.point a
    let j := B.keep.vertex i
    change w ∈ Ioo 0 (1-D.s) ∧ legalAddress T a at hb
    change onAncestry T late i ∧ T.level late ≤ x at hl
    have hLegal : legalAddress S (j,x) := by
      have hm : w ∈ EarlierFirstLaterRankLaw.laterFree D T late i := ⟨hl.2,hb.2⟩
      rw [← kept_laterFree_eq h hl.1] at hm
      exact hm.2
    refine ⟨⟨hb.1,hLegal⟩,?_⟩
    change c = (j,x)
    have hc : c.2 = x := B.keep.same_time a hb.2
    refine Prod.ext ?_ hc
    have hx : x ≤ T.level i := legal_le_level hb.2
    rcases hx.eq_or_lt with eq | lt
    · change (B.keep.point (i,x)).1 = j
      rw [eq,B.keep.keep_vertex]
    · have hn : i ≠ late := fun eq => lt.not_ge (eq ▸ hl.2)
      have hMeet : addressMeet T a (atVertex T i) = x :=
        (meet_eq_left hb.2 (vertex_legal T i)).2 ⟨ancestry_refl _ _,hx⟩
      have hm := B.keep.ancestry a (atVertex T i) hb.2 (vertex_legal T i)
      rw [show B.keep.point (atVertex T i) = atVertex S j from B.keep.keep_vertex i,hMeet,← hc] at hm
      have hAnc : onAncestry S c.1 j := ((meet_eq_left (B.keep.legality a hb.2) (vertex_legal S j)).1 hm).1
      by_contra ne
      have hParent := ancestry_level_le (ancestry_to_parent hAnc ne)
      rw [show S.parent j = B.keep.vertex (T.parent i) from h.parent i hl.1 hn,keep_level] at hParent
      have hLower : T.level (T.parent i) < x := (hb.2.resolve_left lt.ne).1
      exact hLower.not_ge (hc ▸ (legal_le_level (B.keep.legality a hb.2)).trans hParent)

end SKUpper.Route.EarlierFirstEndpointContacts
