module
public import SKUpper.Route.PreservedMeetOrigin
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4
import all SKUpper.Joint.MarkedAddresses
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical

namespace SKUpper.Route

open private commonPointGeometry ancestor_eq_of_level_eq vertexMeet_iff
  from SKUpper.Assemblies.III.TaggedEarlierV3
open private terminal_descendant from SKUpper.Joint.MarkedAddresses
open private ancestryLevel_le ancestryLevel_lt ancestorsComparable terminal_not_ancestor
  keep_terminal_address meet_to_terminal_of_path settledOutside_not_ancestor
  freshTerminal_ne_old from SKUpper.MarkedAdapters.RoundedRankGeometryV4
open private legal_of_moveWeight_ne from SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4

def CompleteMarkedPairOrigins {k : ℕ} (H : HistoryTree k) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∃ m ∈ H.marks, m.vertex = H.testedVertex (i,j)

private abbrev MarkedAt {k : ℕ} (H : HistoryTree k) (x : Fin (H.vertices+1)) : Prop :=
  ∃ m ∈ H.marks, m.vertex = x

private theorem testedMeet_geometry {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    let T := H.skeleton
    let m := H.testedVertex (i,j)
    onAncestry T m (T.terminal i) ∧ onAncestry T m (T.terminal j) ∧
      ∀ a, onAncestry T a (T.terminal i) → onAncestry T a (T.terminal j) →
        T.level a ≤ T.level m :=
  (commonPointGeometry H.contraction i j).2

private theorem testedMeet_swap {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    H.testedVertex (i,j) = H.testedVertex (j,i) := by
  obtain ⟨hi,hj,hmax⟩ := testedMeet_geometry H i j
  obtain ⟨h'j,h'i,h'max⟩ := testedMeet_geometry H j i
  exact ancestor_eq_of_level_eq hi h'i (le_antisymm (h'max _ hj hi) (hmax _ h'i h'j))

private theorem sameTerminal_testedMeet {k : ℕ} (H : HistoryTree k) (i j : Fin k)
    (same : H.skeleton.terminal i = H.skeleton.terminal j) :
    H.testedVertex (i,j) = H.skeleton.terminal i := by
  let T := H.skeleton
  obtain ⟨h, _, hmax⟩ := testedMeet_geometry H i j
  have second : onAncestry T (T.terminal i) (T.terminal j) :=
    same.symm ▸ Subdivision.ancestry_refl T (T.terminal i)
  exact ancestor_eq_of_level_eq h (Subdivision.ancestry_refl T _)
    (le_antisymm (ancestryLevel_le T h) (hmax _ (Subdivision.ancestry_refl T _) second))

private theorem childBranches_distinct {k : ℕ} (H : HistoryTree k)
    {x y v : Fin (H.vertices+1)} (hx : x ≠ 0) (hy : y ≠ 0)
    (px : H.skeleton.parent x = v) (py : H.skeleton.parent y = v) (hne : x ≠ y)
    {i j : Fin k} (xi : onAncestry H.skeleton x (H.skeleton.terminal i))
    (yj : onAncestry H.skeleton y (H.skeleton.terminal j)) :
    i ≠ j ∧ H.testedVertex (i,j) = v := by
  let T := H.skeleton
  have lx : T.level v < T.level x := by rw [← px]; exact (T.parentEarlier x hx).2
  have ly : T.level v < T.level y := by rw [← py]; exact (T.parentEarlier y hy).2
  have nxy : ¬ onAncestry T x y := by
    intro h
    have hv : onAncestry T x v := py ▸ Subdivision.ancestry_parent_of_ne T h hne
    exact lx.not_ge (ancestryLevel_le T hv)
  have nyx : ¬ onAncestry T y x := by
    intro h
    have hv : onAncestry T y v := px ▸ Subdivision.ancestry_parent_of_ne T h hne.symm
    exact ly.not_ge (ancestryLevel_le T hv)
  have hneij : i ≠ j := by
    intro h
    rcases ancestorsComparable T xi (h.symm ▸ yj) with hxy | hyx
    · exact nxy hxy
    · exact nyx hyx
  let m := H.testedVertex (i,j)
  obtain ⟨mi,mj,mmax⟩ := testedMeet_geometry H i j
  have vi := Subdivision.ancestry_trans T (px ▸ Subdivision.ancestry_parent T x) xi
  have vj := Subdivision.ancestry_trans T (py ▸ Subdivision.ancestry_parent T y) yj
  have lower : T.level v ≤ T.level m := mmax v vi vj
  have upper : T.level m ≤ T.level v := by
    by_contra! h
    have aboveChild {a b : Fin (H.vertices+1)} (p : T.parent a = v)
        (ab : onAncestry T a b) (mb : onAncestry T m b) : onAncestry T a m := by
      rcases ancestorsComparable T ab mb with am | ma
      · exact am
      · by_cases n : m = a
        · exact n.symm ▸ Subdivision.ancestry_refl T a
        · have mv : onAncestry T m v := p ▸ Subdivision.ancestry_parent_of_ne T ma n
          exact (h.not_ge (ancestryLevel_le T mv)).elim
    rcases ancestorsComparable T (aboveChild px xi mi) (aboveChild py yj mj) with hxy | hyx
    · exact nxy hxy
    · exact nyx hyx
  exact ⟨hneij,ancestor_eq_of_level_eq mi vi (le_antisymm upper lower)⟩

private theorem branchingVertex_marked {k : ℕ} (H : HistoryTree k)
    (complete : CompleteMarkedPairOrigins H) (v : Fin (H.vertices+1))
    (nonunary : outgoingCount H.skeleton v ≠ 1) : MarkedAt H v := by
  let T := H.skeleton
  let children := Finset.univ.filter (fun a : Fin (H.vertices+1) => a ≠ 0 ∧ T.parent a = v)
  let draws := Finset.univ.filter (fun a : Fin k => T.terminal a = v)
  have count : outgoingCount T v = children.card + draws.card := rfl
  by_cases ht : T.level v = 1
  · have noChildren : children = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hc₀,hc₁⟩ := (Finset.mem_filter.mp hc).2
      have h := (T.parentEarlier c hc₀).2
      rw [hc₁,ht] at h
      exact ((T.level c).property.2.not_gt) h
    obtain ⟨i,hi⟩ := T.occupied v ht
    have hpos : 0 < draws.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    rw [count,noChildren,Finset.card_empty,Nat.zero_add] at nonunary
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < draws.card by omega)
    have aV := (Finset.mem_filter.mp ha).2
    have bV := (Finset.mem_filter.mp hb).2
    obtain ⟨m,hm,he⟩ := complete a b hab
    exact ⟨m,hm,he.trans ((sameTerminal_testedMeet H a b (aV.trans bV.symm)).trans aV)⟩
  · have htlt : T.level v < 1 := lt_of_le_of_ne (T.level v).property.2 ht
    have noDraws : draws = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact ht (((congrArg T.level (Finset.mem_filter.mp ha).2).symm).trans (T.ends a))
    obtain ⟨c,hc₀,hc₁⟩ := T.continues v htlt
    have hpos : 0 < children.card :=
      Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc₀,hc₁⟩⟩
    rw [count,noDraws,Finset.card_empty,Nat.add_zero] at nonunary
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < children.card by omega)
    obtain ⟨i,hi⟩ := terminal_descendant T x
    obtain ⟨j,hj⟩ := terminal_descendant T y
    obtain ⟨hij,hmeet⟩ := childBranches_distinct H
      (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
      (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2 hne hi hj
    obtain ⟨m,hm,hmark⟩ := complete i j hij
    exact ⟨m,hm,hmark.trans hmeet⟩

private theorem kept_markedAt {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (v : Fin (H.vertices+1)) (h : MarkedAt H v) : MarkedAt B.after (B.keep.vertex v) := by
  obtain ⟨m,hm,hv⟩ := h
  exact ⟨⟨m.name,m.rank,B.keep.vertex m.vertex⟩, by
    rw [marks.2]
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m,hm,rfl⟩)),
    congrArg B.keep.vertex hv⟩

private theorem extra_markedAt {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (m : HistoryMark B.after.vertices) (hm : m ∈ extra) : MarkedAt B.after m.vertex := by
  exact ⟨m, marks.2.symm ▸ List.mem_append.mpr (Or.inr hm), rfl⟩

private theorem attachment_marked {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (complete : CompleteMarkedPairOrigins H)
    (b : AddressChoice H.vertices) (pay : addressCoefficient D H.skeleton b ≠ 0)
    {v : Fin (B.after.vertices+1)} (place : Located B (choiceAddress D H.skeleton b) v)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra) (n : ℕ)
    (listed : ∀ m ∈ newChoiceMark n v b, m ∈ extra) : MarkedAt B.after v := by
  cases b with
  | inl i =>
    have hdeg : outgoingCount H.skeleton i ≠ 1 := by
      intro one
      simp [addressCoefficient,legalChoice,one] at pay
    have place' : B.keep.point (i,H.skeleton.level i) = (v,B.after.skeleton.level v) := place
    have same : B.keep.vertex i = v :=
      congrArg Prod.fst ((B.keep.keep_vertex i).symm.trans place')
    exact same ▸ kept_markedAt B marks i (branchingVertex_marked H complete i hdeg)
  | inr data =>
    obtain ⟨i,r⟩ := data
    let m : HistoryMark B.after.vertices := ⟨n,some r,v⟩
    exact extra_markedAt B marks m (listed m (by simp [m,newChoiceMark]))

private theorem located_has_old_descendant {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {a : TreeAddress H.vertices} {v : Fin (B.after.vertices+1)}
    (legal : legalAddress H.skeleton a) (place : Located B a v) :
    ∃ i : Fin k, onAncestry B.after.skeleton v (B.after.skeleton.terminal (B.keep.spin i)) := by
  obtain ⟨i,hi⟩ := terminal_descendant H.skeleton a.1
  have ht := B.keep.same_time a legal
  rw [place] at ht
  have h := B.keep.ancestry a (H.skeleton.terminal i,1) legal (Or.inl (H.skeleton.ends i).symm)
  rw [place,keep_terminal_address] at h
  refine ⟨i,(vertexMeet_iff B.after.skeleton v (B.keep.spin i)).1 ?_⟩
  exact h.trans ((meet_to_terminal_of_path H.skeleton a _ hi).trans ht.symm)

private theorem deeperCommon_of_comparable {v k : ℕ} (T : MarkedSkeleton v k)
    {x y n : Fin (v+1)}
    (hx : onAncestry T n x ∨ onAncestry T x n)
    (hy : onAncestry T n y ∨ onAncestry T y n) :
    ∃ z, (z = n ∨ z = x ∨ z = y) ∧ onAncestry T z x ∧ onAncestry T z y := by
  rcases hx with nx | xn <;> rcases hy with ny | yn
  · exact ⟨n,Or.inl rfl,nx,ny⟩
  · exact ⟨y,Or.inr (Or.inr rfl),Subdivision.ancestry_trans T yn nx,Subdivision.ancestry_refl T _⟩
  · exact ⟨x,Or.inr (Or.inl rfl),Subdivision.ancestry_refl T _,Subdivision.ancestry_trans T xn ny⟩
  · rcases ancestorsComparable T xn yn with xy | yx
    · exact ⟨x,Or.inr (Or.inl rfl),Subdivision.ancestry_refl T _,xy⟩
    · exact ⟨y,Or.inr (Or.inr rfl),yx,Subdivision.ancestry_refl T _⟩

private theorem markedMeet_below_attachments {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (complete : CompleteMarkedPairOrigins H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (a b : Fin B.arity) (x y : Fin (B.after.vertices+1)) (i j : Fin k)
    (xa : onAncestry B.after.skeleton x (B.after.skeleton.terminal a))
    (yb : onAncestry B.after.skeleton y (B.after.skeleton.terminal b))
    (xi : onAncestry B.after.skeleton x (B.after.skeleton.terminal (B.keep.spin i)))
    (yj : onAncestry B.after.skeleton y (B.after.skeleton.terminal (B.keep.spin j)))
    (mx : onAncestry B.after.skeleton (B.after.testedVertex (a,b)) x)
    (my : onAncestry B.after.skeleton (B.after.testedVertex (a,b)) y)
    (mneX : B.after.testedVertex (a,b) ≠ x) (mneY : B.after.testedVertex (a,b) ≠ y) :
    MarkedAt B.after (B.after.testedVertex (a,b)) := by
  let J := B.after
  let T := J.skeleton
  let m := J.testedVertex (a,b)
  let n := J.testedVertex (B.keep.spin i,B.keep.spin j)
  obtain ⟨_,_,maxM⟩ := testedMeet_geometry J a b
  obtain ⟨ni,nj,maxN⟩ := testedMeet_geometry J (B.keep.spin i) (B.keep.spin j)
  have mi := Subdivision.ancestry_trans T mx xi
  have mj := Subdivision.ancestry_trans T my yj
  have lm : T.level m ≤ T.level n := maxN m mi mj
  have hx : T.level m < T.level x := ancestryLevel_lt T mx mneX
  have hy : T.level m < T.level y := ancestryLevel_lt T my mneY
  have eq : m = n := by
    by_contra ne
    have hn : T.level m < T.level n := lt_of_le_of_ne lm
      (fun e => ne (ancestor_eq_of_level_eq mi ni e))
    obtain ⟨z,hz,zx,zy⟩ := deeperCommon_of_comparable T
      (ancestorsComparable T ni xi) (ancestorsComparable T nj yj)
    have tooLow : T.level z ≤ T.level m :=
      maxM z (Subdivision.ancestry_trans T zx xa) (Subdivision.ancestry_trans T zy yb)
    rcases hz with rfl | rfl | rfl
    · exact hn.not_ge tooLow
    · exact hx.not_ge tooLow
    · exact hy.not_ge tooLow
  have different : i ≠ j := by
    intro equal
    have nt : n = T.terminal (B.keep.spin i) :=
      sameTerminal_testedMeet J _ _ (by rw [equal])
    have hm : T.level m = 1 := by rw [eq,nt,T.ends]
    rw [hm] at hx
    exact (T.level x).property.2.not_gt hx
  obtain ⟨tag,inOld,atMeet⟩ := complete i j different
  obtain ⟨member,newVertex,_,_⟩ := append_preservesMarkedMeet B marks i j tag inOld atMeet
  exact ⟨_,member,newVertex.trans eq.symm⟩

private theorem freshSite_ancestor {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {v : Fin (B.after.vertices+1)} {l : Fin B.arity} (fresh : FreshExit B v l) :
    onAncestry B.after.skeleton v (B.after.skeleton.terminal l) := by
  let T := B.after.skeleton
  by_cases atOne : T.level v = 1
  · have exactSite : T.terminal l = v := by simpa [T,atOne] using fresh.2
    rw [exactSite]
    exact Subdivision.ancestry_refl T _
  · have exit : T.terminal l ≠ 0 ∧ T.parent (T.terminal l) = v ∧ OutsideOld B (T.terminal l) := by
      simpa [T,atOne] using fresh.2
    rw [← exit.2.1]
    exact Subdivision.ancestry_parent T _

private theorem ancestor_of_freshSite {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {v m : Fin (B.after.vertices+1)} {l : Fin B.arity} (fresh : FreshExit B v l)
    (h : onAncestry B.after.skeleton m (B.after.skeleton.terminal l))
    (different : B.after.skeleton.level v ≠ 1 → m ≠ B.after.skeleton.terminal l) :
    onAncestry B.after.skeleton m v := by
  let T := B.after.skeleton
  by_cases atOne : T.level v = 1
  · have exactSite : T.terminal l = v := by simpa [T,atOne] using fresh.2
    exact exactSite ▸ h
  · have exit : T.terminal l ≠ 0 ∧ T.parent (T.terminal l) = v ∧ OutsideOld B (T.terminal l) := by
      simpa [T,atOne] using fresh.2
    exact exit.2.1 ▸ Subdivision.ancestry_parent_of_ne T h (different atOne)

private theorem mixedMeet_atOrBelow {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (complete : CompleteMarkedPairOrigins H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (i : Fin k) (l : Fin B.arity) {a : TreeAddress H.vertices}
    (legal : legalAddress H.skeleton a) {site : Fin (B.after.vertices+1)}
    (placed : Located B a site) (named : MarkedAt B.after site)
    (onNew : onAncestry B.after.skeleton site (B.after.skeleton.terminal l))
    (below : onAncestry B.after.skeleton (B.after.testedVertex (B.keep.spin i,l)) site) :
    MarkedAt B.after (B.after.testedVertex (B.keep.spin i,l)) := by
  let T := B.after.skeleton
  let old := T.terminal (B.keep.spin i)
  let m := B.after.testedVertex (B.keep.spin i,l)
  change MarkedAt B.after m
  by_cases eq : m = site
  · exact eq.symm ▸ named
  have notTerminal : m ≠ old := by
    intro he
    have tooHigh : T.level m < T.level site := ancestryLevel_lt T below eq
    rw [he, show T.level old = 1 from T.ends _] at tooHigh
    exact (T.level site).property.2.not_gt tooHigh
  obtain ⟨j,hj⟩ := located_has_old_descendant B legal placed
  have tested := testedMeet_geometry B.after (B.keep.spin i) l
  exact markedMeet_below_attachments B complete marks (B.keep.spin i) l old site i j
    (Subdivision.ancestry_refl T _) onNew (Subdivision.ancestry_refl T _) hj
    tested.1 below notTerminal eq

private theorem oldFresh_testedMark {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (complete : CompleteMarkedPairOrigins H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (i : Fin k) (l : Fin B.arity) {a : TreeAddress H.vertices}
    (legal : legalAddress H.skeleton a) {site : Fin (B.after.vertices+1)}
    (placed : Located B a site) (named : MarkedAt B.after site) (fresh : FreshExit B site l) :
    MarkedAt B.after (B.after.testedVertex (B.keep.spin i,l)) := by
  let T := B.after.skeleton
  obtain ⟨old,new,_⟩ := testedMeet_geometry B.after (B.keep.spin i) l
  have below := ancestor_of_freshSite B fresh new (fun atOne eq =>
    terminal_not_ancestor T (T.ends l) (freshTerminal_ne_old B fresh i atOne) (eq ▸ old))
  exact mixedMeet_atOrBelow B complete marks i l legal placed named
    (freshSite_ancestor B fresh) below

private theorem future_testedMark {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (complete : CompleteMarkedPairOrigins H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (i : Fin k) (l : Fin B.arity) {a : TreeAddress H.vertices}
    (legal : legalAddress H.skeleton a) {site z : Fin (B.after.vertices+1)}
    (placed : Located B a site) (named : MarkedAt B.after site)
    (outside : OutsideOld B z) (parent : B.after.skeleton.parent z = site)
    (fresh : FreshExit B z l) :
    MarkedAt B.after (B.after.testedVertex (B.keep.spin i,l)) := by
  let T := B.after.skeleton
  obtain ⟨old,new,_⟩ := testedMeet_geometry B.after (B.keep.spin i) l
  have belowZ := ancestor_of_freshSite B fresh new (fun atOne eq =>
    terminal_not_ancestor T (T.ends l) (freshTerminal_ne_old B fresh i atOne) (eq ▸ old))
  have neZ : B.after.testedVertex (B.keep.spin i,l) ≠ z :=
    fun e => settledOutside_not_ancestor B outside i (e ▸ old)
  have belowSite := parent ▸ Subdivision.ancestry_parent_of_ne T belowZ neZ
  have onNew := Subdivision.ancestry_trans T (parent ▸ Subdivision.ancestry_parent T z)
    (freshSite_ancestor B fresh)
  exact mixedMeet_atOrBelow B complete marks i l legal placed named onNew belowSite

private theorem twoFresh_ancestors {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {x y : Fin (B.after.vertices+1)} (f₁ : FreshExit B x B.first) (f₂ : FreshExit B y B.second)
    (distinct : DistinctExitFields B x y) :
    onAncestry B.after.skeleton (B.after.testedVertex (B.first,B.second)) x ∧
      onAncestry B.after.skeleton (B.after.testedVertex (B.first,B.second)) y := by
  let T := B.after.skeleton
  obtain ⟨first,second,_⟩ := testedMeet_geometry B.after B.first B.second
  constructor
  · apply ancestor_of_freshSite B f₁ first
    intro atOne eq
    by_cases e : T.terminal B.first = T.terminal B.second
    · exact atOne (distinct e).2
    · exact terminal_not_ancestor T (T.ends B.first) e (eq ▸ second)
  · apply ancestor_of_freshSite B f₂ second
    intro atOne eq
    by_cases e : T.terminal B.first = T.terminal B.second
    · obtain ⟨hxy,hx⟩ := distinct e
      exact atOne (hxy ▸ hx)
    · exact terminal_not_ancestor T (T.ends B.second) (Ne.symm e) (eq ▸ first)

private theorem twoFresh_sameTestedMark {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {x : Fin (B.after.vertices+1)} (f₁ : FreshExit B x B.first) (f₂ : FreshExit B x B.second)
    (distinct : DistinctExitFields B x x) (named : MarkedAt B.after x) :
    MarkedAt B.after (B.after.testedVertex (B.first,B.second)) := by
  let T := B.after.skeleton
  have below := (twoFresh_ancestors B f₁ f₂ distinct).1
  have a₁ := freshSite_ancestor B f₁
  have a₂ := freshSite_ancestor B f₂
  obtain ⟨first,_,max⟩ := testedMeet_geometry B.after B.first B.second
  have eq := ancestor_eq_of_level_eq first a₁ (le_antisymm (ancestryLevel_le T below) (max _ a₁ a₂))
  exact eq.symm ▸ named

private theorem twoFresh_separateTestedMark {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (complete : CompleteMarkedPairOrigins H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    {p q : TreeAddress H.vertices} (legalP : legalAddress H.skeleton p)
    (legalQ : legalAddress H.skeleton q)
    {x y : Fin (B.after.vertices+1)} (locX : Located B p x) (locY : Located B q y)
    (f₁ : FreshExit B x B.first) (f₂ : FreshExit B y B.second)
    (distinct : DistinctExitFields B x y) (namedX : MarkedAt B.after x) (namedY : MarkedAt B.after y) :
    MarkedAt B.after (B.after.testedVertex (B.first,B.second)) := by
  by_cases eqX : B.after.testedVertex (B.first,B.second) = x
  · exact eqX.symm ▸ namedX
  by_cases eqY : B.after.testedVertex (B.first,B.second) = y
  · exact eqY.symm ▸ namedY
  obtain ⟨i,hi⟩ := located_has_old_descendant B legalP locX
  obtain ⟨j,hj⟩ := located_has_old_descendant B legalQ locY
  obtain ⟨hx,hy⟩ := twoFresh_ancestors B f₁ f₂ distinct
  exact markedMeet_below_attachments B complete marks B.first B.second x y i j
    (freshSite_ancestor B f₁) (freshSite_ancestor B f₂) hi hj hx hy eqX eqY

private theorem oldOld_testedMark {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (complete : CompleteMarkedPairOrigins H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (i j : Fin k) (different : B.keep.spin i ≠ B.keep.spin j) :
    MarkedAt B.after (B.after.testedVertex (B.keep.spin i,B.keep.spin j)) := by
  obtain ⟨m,member,atMeet⟩ := complete i j (fun h => different (congrArg B.keep.spin h))
  have retained := append_preservesMarkedMeet B marks i j m member atMeet
  exact ⟨_,retained.1,retained.2.1⟩

private theorem complete_of_afterPairs {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (complete : CompleteMarkedPairOrigins H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (first : ∀ i, B.keep.spin i ≠ B.first → MarkedAt B.after (B.after.testedVertex (B.keep.spin i,B.first)))
    (second : ∀ i, B.keep.spin i ≠ B.second → MarkedAt B.after (B.after.testedVertex (B.keep.spin i,B.second)))
    (newPair : MarkedAt B.after (B.after.testedVertex (B.first,B.second))) :
    CompleteMarkedPairOrigins B.after := by
  intro a b ne
  rcases B.exhaustive a with ⟨i,rfl⟩ | rfl | rfl <;>
    rcases B.exhaustive b with ⟨j,rfl⟩ | rfl | rfl
  · exact oldOld_testedMark B complete marks i j ne
  · exact first i ne
  · exact second i ne
  · rw [testedMeet_swap B.after B.first (B.keep.spin j)]
    exact first j ne.symm
  · exact (ne rfl).elim
  · exact newPair
  · rw [testedMeet_swap B.after B.second (B.keep.spin j)]
    exact second j ne.symm
  · rw [testedMeet_swap B.after B.second B.first]
    exact newPair
  · exact (ne rfl).elim

private theorem choice_is_legalAddress {D : Trial} {k : ℕ} {H : HistoryTree k}
    (b : AddressChoice H.vertices) (legal : legalChoice D H.skeleton b) :
    legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact legal.2

theorem canonicalAppend_completeMarkedPairOrigins_of_nonzero {D : Trial} {k : ℕ}
    {H : HistoryTree k} (source : AddressedSource D H) (geometry : CanonicalAppendGeometry source)
    (u : WithinMove H.vertices k) (pay : u.coefficient D H.skeleton ≠ 0)
    (complete : CompleteMarkedPairOrigins H) : CompleteMarkedPairOrigins (u.apply source).after := by
  have legal := legal_of_moveWeight_ne H u pay
  cases u with
  | oldPair i j distinct =>
    let B := source.oldPair i j distinct
    obtain ⟨first,second,_,marks⟩ := geometry.1 i j distinct
    apply complete_of_afterPairs B complete marks
    · intro a ne
      rw [first] at ne ⊢
      exact oldOld_testedMark B complete marks a i ne
    · intro a ne
      rw [second] at ne ⊢
      exact oldOld_testedMark B complete marks a j ne
    · rw [first,second]
      exact oldOld_testedMark B complete marks i j (B.keep.spin_injective.ne distinct)
  | oldFresh i b =>
    let B := source.oldFresh i b
    have payB : addressCoefficient D H.skeleton b ≠ 0 :=
      fun z => pay (by simp [WithinMove.coefficient,z])
    obtain ⟨v,located,first,fresh,_,marks⟩ := geometry.2.1 i b legal
    have named := attachment_marked B complete b payB located marks H.nextMark (fun _ h => h)
    have mixed (j : Fin k) := oldFresh_testedMark B complete marks j B.second
      (choice_is_legalAddress b legal) located named fresh
    apply complete_of_afterPairs B complete marks
    · intro a ne
      rw [first] at ne ⊢
      exact oldOld_testedMark B complete marks a i ne
    · exact fun j _ => mixed j
    · rw [first]
      exact mixed i
  | separate b c =>
    let B := source.separate b c
    have payB : addressCoefficient D H.skeleton b ≠ 0 :=
      fun z => pay (by simp [WithinMove.coefficient,z])
    have payC : addressCoefficient D H.skeleton c ≠ 0 :=
      fun z => pay (by simp [WithinMove.coefficient,z])
    have legalB := choice_is_legalAddress b legal.1
    have legalC := choice_is_legalAddress c legal.2
    obtain ⟨x,y,locX,locY,f₁,f₂,different,_,marks⟩ := geometry.2.2.1 b c legal.1 legal.2
    have namedX := attachment_marked B complete b payB locX marks H.nextMark
      (fun _ h => List.mem_append.mpr (Or.inl h))
    have namedY := attachment_marked B complete c payC locY marks (H.nextMark+1)
      (fun _ h => List.mem_append.mpr (Or.inr h))
    exact complete_of_afterPairs B complete marks
      (fun i _ => oldFresh_testedMark B complete marks i B.first legalB locX namedX f₁)
      (fun i _ => oldFresh_testedMark B complete marks i B.second legalC locY namedY f₂)
      (twoFresh_separateTestedMark B complete marks legalB legalC locX locY f₁ f₂ different namedX namedY)
  | same b =>
    let B := source.same b
    have payB : addressCoefficient D H.skeleton b ≠ 0 :=
      fun z => pay (by simp [WithinMove.coefficient,z])
    have legalB := choice_is_legalAddress b legal
    obtain ⟨x,locX,f₁,f₂,different,_,marks⟩ := geometry.2.2.2.1 b legal
    have namedX := attachment_marked B complete b payB locX marks H.nextMark (fun _ h => h)
    exact complete_of_afterPairs B complete marks
      (fun i _ => oldFresh_testedMark B complete marks i B.first legalB locX namedX f₁)
      (fun i _ => oldFresh_testedMark B complete marks i B.second legalB locX namedX f₂)
      (twoFresh_sameTestedMark B f₁ f₂ different namedX)
  | branch b w =>
    let B := source.branch b w
    have payB : addressCoefficient D H.skeleton b ≠ 0 :=
      fun z => pay (by simp [WithinMove.coefficient,z])
    have legalB := choice_is_legalAddress b legal.1
    obtain ⟨x,z,locX,outside,_,_,parent,f₁,f₂,different,_,marks⟩ :=
      geometry.2.2.2.2.1 b w legal.1 legal.2.1 legal.2.2
    have namedX := attachment_marked B complete b payB locX marks H.nextMark
      (fun _ h => List.mem_append.mpr (Or.inl h))
    let futureMark : HistoryMark B.after.vertices := ⟨H.nextMark+1,some w,z⟩
    have namedZ := extra_markedAt B marks futureMark (List.mem_append.mpr (Or.inr (by simp [futureMark])))
    exact complete_of_afterPairs B complete marks
      (fun i _ => future_testedMark B complete marks i B.first legalB locX namedX outside parent f₁)
      (fun i _ => future_testedMark B complete marks i B.second legalB locX namedX outside parent f₂)
      (twoFresh_sameTestedMark B f₁ f₂ different namedZ)

end SKUpper.Route
