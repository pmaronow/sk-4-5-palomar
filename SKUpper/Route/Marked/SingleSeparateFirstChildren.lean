module
public import SKUpper.Route.Marked.SingleSeparateFirstGeometry
public import SKUpper.Route.Marked.SingleSeparateChildLabels
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Mathlib.Data.List.Nodup
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon
open scoped Classical
namespace SKUpper.Route

open TaggedLaterV3
open private children child_unique from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

structure SingleFirstSeparateChildRoster {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1)) where
  C : Fin (v+1) → SingleSeparateChild k
  indices : List (Fin (v+1))
  nodup : indices.Nodup
  indices_mem : ∀ i ∈ indices, i ∈ taggedVertexChildren T q
  off_indices : ∀ i, i ∉ indices → C i = .empty
  occupied : ∀ i ∈ indices, C i ≠ .empty
  fits : ∀ i ∈ taggedVertexChildren T q, (C i).Fits T q i
  attached : ∀ i ∈ taggedVertexChildren T q, ∀ j,
    onAncestry T i (T.terminal j) ↔ j ∈ (C i).labels
  owner : Fin k → {i // i ∈ taggedVertexChildren T q}
  reaches : ∀ j, onAncestry T (owner j).val (T.terminal j)

theorem SingleFirstSeparateChildRoster.off_children {v k : ℕ} {T : MarkedSkeleton v k}
    {q : Fin (v+1)} (R : SingleFirstSeparateChildRoster T q) (i : Fin (v+1))
    (hi : i ∉ taggedVertexChildren T q) : R.C i = .empty :=
  R.off_indices i (fun h => hi (R.indices_mem i h))

private abbrev ChildSlot (v k : ℕ) := Fin (v+1) × SingleSeparateChild k

private def armSlots {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)} {j l : Fin k}
    {r : Level} (A : SingleSeparateArmRoster T q j l r) : List (ChildSlot v k) :=
  if r = T.level q then [(A.oldChild,.one j),(A.freshChild,.one l)] else [(A.oldChild,.two j l)]

private structure SlotsOn {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (E : List (ChildSlot v k)) : Prop where
  nodup : (E.map Prod.fst).Nodup
  valid : ∀ e ∈ E, e.1 ∈ taggedVertexChildren T q ∧ e.2.Fits T q e.1 ∧ e.2 ≠ .empty
  reaches : ∀ e ∈ E, ∀ j ∈ e.2.labels, onAncestry T e.1 (T.terminal j)

private theorem armSlots_on {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)} {j l : Fin k}
    {r : Level} (A : SingleSeparateArmRoster T q j l r) : SlotsOn T q (armSlots A) := by
  by_cases h : r = T.level q
  · rw [armSlots,ite_eq_left h]
    refine ⟨by simp [A.atCut h], ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact ⟨A.old_mem,A.old_descends,by simp⟩
      · exact ⟨A.fresh_mem,A.fresh_descends,by simp⟩
    · intro e he n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl <;> simp only [SingleSeparateChild.labels,List.mem_singleton] at hn
      · exact hn.symm ▸ A.old_descends
      · exact hn.symm ▸ A.fresh_descends
  · rw [armSlots,ite_eq_right h]
    obtain ⟨same,_,fit⟩ := A.strict h
    refine ⟨by simp, ?_, ?_⟩
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      exact ⟨A.old_mem,fit,by simp⟩
    · intro e he n hn
      obtain rfl := List.mem_singleton.mp he
      simp only [SingleSeparateChild.labels,List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl
      · exact A.old_descends
      · exact same.symm ▸ A.fresh_descends

private theorem armSlots_cover {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)} {j l : Fin k}
    {r : Level} (A : SingleSeparateArmRoster T q j l r) :
    (∃ e ∈ armSlots A, j ∈ e.2.labels) ∧ (∃ e ∈ armSlots A, l ∈ e.2.labels) := by
  by_cases h : r = T.level q
  · rw [armSlots,ite_eq_left h]
    exact ⟨⟨(A.oldChild,.one j),by simp,by simp [SingleSeparateChild.labels]⟩,
      ⟨(A.freshChild,.one l),by simp,by simp [SingleSeparateChild.labels]⟩⟩
  · rw [armSlots,ite_eq_right h]
    exact ⟨⟨(A.oldChild,.two j l),by simp,by simp [SingleSeparateChild.labels]⟩,
      ⟨(A.oldChild,.two j l),by simp,by simp [SingleSeparateChild.labels]⟩⟩

private theorem armSlots_sites {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)} {j l : Fin k}
    {r : Level} (A : SingleSeparateArmRoster T q j l r) {i : Fin (v+1)}
    (hi : i ∈ (armSlots A).map Prod.fst) : i = A.oldChild ∨ i = A.freshChild := by
  by_cases h : r = T.level q
  · simpa only [armSlots,ite_eq_left h,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] using hi
  · exact Or.inl (by simpa [armSlots,h] using hi)

private theorem SlotsOn.append {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)}
    {A B : List (ChildSlot v k)} (a : SlotsOn T q A) (b : SlotsOn T q B)
    (disjoint : ∀ i ∈ A.map Prod.fst, i ∉ B.map Prod.fst) : SlotsOn T q (A ++ B) := by
  refine ⟨?_,?_,?_⟩
  · rw [List.map_append]
    exact List.nodup_append'.mpr ⟨a.nodup,b.nodup,disjoint⟩
  · intro e he
    exact (List.mem_append.mp he).elim (a.valid e) (b.valid e)
  · intro e he j hj
    exact (List.mem_append.mp he).elim (fun ha => a.reaches e ha j hj) (fun hb => b.reaches e hb j hj)

private theorem slots_site_injective {v k : ℕ} {E : List (ChildSlot v k)}
    (h : (E.map Prod.fst).Nodup) {e f : ChildSlot v k}
    (he : e ∈ E) (hf : f ∈ E) (eq : e.1 = f.1) : e = f := by
  induction E with
  | nil => exact (List.not_mem_nil he).elim
  | cons g E ih =>
    have hh := List.nodup_cons.mp h
    rcases List.mem_cons.mp he with he' | he' <;> rcases List.mem_cons.mp hf with hf' | hf'
    · exact he'.trans hf'.symm
    · exact (hh.1 (List.mem_map.mpr ⟨f,hf',eq.symm.trans (congrArg Prod.fst he')⟩)).elim
    · exact (hh.1 (List.mem_map.mpr ⟨e,he',eq.trans (congrArg Prod.fst hf')⟩)).elim
    · exact ih hh.2 he' hf'

private def slotAssignment {v k : ℕ} (E : List (ChildSlot v k)) (i : Fin (v+1)) :
    SingleSeparateChild k :=
  if h : ∃ e ∈ E, e.1 = i then h.choose.2 else .empty

private theorem slotAssignment_at {v k : ℕ} {E : List (ChildSlot v k)}
    (hd : (E.map Prod.fst).Nodup) {e : ChildSlot v k} (he : e ∈ E) :
    slotAssignment E e.1 = e.2 := by
  have h : ∃ f ∈ E, f.1 = e.1 := ⟨e,he,rfl⟩
  rw [slotAssignment,dite_eq_left h]
  exact congrArg Prod.snd (slots_site_injective hd h.choose_spec.1 he h.choose_spec.2)

private def SlotsOn.toRoster {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)}
    {E : List (ChildSlot v k)} (h : SlotsOn T q E)
    (covers : ∀ j : Fin k, ∃ e ∈ E, j ∈ e.2.labels) :
    SingleFirstSeparateChildRoster T q where
  C := slotAssignment E
  indices := E.map Prod.fst
  nodup := h.nodup
  indices_mem := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (h.valid e he).1
  off_indices := by
    intro i hi
    exact dite_eq_right (fun ⟨e,he,eq⟩ => hi (List.mem_map.mpr ⟨e,he,eq⟩))
  occupied := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    rw [slotAssignment_at h.nodup he]
    exact (h.valid e he).2.2
  fits := by
    intro i hi
    by_cases found : ∃ e ∈ E, e.1 = i
    · rw [← found.choose_spec.2,slotAssignment_at h.nodup found.choose_spec.1]
      exact (h.valid found.choose found.choose_spec.1).2.1
    · rw [slotAssignment,dite_eq_right found]
      trivial
  attached := by
    intro i hi j
    constructor
    · intro hj
      obtain ⟨e,he,hj'⟩ := covers j
      have h₁ : i ∈ children T q := hi
      have h₂ : e.1 ∈ children T q := (h.valid e he).1
      have eq := child_unique T h₁ h₂ hj (h.reaches e he j hj')
      rw [eq,slotAssignment_at h.nodup he]
      exact hj'
    · intro hj
      by_cases found : ∃ e ∈ E, e.1 = i
      · rw [← found.choose_spec.2,slotAssignment_at h.nodup found.choose_spec.1] at hj
        exact found.choose_spec.2 ▸ h.reaches found.choose found.choose_spec.1 j hj
      · rw [slotAssignment,dite_eq_right found,SingleSeparateChild.labels] at hj
        exact (List.not_mem_nil hj).elim
  owner := fun j => ⟨(covers j).choose.1,(h.valid _ (covers j).choose_spec.1).1⟩
  reaches := fun j => h.reaches _ (covers j).choose_spec.1 j (covers j).choose_spec.2

private theorem slots_nativeJets {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)} {j l : Fin k}
    {r : Level} (A : SingleSeparateArmRoster T q j l r) (D : Trial) (x : ℝ) :
    let a := varianceMap D (T.level q)
    let m := childJetAt (scalarColumnGradient D a) x
    let z := childJetAt (tiedFourPairContinuation D a (varianceMap D r)) x
    (armSlots A).map (fun e => childJetAt (e.2.value D T q e.1) x) =
      if r = T.level q then [m,m] else [z] := by
  intro a m z
  by_cases h : r = T.level q
  · simp only [armSlots,ite_eq_left h,List.map_cons,List.map_nil]
    rfl
  · simp only [armSlots,ite_eq_right h,List.map_cons,List.map_nil]
    change [childJetAt (tiedFourPairContinuation D a (varianceMap D (T.level A.oldChild))) x] = [z]
    rw [(A.strict h).2.1]

private theorem slots_nativeJets_at {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)} {j l : Fin k}
    {r : Level} (A : SingleSeparateArmRoster T q j l r) (D : Trial) (x : ℝ)
    (p : Level) (root : T.level q = p) (cut : Prop) [Decidable cut]
    (read : r = T.level q ↔ cut) :
    let a := varianceMap D p
    let m := childJetAt (scalarColumnGradient D a) x
    let z := childJetAt (tiedFourPairContinuation D a (varianceMap D r)) x
    (armSlots A).map (fun e => childJetAt (e.2.value D T q e.1) x) =
      if cut then [m,m] else [z] := by
  intro a m z
  have h := slots_nativeJets A D x
  dsimp only at h
  have clock : varianceMap D (T.level q) = varianceMap D p := congrArg (varianceMap D) root
  by_cases hc : cut
  · rw [ite_eq_left hc]
    rw [ite_eq_left (read.mpr hc),clock] at h
    exact h
  · rw [ite_eq_right hc]
    rw [ite_eq_right (fun e => hc (read.mp e)),clock] at h
    exact h

private theorem numbered_slots {v k : ℕ} {T : MarkedSkeleton v k} {q : Fin (v+1)}
    {E : List (ChildSlot v k)} (h : SlotsOn T q E) (D : Trial) (x : ℝ) :
    (E.map Prod.fst).map (fun i => childJetAt ((slotAssignment E i).value D T q i) x) =
    E.map (fun e => childJetAt (e.2.value D T q e.1) x) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  change childJetAt ((slotAssignment E e.1).value D T q e.1) x = _
  rw [slotAssignment_at h.nodup he]

private theorem ordered_slots (s t : SingleForkFirstLocation) (paid : s.pays t)
    (m b c : ℝ × ℝ) :
    let ls := if s = .cut then [m,m] else [b]
    let rs := if t = .cut then [m,m] else [c]
    (if s = .cut ∧ t ≠ .cut then rs ++ ls else ls ++ rs) = s.jets t m b c := by
  cases s <;> cases t <;> simp_all [SingleForkFirstLocation.pays,SingleForkFirstLocation.jets]

theorem singleFirstSeparateChildRoster {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c)
    (bt : (choiceAddress D A.val.base.skeleton b).2 < (1 : Level))
    (ct : (choiceAddress D A.val.base.skeleton c).2 < (1 : Level))
    (paid : (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)) :
    let U := A.val.first.separate b c
    let T := U.after.skeleton
    let q := U.keep.vertex (singleTaggedVertex A)
    let s := singleForkFirstLocation A b
    let t := singleForkFirstLocation A c
    let rb := (choiceAddress D A.val.base.skeleton b).2
    let rc := (choiceAddress D A.val.base.skeleton c).2
    let a := varianceMap D p
    T.level q = p ∧ (p ≤ rb ∧ p ≤ rc) ∧
    ∃ R : SingleFirstSeparateChildRoster T q,
      ∀ x, R.indices.map (fun i => childJetAt ((R.C i).value D T q i) x) =
        s.jets t (childJetAt (scalarColumnGradient D a) x)
          (childJetAt (tiedFourPairContinuation D a (varianceMap D rb)) x)
          (childJetAt (tiedFourPairContinuation D a (varianceMap D rc)) x) := by
  intro U T q s t rb rc a
  obtain ⟨lev,hbCut,hcCut,i,j,ne,L,R,hOO,hOF,hFO,hFF⟩ :=
    singleSeparateFirstArms A hp b c hb hc bt ct paid
  let left := armSlots L
  let right := armSlots R
  have hl : SlotsOn T q left := armSlots_on L
  have hr : SlotsOn T q right := armSlots_on R
  have disj (r : Fin (U.after.vertices+1)) (ha : r ∈ left.map Prod.fst) (hb : r ∈ right.map Prod.fst) : False := by
    rcases armSlots_sites L ha with aL | aL <;> rcases armSlots_sites R hb with aR | aR
    · exact hOO (aL.symm.trans aR)
    · exact hOF (aL.symm.trans aR)
    · exact hFO (aL.symm.trans aR)
    · exact hFF (aL.symm.trans aR)
  let flip := s = .cut ∧ t ≠ .cut
  let slots := if flip then right ++ left else left ++ right
  have hSlots : SlotsOn T q slots := by
    by_cases ff : flip
    · rw [show slots = right ++ left by simp [slots,ff]]
      exact hr.append hl (fun r hR hL => disj r hL hR)
    · rw [show slots = left ++ right by simp [slots,ff]]
      exact hl.append hr disj
  have mem (e : ChildSlot U.after.vertices U.arity) (h : e ∈ left ∨ e ∈ right) : e ∈ slots := by
    by_cases flag : flip
    · rw [show slots = right ++ left by simp [slots,flag]]
      exact List.mem_append.mpr h.symm
    · rw [show slots = left ++ right by simp [slots,flag]]
      exact List.mem_append.mpr h
  have cover (f : Fin U.arity) : ∃ e ∈ slots, f ∈ e.2.labels := by
    obtain ⟨lOld,lFresh⟩ := armSlots_cover L
    obtain ⟨rOld,rFresh⟩ := armSlots_cover R
    have oldTwo (k : Fin 2) : k = i ∨ k = j := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases U.exhaustive f with ⟨k,rfl⟩ | rfl | rfl
    · rcases oldTwo k with rfl | rfl
      · obtain ⟨e,he,hh⟩ := lOld
        exact ⟨e,mem e (Or.inl he),hh⟩
      · obtain ⟨e,he,hh⟩ := rOld
        exact ⟨e,mem e (Or.inr he),hh⟩
    · obtain ⟨e,he,hh⟩ := lFresh
      exact ⟨e,mem e (Or.inl he),hh⟩
    · obtain ⟨e,he,hh⟩ := rFresh
      exact ⟨e,mem e (Or.inr he),hh⟩
  have bCut : (rb = T.level q) ↔ s = .cut :=
    ⟨fun h => hbCut.mp (h.trans lev),fun h => (hbCut.mpr h).trans lev.symm⟩
  have cCut : (rc = T.level q) ↔ t = .cut :=
    ⟨fun h => hcCut.mp (h.trans lev),fun h => (hcCut.mpr h).trans lev.symm⟩
  have below (f : Fin U.arity) (g : Fin U.arity) (r : Level)
      (rs : SingleSeparateArmRoster T q f g r) : p ≤ r := by
    by_cases h : r = T.level q
    · rw [h,lev]
    · obtain ⟨ne,par⟩ := (Finset.mem_filter.mp rs.old_mem).2
      have up : T.level (T.parent rs.oldChild) ≤ T.level rs.oldChild :=
        (T.parentEarlier rs.oldChild ne).2.le
      have hq : T.level (T.parent rs.oldChild) = p := (congrArg T.level par).trans lev
      exact (hq.symm.trans_le up).trans_eq (rs.strict h).2.1
  refine ⟨lev,⟨below _ _ rb L,below _ _ rc R⟩,hSlots.toRoster cover,?_⟩
  intro x
  change (slots.map Prod.fst).map (fun i => childJetAt ((slotAssignment slots i).value D T q i) x) = _
  rw [numbered_slots hSlots D x]
  let f (e : ChildSlot U.after.vertices U.arity) := childJetAt (e.2.value D T q e.1) x
  have lM := slots_nativeJets_at L D x p lev (s = .cut) bCut
  have rM := slots_nativeJets_at R D x p lev (t = .cut) cCut
  dsimp only at lM rM
  change slots.map f = _
  have jE := ordered_slots s t paid (childJetAt (scalarColumnGradient D a) x)
    (childJetAt (tiedFourPairContinuation D a (varianceMap D rb)) x)
    (childJetAt (tiedFourPairContinuation D a (varianceMap D rc)) x)
  dsimp only at jE
  by_cases flag : flip
  · rw [show slots = right ++ left by simp [slots,flag], List.map_append]
    rw [show right.map f = _ from rM,show left.map f = _ from lM]
    rw [ite_eq_left (show s = .cut ∧ t ≠ .cut from flag)] at jE
    exact jE
  · rw [show slots = left ++ right by simp [slots,flag], List.map_append]
    rw [show left.map f = _ from lM,show right.map f = _ from rM]
    rw [ite_eq_right (show ¬(s = .cut ∧ t ≠ .cut) from flag)] at jE
    exact jE

end SKUpper.Route
