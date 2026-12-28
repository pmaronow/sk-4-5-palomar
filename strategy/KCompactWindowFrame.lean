module
public import KCompactWindow
public import KSpineRetainedSupport

@[expose] public section

open Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.mem_windowForks (J : Set ClockLevel) (q : ClockLevel) (T : CompactTree X) :
      q ∈ T.windowForks J ↔ q ∈ J ∧ q ∈ T.forkNodes := by
    cases T with
    | leaf A => simp [CompactTree.windowForks,CompactTree.forkNodes]
    | fork r cs =>
      by_cases h : r ∈ J
      · simp only [CompactTree.windowForks,CompactTree.forkNodes,h,ite_true,Multiset.mem_cons,
          Finset.mem_insert,CompactForest.mem_windowForks J q cs]
        exact ⟨fun e => e.elim (fun e' => ⟨e' ▸ h,Or.inl e'⟩) (fun e' => ⟨e'.1,Or.inr e'.2⟩),
          fun e => e.2.elim Or.inl (fun e' => Or.inr ⟨e.1,e'⟩)⟩
      · simp only [CompactTree.windowForks,CompactTree.forkNodes,h,ite_false,Finset.mem_insert,
          CompactForest.mem_windowForks J q cs]
        exact ⟨fun e => ⟨e.1,Or.inr e.2⟩,
          fun e => ⟨e.1,e.2.resolve_left (fun he => h (he ▸ e.1))⟩⟩
  termination_by structural T

  theorem CompactForest.mem_windowForks (J : Set ClockLevel) (q : ClockLevel) (cs : CompactForest X) :
      q ∈ cs.windowForks J ↔ q ∈ J ∧ q ∈ CompactTree.forestForkNodes cs := by
    cases cs with
    | nil => simp [CompactForest.windowForks,CompactTree.forestForkNodes]
    | cons T ts =>
      simp only [CompactForest.windowForks,CompactTree.forestForkNodes,Multiset.mem_add,Finset.mem_union,
        CompactTree.mem_windowForks J q T,CompactForest.mem_windowForks J q ts]
      tauto
  termination_by structural cs
end

theorem CompactForest.windowForks_append (J : Set ClockLevel) (L R : CompactForest X) :
    (L.append R).windowForks J = L.windowForks J+R.windowForks J := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp only [CompactForest.append,CompactForest.windowForks,zero_add]
  | cons T ts _ ih => simp only [CompactForest.append,CompactForest.windowForks,ih,add_assoc]

def Spine.avoidsWindow (J : Set ClockLevel) : Spine X → Prop
  | .hole => True
  | .fork q L S R => q ∉ J ∧ L.windowForks J = 0 ∧ S.avoidsWindow J ∧ R.windowForks J = 0

mutual
  theorem CompactTree.windowFork_unique_spine (J : Set ClockLevel) (q : ClockLevel) (T : CompactTree X)
      (h : T.windowForks J = q ::ₘ 0) :
      ∃ (S : Spine X) (cs : CompactForest X), T = S.plug (.fork q cs) ∧ S.avoidsWindow J ∧ cs.windowForks J = 0 := by
    cases T with
    | leaf A => simp [CompactTree.windowForks] at h
    | fork p cs =>
      by_cases hp : p ∈ J
      · simp only [CompactTree.windowForks,hp,ite_true] at h
        have hc := congrArg Multiset.card h
        simp only [Multiset.card_cons,Multiset.card_zero] at hc
        have h0 : cs.windowForks J = 0 := Multiset.card_eq_zero.mp (Nat.add_right_cancel hc)
        have he : p = q := by
          have hm : p ∈ q ::ₘ (0 : Multiset ClockLevel) := h ▸ Multiset.mem_cons_self _ _
          simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false] using hm
        exact ⟨.hole,cs,by simp only [Spine.plug,he],trivial,h0⟩
      · simp only [CompactTree.windowForks,hp,ite_false] at h
        obtain ⟨L,S,R,ds,he,hl,hS,hr,hd⟩ := CompactForest.windowFork_unique_spine J q cs h
        exact ⟨.fork p L S R,ds,by rw [Spine.plug,he],⟨hp,hl,hS,hr⟩,hd⟩
  termination_by structural T

  theorem CompactForest.windowFork_unique_spine (J : Set ClockLevel) (q : ClockLevel) (cs : CompactForest X)
      (h : cs.windowForks J = q ::ₘ 0) :
      ∃ (L : CompactForest X) (S : Spine X) (R ds : CompactForest X),
        cs = L.append (.cons (S.plug (.fork q ds)) R) ∧
        L.windowForks J = 0 ∧ S.avoidsWindow J ∧ R.windowForks J = 0 ∧ ds.windowForks J = 0 := by
    cases cs with
    | nil => simp [CompactForest.windowForks] at h
    | cons T ts =>
      by_cases ht : T.windowForks J = 0
      · have hs : ts.windowForks J = q ::ₘ 0 := by simpa only [CompactForest.windowForks,ht,zero_add] using h
        obtain ⟨L,S,R,ds,he,hl,hS,hr,hd⟩ := CompactForest.windowFork_unique_spine J q ts hs
        exact ⟨.cons T L,S,R,ds,by simp only [CompactForest.append,he],
          by simp only [CompactForest.windowForks,ht,hl,zero_add],hS,hr,hd⟩
      · have hc := congrArg Multiset.card h
        simp only [CompactForest.windowForks,Multiset.card_add,Multiset.card_cons,Multiset.card_zero,zero_add] at hc
        have hp : 0 < (T.windowForks J).card := Nat.pos_of_ne_zero (fun h => ht (Multiset.card_eq_zero.mp h))
        have h0 : ts.windowForks J = 0 := Multiset.card_eq_zero.mp (by omega)
        have hT : T.windowForks J = q ::ₘ 0 := by simpa only [CompactForest.windowForks,h0,add_zero] using h
        obtain ⟨S,ds,he,hS,hd⟩ := CompactTree.windowFork_unique_spine J q T hT
        exact ⟨.nil,S,ts,ds,by simp only [CompactForest.append,he],rfl,hS,h0,hd⟩
  termination_by structural cs
end

theorem Spine.excludesClock_of_avoidsWindow (J : Set ClockLevel) (q : ClockLevel) (hq : q ∈ J)
    (S : Spine X) (hS : S.avoidsWindow J) : S.excludesClock q := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    refine ⟨fun he => hS.1 (he ▸ hq),?_,ih hS.2.2.1,?_⟩
    · intro h
      have he := (CompactForest.mem_windowForks J q L).mpr ⟨hq,h⟩
      simp only [hS.2.1,Multiset.notMem_zero] at he
    · intro h
      have he := (CompactForest.mem_windowForks J q R).mpr ⟨hq,h⟩
      simp only [hS.2.2.2,Multiset.notMem_zero] at he

theorem CompactForest.retime_append (g : ClockLevel → ClockLevel) (L R : CompactForest X) :
    (L.append R).retimeClocks g = (L.retimeClocks g).append (R.retimeClocks g) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp only [CompactForest.append,CompactForest.retimeClocks,ih]

theorem CompactForest.retime_of_window_empty (J : Set ClockLevel) (g : ClockLevel → ClockLevel)
    (hg : ∀ p ∉ J, g p = p) (cs : CompactForest X) (hcs : cs.windowForks J = 0) : cs.retimeClocks g = cs := by
  apply CompactForest.retime_eq_of_fixed
  intro p hp
  apply hg
  intro hpJ
  have h := (CompactForest.mem_windowForks J p cs).mpr ⟨hpJ,hp⟩
  simp only [hcs,Multiset.notMem_zero] at h

theorem Spine.retime_plug_of_avoidsWindow (J : Set ClockLevel) (g : ClockLevel → ClockLevel)
    (hg : ∀ p ∉ J, g p = p) (S : Spine X) (hS : S.avoidsWindow J) (T : CompactTree X) :
    (S.plug T).retimeClocks g = S.plug (T.retimeClocks g) := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [plug,CompactTree.retimeClocks,CompactForest.retime_append,CompactForest.retimeClocks,
      hg p hS.1,CompactForest.retime_of_window_empty J g hg L hS.2.1,
      CompactForest.retime_of_window_empty J g hg R hS.2.2.2,ih hS.2.2.1]

end
end SKSharp.Heat
