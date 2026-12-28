module
public import SKUpper.Definitions.Tree
public import SKUpper.Marked.GenealogySourceSections
import SKUpper.Marked.GenealogySourceAssembly
import SKUpper.Marked.GenealogyRanks
import SKUpper.Marked.ScheduledRecords
import all SKUpper.Marked.GenealogyIndependent
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.Marked.GenealogyHistoryAppend
import all SKUpper.Marked.GenealogyRankMarks
import all SKUpper.Marked.GenealogyAppendPoints
import all SKUpper.Marked.GenealogyContraction
import all SKUpper.MarkedAdapters.SourceJetAssemblyV2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.DeriveCountable

noncomputable section

section
namespace SKUpper.Subdivision
open FourPapersCommon

def splitSchedule (level : ℕ → Level) (n : ℕ) (q : Level) (j : ℕ) : Level :=
  if j ≤ n then level j else if j = n+1 then q else level (j-1)

theorem splitSchedule_low (level : ℕ → Level) {n j : ℕ} (q : Level) (h : j ≤ n) :
    splitSchedule level n q j = level j := by simp only [splitSchedule,ite_eq_left h]

theorem splitSchedule_mid (level : ℕ → Level) (n : ℕ) (q : Level) :
    splitSchedule level n q (n+1) = q := by simp [splitSchedule]

theorem splitSchedule_high (level : ℕ → Level) {n j : ℕ} (q : Level) (h : n < j) :
    splitSchedule level n q (j+1) = level j := by
  simp only [splitSchedule,ite_eq_right (by omega : ¬j+1 ≤ n),ite_eq_right (by omega : j+1 ≠ n+1),
    Nat.add_sub_cancel]

theorem splitSchedule_antitone {level : ℕ → Level} (h : Antitone level) {n : ℕ} {q : Level}
    (lo : level (n+1) ≤ q) (hi : q ≤ level n) : Antitone (splitSchedule level n q) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [splitSchedule_low _ _ (by omega),splitSchedule_low _ _ hj.le]
    exact h (Nat.le_succ _)
  · rw [splitSchedule_mid,splitSchedule_low _ _ le_rfl]
    exact hi
  · rw [splitSchedule_high _ _ hj]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | h'
    · rw [splitSchedule_mid]
      exact lo
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [splitSchedule_high _ _ (by omega)]
      exact h (Nat.le_succ _)

theorem exists_cut {d : ℕ} (level : ℕ → Level) {q : Level} (zer : q ≤ level 0) (endpt : level d < q) :
    ∃ n : Fin d, level (n.val+1) < q ∧ q ≤ level n.val := by
  classical
  have existsHit : ∃ m, level m < q := ⟨d,endpt⟩
  let hit : ℕ := Nat.find existsHit
  have hl : level hit < q := Nat.find_spec existsHit
  have hpos : hit ≠ 0 := fun e => (not_lt_of_ge zer) (e ▸ hl)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hmin : hit ≤ d := Nat.find_min' existsHit endpt
  refine ⟨⟨n,by omega⟩,hn ▸ hl,?_⟩
  apply le_of_not_gt
  exact Nat.find_min existsHit (show n < hit by omega)

def splitTree {d : ℕ} (T : FiniteTerminalGenealogy d) : Fin d → FiniteTerminalGenealogy (d+1) :=
  match T with
  | .leaf => fun n => n.elim0
  | .fork U V => fun n => .fork (splitTree U n) (splitTree V n)
  | @FiniteTerminalGenealogy.advance d U => fun n =>
    if h : n.val < d then .advance (splitTree U ⟨n.val,h⟩) else .advance (.advance U)
termination_by structural T

def spinEquiv {d : ℕ} (T : FiniteTerminalGenealogy d) : (n : Fin d) →
    SpinAddress T ≃ SpinAddress (splitTree T n) :=
  match T with
  | .leaf => fun n => n.elim0
  | .fork U V => fun n => Equiv.sumCongr (spinEquiv U n) (spinEquiv V n)
  | @FiniteTerminalGenealogy.advance d U => fun n => by
    unfold splitTree
    split
    next h => exact spinEquiv U ⟨n.val,h⟩
    next _ => exact Equiv.refl _
termination_by structural T

def original {k : ℕ} (G : OriginalTree k) (n : Fin G.depth) (q : Level)
    (lo : G.level (n.val+1) ≤ q) (hi : q ≤ G.level n.val) : OriginalTree k where
  depth := G.depth + 1
  tree := splitTree G.tree n
  level := splitSchedule G.level n.val q
  schedule := ⟨splitSchedule_antitone G.schedule.1 lo hi,
    (splitSchedule_low _ _ (Nat.zero_le _)).trans G.schedule.2.1,
    (splitSchedule_high _ _ n.isLt).trans G.schedule.2.2⟩
  labels := G.labels.trans (spinEquiv G.tree n)

end SKUpper.Subdivision
end

section
namespace SKUpper
namespace Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)

abbrev pivot := i.castSucc
abbrev keep := (pivot i).succAbove

def level : Fin (v+2) → Level := (pivot i).insertNth q T.level

def parent : Fin (v+2) → Fin (v+2) :=
  (pivot i).insertNth (keep i (T.parent i)) (fun j => if j = i then pivot i else keep i (T.parent j))

@[simp] theorem level_pivot : level T i q (pivot i) = q := Fin.insertNth_apply_same _ _ _
@[simp] theorem level_keep (j) : level T i q (keep i j) = T.level j := Fin.insertNth_apply_succAbove _ _ _ _
@[simp] theorem parent_pivot : parent T i (pivot i) = keep i (T.parent i) := Fin.insertNth_apply_same _ _ _
@[simp] theorem parent_keep (j) : parent T i (keep i j) = if j = i then pivot i else keep i (T.parent j) :=
  Fin.insertNth_apply_succAbove _ _ _ _

theorem keep_zero (hi : i ≠ 0) : keep i 0 = 0 := by
  apply Fin.succAbove_of_castSucc_lt
  exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.pos_iff_ne_zero.mpr hi)

theorem child_ne_root (lo : T.level (T.parent i) < q) (hi : q < T.level i) : i ≠ 0 := by
  rintro rfl
  rw [T.rootParent] at lo
  exact (lt_asymm lo) hi

theorem keep_nonzero (hi : i ≠ 0) {j : Fin (v+1)} (hj : j ≠ 0) : keep i j ≠ 0 :=
  fun h => hj (Fin.succAbove_right_injective (h.trans (keep_zero i hi).symm))

theorem pivot_nonzero (hi : i ≠ 0) : pivot i ≠ 0 := fun h => hi (Fin.ext (congrArg (fun a : Fin (v+2) => a.val) h))

def skeleton (lo : T.level (T.parent i) < q) (hi : q < T.level i) : MarkedSkeleton (v+1) k where
  level := level T i q
  parent := parent T i
  terminal := keep i ∘ T.terminal
  rootLevel := by
    rw [← keep_zero i (child_ne_root T i q lo hi), level_keep, T.rootLevel]
  rootParent := by
    have hn := child_ne_root T i q lo hi
    calc
      parent T i 0 = parent T i (keep i 0) := congrArg _ (keep_zero i hn).symm
      _ = keep i 0 := by rw [parent_keep,ite_eq_right hn.symm,T.rootParent]
      _ = 0 := keep_zero i hn
  parentEarlier := by
    intro j hj
    rcases eq_or_ne j (pivot i) with rfl | hne
    · have hpi := (T.parentEarlier i (child_ne_root T i q lo hi)).1
      have hcast := Fin.castSucc_lt_castSucc_iff.mpr hpi
      rw [parent_pivot, level_keep, level_pivot]
      exact ⟨by change (pivot i).succAbove (T.parent i) < pivot i
                rw [Fin.succAbove_of_castSucc_lt _ _ hcast]
                exact hcast,lo⟩
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hne
      have ha : a ≠ 0 := fun h => hj (h ▸ keep_zero i (child_ne_root T i q lo hi))
      rw [parent_keep,level_keep]
      by_cases h : a = i
      · subst a
        rw [ite_eq_left rfl,level_pivot]
        exact ⟨by rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
                  exact Fin.castSucc_lt_succ,hi⟩
      · rw [ite_eq_right h,level_keep]
        exact ⟨Fin.strictMono_succAbove _ (T.parentEarlier _ ha).1,(T.parentEarlier _ ha).2⟩
  ends := fun a => (level_keep T i q _).trans (T.ends a)
  continues := by
    intro j hj
    rcases eq_or_ne j (pivot i) with rfl | hne
    · exact ⟨keep i i,keep_nonzero i (child_ne_root T i q lo hi) (child_ne_root T i q lo hi),
        by rw [parent_keep,ite_eq_left rfl]⟩
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hne
      rw [level_keep] at hj
      obtain ⟨b,hb,hp⟩ := T.continues a hj
      by_cases e : b = i
      · subst b
        exact ⟨pivot i,pivot_nonzero i (child_ne_root T i q lo hi),by rw [parent_pivot,hp]⟩
      · exact ⟨keep i b,keep_nonzero i (child_ne_root T i q lo hi) hb,by rw [parent_keep,ite_eq_right e,hp]⟩
  occupied := by
    intro j hj
    rcases eq_or_ne j (pivot i) with rfl | hne
    · rw [level_pivot] at hj
      exact ((lt_of_lt_of_le hi (T.level i).property.2).ne hj).elim
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hne
      rw [level_keep] at hj
      obtain ⟨b,hb⟩ := T.occupied a hj
      exact ⟨b,congrArg (keep i) hb⟩

def point (a : TreeAddress v) : TreeAddress (v+1) :=
  (if a.1 = i ∧ a.2 ≤ q then pivot i else keep i a.1, a.2)

end Subdivision
end SKUpper
end

section
namespace SKUpper.Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)

theorem point_time (a : TreeAddress v) : (point i q a).2 = a.2 := rfl

theorem point_pivot : point i q (i,q) = (pivot i,q) := by simp [point]
include hi in
theorem point_vertex (j : Fin (v+1)) : point i q (j,T.level j) = (keep i j,T.level j) := by
  by_cases he : j = i
  · subst j
    simp [point,not_le.mpr hi]
  · simp [point,he]

theorem point_injective : Function.Injective (point i q) := by
  rintro ⟨a,r⟩ ⟨b,s⟩ e
  have hr := congrArg Prod.snd e
  change r = s at hr
  subst s
  have hf := congrArg Prod.fst e
  change (if a = i ∧ r ≤ q then pivot i else keep i a) = (if b = i ∧ r ≤ q then pivot i else keep i b) at hf
  by_cases ha : a = i ∧ r ≤ q <;> by_cases hb : b = i ∧ r ≤ q
  · exact Prod.ext (ha.1.trans hb.1.symm) rfl
  · exact (Fin.ne_succAbove (pivot i) b (by rw [ite_eq_left ha,ite_eq_right hb] at hf; exact hf)).elim
  · exact (Fin.succAbove_ne (pivot i) a (by rw [ite_eq_right ha,ite_eq_left hb] at hf; exact hf)).elim
  · exact Prod.ext (Fin.succAbove_right_injective (by simpa only [ha,hb,ite_true,ite_false] using hf)) rfl

theorem point_legal {a : TreeAddress v} (ha : legalAddress T a) : legalAddress (skeleton T i q lo hi) (point i q a) := by
  obtain ⟨j,r⟩ := a
  change r = T.level j ∨ T.level (T.parent j) < r ∧ r < T.level j at ha
  by_cases h : j = i
  · subst j
    by_cases hr : r ≤ q
    · have hlow : T.level (T.parent i) < r := by
        rcases ha with h | h
        · exact ((not_le.mpr hi) (h ▸ hr)).elim
        · exact h.1
      change _ = _ ∨ _ < _ ∧ _ < _
      simp only [point, true_and, hr, ite_true, skeleton,parent_pivot,level_keep,level_pivot]
      exact hr.eq_or_lt.elim Or.inl (fun h => Or.inr ⟨hlow,h⟩)
    · change _ = _ ∨ _ < _ ∧ _ < _
      simp only [point, true_and, hr, ite_false, skeleton,parent_keep,ite_true,level_keep,level_pivot]
      exact ha.elim Or.inl (fun h => Or.inr ⟨lt_of_not_ge hr,h.2⟩)
  · change _ = _ ∨ _ < _ ∧ _ < _
    simpa only [point,h,false_and,ite_false,skeleton,parent_keep,level_keep] using ha

private def childSlot (i : Fin (v+1)) : Fin (v+1) ↪ Fin (v+2) :=
  (pivot i).succAboveEmb.trans (Equiv.swap (keep i i) (pivot i)).toEmbedding

private theorem childSlot_at : childSlot i i = pivot i := Equiv.swap_apply_left _ _
private theorem childSlot_other {j : Fin (v+1)} (h : j ≠ i) : childSlot i j = keep i j :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h (Fin.succAbove_right_injective e)) (Fin.succAbove_ne _ _)

private theorem childSlot_zero (hn : i ≠ 0) : childSlot i 0 = 0 :=
  (childSlot_other i hn.symm).trans (keep_zero i hn)

private theorem childSlot_eq_zero_iff (hn : i ≠ 0) (j : Fin (v+1)) : childSlot i j = 0 ↔ j = 0 :=
  ⟨fun e => (childSlot i).injective (e.trans (childSlot_zero i hn).symm),fun e => e ▸ childSlot_zero i hn⟩

private theorem parent_childSlot (j : Fin (v+1)) : parent T i (childSlot i j) = keep i (T.parent j) := by
  by_cases h : j = i
  · subst j; rw [childSlot_at,parent_pivot]
  · rw [childSlot_other _ h,parent_keep,ite_eq_right h]

private theorem childSlot_exhaust (x : Fin (v+2)) : (∃ j, childSlot i j = x) ∨ x = keep i i := by
  rcases eq_or_ne x (pivot i) with rfl | h
  · exact Or.inl ⟨i,childSlot_at _⟩
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  by_cases hj : j = i
  · exact Or.inr (congrArg (keep i) hj)
  · exact Or.inl ⟨j,childSlot_other _ hj⟩

theorem outgoing_keep (a : Fin (v+1)) : outgoingCount (skeleton T i q lo hi) (keep i a) = outgoingCount T a := by
  classical
  have hn := child_ne_root T i q lo hi
  have sets :
      (Finset.univ.filter (fun j : Fin (v+2) => j ≠ 0 ∧ ((skeleton T i q lo hi)).parent j = keep i a)) =
        (Finset.univ.filter (fun j : Fin (v+1) => j ≠ 0 ∧ T.parent j = a)).map (childSlot i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
    rcases childSlot_exhaust i j with ⟨u,rfl⟩ | rfl
    · change (_ ≠ 0 ∧ parent T i (childSlot i u) = keep i a) ↔ _
      rw [parent_childSlot]
      simp only [ne_eq,childSlot_eq_zero_iff i hn,keep,Fin.succAbove_right_inj,EmbeddingLike.apply_eq_iff_eq]
      constructor
      · exact fun h => ⟨u,h,rfl⟩
      · rintro ⟨_,h,rfl⟩
        exact h
    · change (_ ≠ 0 ∧ parent T i (keep i i) = keep i a) ↔ _
      rw [parent_keep,ite_eq_left rfl]
      constructor
      · exact fun h => (Fin.ne_succAbove _ _ h.2).elim
      · rintro ⟨j,_,e⟩
        by_cases hj : j = i
        · subst j; rw [childSlot_at] at e; exact (Fin.ne_succAbove _ _ e).elim
        · rw [childSlot_other _ hj] at e
          exact (hj (Fin.succAbove_right_injective e)).elim
  have terms : (Finset.univ.filter (fun b : Fin k => ((skeleton T i q lo hi)).terminal b = keep i a)) =
      Finset.univ.filter (fun b : Fin k => T.terminal b = a) := by
    ext b; simp [skeleton,keep]
  unfold outgoingCount
  rw [sets, Finset.card_map,terms]

theorem outgoing_pivot : outgoingCount (skeleton T i q lo hi) (pivot i) = 1 := by
  classical
  have hn := child_ne_root T i q lo hi
  have sets : (Finset.univ.filter (fun j : Fin (v+2) => j ≠ 0 ∧ ((skeleton T i q lo hi)).parent j = pivot i)) = {keep i i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    change (j ≠ 0 ∧ parent T i j = pivot i) ↔ j = keep i i
    rcases eq_or_ne j (pivot i) with rfl | h
    · rw [parent_pivot]
      exact ⟨fun h => (Fin.succAbove_ne _ _ h.2).elim,fun h => (Fin.ne_succAbove _ _ h).elim⟩
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
    rw [parent_keep]
    by_cases hb : b = i
    · subst b
      rw [ite_eq_left rfl]
      exact ⟨fun _ => rfl,fun _ => ⟨keep_nonzero i hn hn,rfl⟩⟩
    · rw [ite_eq_right hb]
      exact ⟨fun h => (Fin.succAbove_ne _ _ h.2).elim,fun h => (hb (Fin.succAbove_right_injective h)).elim⟩
  have terms : (Finset.univ.filter (fun b : Fin k => ((skeleton T i q lo hi)).terminal b = pivot i)) = ∅ := by
    ext b; simp [skeleton,keep,Fin.succAbove_ne]
  simp [outgoingCount,sets,terms]

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
section General
variable {v k : ℕ} (T : MarkedSkeleton v k)

theorem ancestry_of_iterate {j a : Fin (v+1)} {n : ℕ} (h : ascend T j n = a) : onAncestry T a j := by
  by_cases hn : n ≤ v
  · exact ⟨n,hn,h⟩
  have hj := j.isLt
  exact ⟨v,le_rfl,(T.ascend_eq_root j v (by omega)).trans ((T.ascend_eq_root j n (by omega)).symm.trans h)⟩

theorem ancestry_refl (j : Fin (v+1)) : onAncestry T j j := ⟨0,Nat.zero_le _,rfl⟩

theorem ascend_parent (j : Fin (v+1)) (n : ℕ) : ascend T j (n+1) = ascend T (T.parent j) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.parent ih

theorem ancestry_parent (j : Fin (v+1)) : onAncestry T (T.parent j) j :=
  ancestry_of_iterate T (n:=1) rfl

theorem ascend_add (j : Fin (v+1)) (a b : ℕ) : ascend T j (a+b) = ascend T (ascend T j a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T.parent ih

theorem ancestry_trans {a b c : Fin (v+1)} (hab : onAncestry T a b) (hbc : onAncestry T b c) :
    onAncestry T a c := by
  obtain ⟨u,_,hu⟩ := hab
  obtain ⟨w,_,hw⟩ := hbc
  exact ancestry_of_iterate T ((ascend_add T c w u).trans ((congrArg (fun j => ascend T j u) hw).trans hu))

theorem ancestry_parent_of_ne {a j : Fin (v+1)} (h : onAncestry T a j) (ne : a ≠ j) :
    onAncestry T a (T.parent j) := by
  obtain ⟨n,_,hn⟩ := h
  cases n with
  | zero => exact (ne hn.symm).elim
  | succ n =>
    exact ancestry_of_iterate T ((ascend_parent T j n).symm.trans hn)

theorem ancestry_root (j : Fin (v+1)) : onAncestry T 0 j := ancestry_of_iterate T (T.ascend_eq_root j j.val le_rfl)

theorem ancestry_map {w l : ℕ} (J : MarkedSkeleton w l) (f : Fin (v+1) → Fin (w+1))
    (step : ∀ j, onAncestry J (f (T.parent j)) (f j)) {a b} (h : onAncestry T a b) :
    onAncestry J (f a) (f b) := by
  obtain ⟨n,hn,rfl⟩ := h
  clear hn
  induction n with
  | zero => exact ancestry_refl J _
  | succ n ih => exact ancestry_trans J (step _) ih

end General

variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)

private def lower : Fin (v+2) → Fin (v+1) := (pivot i).insertNth (T.parent i) id
private def upper : Fin (v+2) → Fin (v+1) := (pivot i).insertNth i id

private theorem parent_keep_step (j : Fin (v+1)) : onAncestry (skeleton T i q lo hi) (keep i (T.parent j)) (keep i j) := by
  by_cases h : j = i
  · subst j
    have h₁ := ancestry_parent (skeleton T i q lo hi) (pivot i)
    have h₂ := ancestry_parent (skeleton T i q lo hi) (keep i i)
    simp only [skeleton,parent_pivot,parent_keep,ite_true] at h₁ h₂
    exact ancestry_trans (skeleton T i q lo hi) h₁ h₂
  · have e : ((skeleton T i q lo hi)).parent (keep i j) = keep i (T.parent j) := by simp [skeleton,h]
    exact e ▸ ancestry_parent (skeleton T i q lo hi) (keep i j)

theorem ancestry_keep {a b : Fin (v+1)} (h : onAncestry T a b) : onAncestry (skeleton T i q lo hi) (keep i a) (keep i b) :=
  ancestry_map T (skeleton T i q lo hi) (keep i) (parent_keep_step T i q lo hi) h

private theorem lower_step (j : Fin (v+2)) : onAncestry T (lower T i (((skeleton T i q lo hi)).parent j)) (lower T i j) := by
  rcases eq_or_ne j (pivot i) with rfl | hn
  · simpa only [skeleton,parent_pivot,lower,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_refl T (T.parent i)
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
    by_cases h : j = i
    · subst j
      simpa only [skeleton,parent_keep,ite_true,lower,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_parent T i
    · simpa only [skeleton,parent_keep,ite_eq_right h,lower,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_parent T j

private theorem upper_step (j : Fin (v+2)) : onAncestry T (upper i (((skeleton T i q lo hi)).parent j)) (upper i j) := by
  rcases eq_or_ne j (pivot i) with rfl | hn
  · simpa only [skeleton,parent_pivot,upper,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_parent T i
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
    by_cases h : j = i
    · subst j
      simpa only [skeleton,parent_keep,ite_true,upper,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_refl T i
    · simpa only [skeleton,parent_keep,ite_eq_right h,upper,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_parent T j

theorem ancestry_keep_iff {a b : Fin (v+1)} : onAncestry (skeleton T i q lo hi) (keep i a) (keep i b) ↔ onAncestry T a b := by
  refine ⟨fun h => ?_,ancestry_keep T i q lo hi⟩
  simpa only [upper,keep,Fin.insertNth_apply_succAbove,id_eq] using
    ancestry_map (skeleton T i q lo hi) T (upper i) (upper_step T i q lo hi) h

theorem ancestry_pivot_keep_iff {b : Fin (v+1)} : onAncestry (skeleton T i q lo hi) (pivot i) (keep i b) ↔ onAncestry T i b := by
  constructor
  · intro h
    simpa only [upper,keep,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_map (skeleton T i q lo hi) T (upper i) (upper_step T i q lo hi) h
  · intro h
    apply ancestry_trans (skeleton T i q lo hi) _ (ancestry_keep T i q lo hi h)
    simpa only [skeleton,parent_keep,ite_true] using ancestry_parent (skeleton T i q lo hi) (keep i i)

theorem ancestry_keep_pivot_iff {a : Fin (v+1)} : onAncestry (skeleton T i q lo hi) (keep i a) (pivot i) ↔ onAncestry T a (T.parent i) := by
  constructor
  · intro h
    simpa only [lower,keep,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_map (skeleton T i q lo hi) T (lower T i) (lower_step T i q lo hi) h
  · intro h
    apply ancestry_trans (skeleton T i q lo hi) (ancestry_keep T i q lo hi h)
    simpa only [skeleton,parent_pivot] using ancestry_parent (skeleton T i q lo hi) (pivot i)

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)

private theorem point_lo {a : TreeAddress v} (h : a.1 = i ∧ a.2 ≤ q) : point i q a = (pivot i,a.2) := by
  unfold point; rw [ite_eq_left h]
private theorem point_hi {a : TreeAddress v} (h : ¬ (a.1 = i ∧ a.2 ≤ q)) : point i q a = (keep i a.1,a.2) := by
  unfold point; rw [ite_eq_right h]

private theorem anc_keep_point_imp {j : Fin (v+1)} {a : TreeAddress v}
    (h : onAncestry (skeleton T i q lo hi) (keep i j) (point i q a).1) : onAncestry T j a.1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · rw [point,ite_eq_left ha] at h
    rw [ha.1]
    exact ancestry_trans T ((ancestry_keep_pivot_iff T i q lo hi).mp h) (ancestry_parent T i)
  · rw [point,ite_eq_right ha] at h
    exact (ancestry_keep_iff T i q lo hi).mp h

private theorem anc_pivot_point_imp {a : TreeAddress v}
    (h : onAncestry (skeleton T i q lo hi) (pivot i) (point i q a).1) : onAncestry T i a.1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · rw [ha.1]
    exact ancestry_refl T i
  · rw [point,ite_eq_right ha] at h
    exact (ancestry_pivot_keep_iff T i q lo hi).mp h

private theorem anc_keep_point_of_ne {j : Fin (v+1)} {a : TreeAddress v}
    (h : onAncestry T j a.1) (hne : j ≠ a.1) : onAncestry (skeleton T i q lo hi) (keep i j) (point i q a).1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · rw [point,ite_eq_left ha]
    apply (ancestry_keep_pivot_iff T i q lo hi).2
    rw [← ha.1]
    exact ancestry_parent_of_ne T h hne
  · rw [point,ite_eq_right ha]
    exact ancestry_keep T i q lo hi h

private theorem point_ancestor_iff {a b : TreeAddress v} (ne : a.1 ≠ b.1) :
    onAncestry (skeleton T i q lo hi) (point i q a).1 (point i q b).1 ↔ onAncestry T a.1 b.1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · have hb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => ne (ha.1.trans h.1.symm)
    rw [point_lo i q ha,point_hi i q hb]
    simpa only [ha.1] using
      (ancestry_pivot_keep_iff T i q lo hi (b:=b.1))
  · change onAncestry (skeleton T i q lo hi) (if _ then _ else _) _ ↔ _
    rw [ite_eq_right ha]
    exact ⟨anc_keep_point_imp T i q lo hi,fun h => anc_keep_point_of_ne T i q lo hi h ne⟩

private theorem point_branch_ne {a b : TreeAddress v} (ne : a.1 ≠ b.1) : (point i q a).1 ≠ (point i q b).1 := by
  simp only [point]
  by_cases ha : a.1 = i ∧ a.2 ≤ q <;> by_cases hb : b.1 = i ∧ b.2 ≤ q
  · exact (ne (ha.1.trans hb.1.symm)).elim
  · rw [ite_eq_left ha,ite_eq_right hb]; exact Fin.ne_succAbove _ _
  · rw [ite_eq_right ha,ite_eq_left hb]; exact Fin.succAbove_ne _ _
  · rw [ite_eq_right ha,ite_eq_right hb]; exact fun h => ne (Fin.succAbove_right_injective h)

private def ancestors {n l : ℕ} (S : MarkedSkeleton n l) (a b : Fin (n+1)) : Set ℝ :=
  {r | ∃ j, onAncestry S j a ∧ onAncestry S j b ∧ r = (S.level j : ℝ)}

private theorem ancestors_nonempty {n l : ℕ} (S : MarkedSkeleton n l) (a b : Fin (n+1)) :
    (ancestors S a b).Nonempty :=
  ⟨_,0,ancestry_root S a,ancestry_root S b,rfl⟩

private theorem ancestors_bounded {n l : ℕ} (S : MarkedSkeleton n l) (a b : Fin (n+1)) :
    BddAbove (ancestors S a b) := by
  refine ⟨1,?_⟩
  rintro _ ⟨j,_,_,rfl⟩
  exact (S.level j).property.2

private theorem common_sup {a b : TreeAddress v}
    (hab : ¬ onAncestry T a.1 b.1) (hba : ¬ onAncestry T b.1 a.1) :
    sSup (ancestors (skeleton T i q lo hi) (point i q a).1 (point i q b).1) = sSup (ancestors T a.1 b.1) := by
  apply le_antisymm
  · apply csSup_le (ancestors_nonempty _ _ _)
    rintro _ ⟨j,ha,hb,rfl⟩
    rcases eq_or_ne j (pivot i) with rfl | hne
    · have hin : (T.level i : ℝ) ∈ ancestors T a.1 b.1 :=
        ⟨i,anc_pivot_point_imp T i q lo hi ha,anc_pivot_point_imp T i q lo hi hb,rfl⟩
      exact (show (((skeleton T i q lo hi)).level (pivot i) : ℝ) ≤ T.level i from by change (level T i q (pivot i) : ℝ) ≤ T.level i; rw [level_pivot]; exact hi.le).trans
        (le_csSup (ancestors_bounded _ _ _) hin)
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hne
      apply le_csSup (ancestors_bounded _ _ _)
      exact ⟨u,anc_keep_point_imp T i q lo hi ha,anc_keep_point_imp T i q lo hi hb,
        congrArg Subtype.val (level_keep T i q u)⟩
  · apply csSup_le (ancestors_nonempty _ _ _)
    rintro _ ⟨j,ha,hb,rfl⟩
    have hja : j ≠ a.1 := fun e => hab (e ▸ hb)
    have hjb : j ≠ b.1 := fun e => hba (e ▸ ha)
    apply le_csSup (ancestors_bounded _ _ _)
    exact ⟨keep i j,anc_keep_point_of_ne T i q lo hi ha hja,anc_keep_point_of_ne T i q lo hi hb hjb,
      congrArg Subtype.val (level_keep T i q j).symm⟩

theorem point_meet (a b : TreeAddress v) :
    addressMeet (skeleton T i q lo hi) (point i q a) (point i q b) = addressMeet T a b := by
  by_cases e : a.1 = b.1
  · rw [addressMeet, addressMeet,ite_eq_left e]
    by_cases ha : a.1 = i ∧ a.2 ≤ q <;> by_cases hb : b.1 = i ∧ b.2 ≤ q
    · rw [point_lo i q ha,point_lo i q hb]; simp only [ite_true]
    · have hbt : q < b.2 := lt_of_not_ge (fun h => hb ⟨e.symm.trans ha.1,h⟩)
      have hbv := e.symm.trans ha.1
      have hanc := (ancestry_pivot_keep_iff T i q lo hi (b:=b.1)).2 (hbv.symm ▸ ancestry_refl T i)
      rw [point_lo i q ha,point_hi i q hb]
      simp only [ite_eq_right (Fin.ne_succAbove _ _),ite_eq_left hanc,
        min_eq_left (ha.2.trans hbt.le)]
    · have hat : q < a.2 := lt_of_not_ge (fun h => ha ⟨e.trans hb.1,h⟩)
      have hav := e.trans hb.1
      have hanc : ¬ onAncestry (skeleton T i q lo hi) (keep i a.1) (pivot i) := by
        intro h
        obtain ⟨n,_,hn⟩ := (ancestry_keep_pivot_iff T i q lo hi).1 h
        have hh := MarkedSkeleton.ascend_val_le T (T.parent i) n
        rw [hn,hav] at hh
        have hp := (T.parentEarlier i (child_ne_root T i q lo hi)).1
        change (T.parent i).val < i.val at hp
        omega
      have hanc' := (ancestry_pivot_keep_iff T i q lo hi (b:=a.1)).2 (hav.symm ▸ ancestry_refl T i)
      rw [point_hi i q ha,point_lo i q hb]
      simp only [ite_eq_right (Fin.succAbove_ne _ _),ite_eq_right hanc,
        ite_eq_left hanc',min_eq_right (hb.2.trans hat.le)]
    · rw [point_hi i q ha,point_hi i q hb]; simp only [e,ite_true]
  · rw [addressMeet,addressMeet,ite_eq_right e,ite_eq_right (point_branch_ne i q e),
      point_ancestor_iff T i q lo hi e,point_ancestor_iff T i q lo hi (Ne.symm e)]
    by_cases hab : onAncestry T a.1 b.1
    · rw [ite_eq_left hab,ite_eq_left hab]; rfl
    · rw [ite_eq_right hab,ite_eq_right hab]
      by_cases hba : onAncestry T b.1 a.1
      · rw [ite_eq_left hba,ite_eq_left hba]; rfl
      · rw [ite_eq_right hba,ite_eq_right hba]
        exact congrArg _ (common_sup T i q lo hi hab hba)

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open SourceConstruction
variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)

def key : Fin (H.vertices+2) → ℕ := (pivot a.1).insertNth (Finset.univ.sup H.vertexKey + 1) H.vertexKey

theorem key_injective : Function.Injective (key H a) := by
  intro x y e
  by_cases hx : x = pivot a.1 <;> by_cases hy : y = pivot a.1
  · exact hx.trans hy.symm
  · subst x
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hy
    simp only [key,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at e
    have h := Finset.le_sup (f:=H.vertexKey) (Finset.mem_univ j)
    omega
  · subst y
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hx
    simp only [key,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at e
    have h := Finset.le_sup (f:=H.vertexKey) (Finset.mem_univ j)
    omega
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hy
    simp only [key,Fin.insertNth_apply_succAbove] at e
    exact congrArg (keep a.1) (H.vertexKeyInjective e)

def carry {v : ℕ} (i : Fin (v+1)) (m : HistoryMark v) : HistoryMark (v+1) :=
  ⟨m.name,m.rank,keep i m.vertex⟩

theorem carry_injective {v : ℕ} (i : Fin (v+1)) : Function.Injective (carry i) := by
  intro a b e
  cases a; cases b
  simp only [carry,HistoryMark.mk.injEq] at e ⊢
  exact ⟨e.1,e.2.1,Fin.succAbove_right_injective e.2.2⟩

def history {G : OriginalTree k} (C : FieldContraction (skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi) G) : HistoryTree k where
  original := G
  vertices := H.vertices+1
  skeleton := (skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi)
  contraction := C
  vertexKey := key H a
  vertexKeyInjective := key_injective H a
  marks := H.marks.map (carry a.1)
  nextMark := H.nextMark
  marksNodup := H.marksNodup.map (carry_injective a.1)
  marksBelow := by
    rintro m hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact H.marksBelow p hp
  marksNamed := by
    rintro m hm n hn e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
    exact congrArg _ (H.marksNamed p hp z hz e)

def promotion {G : OriginalTree k} (C : FieldContraction (skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi) G) : Promotion H a where
  after := history H a lo hi C
  keep := {
    spin := id
    spin_injective := Function.injective_id
    vertex := keep a.1
    vertex_key := fun j => by
      change key H a (keep a.1 j) = H.vertexKey j
      simp only [key,keep,Fin.insertNth_apply_succAbove]
    point := point a.1 a.2
    point_injective := fun _ _ _ _ e => point_injective a.1 a.2 e
    keep_vertex := fun j => (point_vertex H.skeleton a.1 a.2 hi j).trans
      (Prod.ext rfl (level_keep H.skeleton a.1 a.2 j).symm)
    same_time := fun _ _ => rfl
    legality := fun _ => point_legal H.skeleton a.1 a.2 lo hi
    ancestry := fun b c _ _ => point_meet H.skeleton a.1 a.2 lo hi b c
    terminals := fun _ => rfl }
  inserted := pivot a.1
  position := (point_pivot a.1 a.2).trans (Prod.ext rfl (level_pivot H.skeleton a.1 a.2).symm)
  insertedFresh := Fin.ne_succAbove _
  parents := ⟨parent_pivot H.skeleton a.1,by
    change parent H.skeleton a.1 (keep a.1 a.1) = pivot a.1
    rw [parent_keep,ite_eq_left rfl]⟩
  otherParents := fun j hj => (parent_keep H.skeleton a.1 j).trans (ite_eq_right hj)
  vertices := fun j => (eq_or_ne j (pivot a.1)).elim Or.inr (fun h => Or.inl (Fin.exists_succAbove_eq h))
  degree := outgoing_pivot H.skeleton a.1 a.2 lo hi
  oldDegrees := outgoing_keep H.skeleton a.1 a.2 lo hi
  spin := fun _ => rfl
  nextMark := rfl
  marks := rfl

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

abbrev skip {d : ℕ} (n : Fin d) := d - (n.val+1)

def doubleAdvance : ℕ → List FieldStep → List FieldStep
  | _, [] => []
  | 0, .advance::p => .advance::.advance::p
  | j+1, .advance::p => .advance::doubleAdvance j p
  | j, .left::p => .left::doubleAdvance j p
  | j, .right::p => .right::doubleAdvance j p

def undouble : ℕ → List FieldStep → List FieldStep
  | _, [] => []
  | j, .advance::p => match j with
    | 0 => if p.head? = some .advance then p else .advance::p
    | k+1 => .advance::undouble k p
  | j, .left::p => .left::undouble j p
  | j, .right::p => .right::undouble j p

theorem undouble_double (s : ℕ) (p : List FieldStep) : undouble s (doubleAdvance s p) = p := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s)
    | right => exact congrArg (.right :: ·) (ih s)
    | advance => cases s with
      | zero => rfl
      | succ s => exact congrArg (.advance :: ·) (ih s)

theorem count_double (s : ℕ) (p : List FieldStep) :
    (doubleAdvance s p).count .advance =
      if p.count .advance ≤ s then p.count .advance else p.count .advance+1 := by
  induction p generalizing s with
  | nil => simp [doubleAdvance]
  | cons e p ih =>
    cases e with
    | left => simpa [doubleAdvance,List.count_cons] using ih s
    | right => simpa [doubleAdvance,List.count_cons] using ih s
    | advance =>
      cases s with
      | zero => simp [doubleAdvance,List.count_cons]
      | succ s =>
        simp only [doubleAdvance,List.count_cons_self,ih]
        split_ifs <;> omega

theorem double_above (s : ℕ) (p : List FieldStep) (h : p.count .advance ≤ s) : doubleAdvance s p = p := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s (by simpa [List.count_cons] using h))
    | right => exact congrArg (.right :: ·) (ih s (by simpa [List.count_cons] using h))
    | advance =>
      simp only [List.count_cons_self] at h
      cases s with
      | zero => omega
      | succ s => exact congrArg (.advance :: ·) (ih s (by omega))

theorem double_prefix (s : ℕ) {p z : List FieldStep} (h : p <+: z) :
    doubleAdvance s p <+: doubleAdvance s z := by
  obtain ⟨r,rfl⟩ := h
  induction p generalizing s with
  | nil => exact List.nil_prefix
  | cons e p ih =>
    cases e with
    | left => exact List.cons_prefix_cons.mpr ⟨rfl,ih s⟩
    | right => exact List.cons_prefix_cons.mpr ⟨rfl,ih s⟩
    | advance =>
      cases s with
      | zero => exact List.cons_prefix_cons.mpr ⟨rfl,List.cons_prefix_cons.mpr ⟨rfl,List.prefix_append p r⟩⟩
      | succ s => exact List.cons_prefix_cons.mpr ⟨rfl,ih s⟩

theorem node_count {d : ℕ} (T : FiniteTerminalGenealogy d) {p : List FieldStep} {b : ℕ}
    (h : fieldNodeDepth T p = some b) : p.count .advance + b = d := by
  induction T generalizing p b with
  | leaf =>
    cases p with
    | nil => simp_all [fieldNodeDepth]
    | cons e p => cases e <;> simp [fieldNodeDepth] at h
  | @advance d U ih =>
    cases p with
    | nil => simp_all [fieldNodeDepth]
    | cons e p =>
      cases e with
      | advance =>
        have he := ih h
        simp only [List.count_cons_self]; omega
      | left => simp [fieldNodeDepth] at h
      | right => simp [fieldNodeDepth] at h
  | fork U V ihu ihv =>
    cases p with
    | nil => simp_all [fieldNodeDepth]
    | cons e p =>
      cases e with
      | left => simpa [List.count_cons] using ihu h
      | right => simpa [List.count_cons] using ihv h
      | advance => simp [fieldNodeDepth] at h

def liftDepth (n j : ℕ) := if n < j then j+1 else j

theorem old_level (level : ℕ → Level) (n : ℕ) (q : Level) (j : ℕ) :
    splitSchedule level n q (liftDepth n j) = level j := by
  by_cases h : n < j
  · simpa only [liftDepth,ite_eq_left h] using splitSchedule_high level q h
  · simpa only [liftDepth,ite_eq_right h] using splitSchedule_low level q (Nat.le_of_not_lt h)

private theorem skip_cons {d : ℕ} (n : Fin (d+1)) (h : n.val < d) :
    skip n = skip (⟨n.val,h⟩ : Fin d) + 1 := by unfold skip; simp only; omega

private theorem skip_last {d : ℕ} (n : Fin (d+1)) (h : ¬ n.val < d) : skip n = 0 := by
  have hn := n.isLt
  unfold skip; omega

theorem old_node {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) {p : List FieldStep} {j : ℕ}
    (h : fieldNodeDepth T p = some j) :
    fieldNodeDepth (splitTree T n) (doubleAdvance (skip n) p) = some (liftDepth n.val j) := by
  induction T generalizing p j with
  | leaf => exact n.elim0
  | @advance d U ih =>
    cases p with
    | nil => simpa [fieldNodeDepth,doubleAdvance,liftDepth,n.isLt,splitTree] using congrArg (Option.map (liftDepth n.val)) h
    | cons e p =>
      cases e with
      | left => simp [fieldNodeDepth] at h
      | right => simp [fieldNodeDepth] at h
      | advance =>
        by_cases lt : n.val < d
        · rw [skip_cons n lt]
          simpa only [splitTree,dite_eq_left lt,doubleAdvance,fieldNodeDepth] using (ih ⟨n.val,lt⟩ h)
        · have hc := node_count U h
          have hn := n.isLt
          rw [skip_last n lt]
          simpa only [splitTree,dite_eq_right lt,doubleAdvance,fieldNodeDepth,liftDepth,
            ite_eq_right (show ¬n.val < j by omega)] using h
  | @fork d U V ihu ihv =>
    cases p with
    | nil =>
      have hj : d = j := Option.some.inj h
      subst j; simp [splitTree,doubleAdvance,fieldNodeDepth,liftDepth,n.isLt]
    | cons e p =>
      cases e with
      | left => exact ihu n h
      | right => exact ihv n h
      | advance => simp [fieldNodeDepth] at h

inductive SplitOrigin {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) : List FieldStep → ℕ → Prop
  | old (p j) (h : fieldNodeDepth T p = some j) : SplitOrigin T n (doubleAdvance (skip n) p) (liftDepth n.val j)
  | middle (p : List FieldStep) (parent : fieldNodeDepth T p = some (n.val+1))
      (child : fieldNodeDepth T (p++[.advance]) = some n.val) :
      SplitOrigin T n (p++[.advance]) (n.val+1)

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

private theorem skip_succ {d : ℕ} (n : Fin (d+1)) (h : n.val < d) :
    skip n = skip (⟨n.val,h⟩ : Fin d) + 1 := by unfold skip; simp only; omega

private theorem lift_top {d : ℕ} (n : Fin d) : liftDepth n d = d+1 := by simp [liftDepth,n.isLt]

theorem origin {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) {p : List FieldStep} {j : ℕ}
    (hp : fieldNodeDepth (splitTree T n) p = some j) : SplitOrigin T n p j := by
  induction T generalizing p j with
  | leaf => exact n.elim0
  | @fork d U V ihu ihv =>
    cases p with
    | nil =>
      have he : d+1 = j := Option.some.inj hp
      subst j
      simpa only [lift_top,doubleAdvance] using (SplitOrigin.old (T:=U.fork V) (n:=n) [] d rfl)
    | cons e p =>
      cases e with
      | advance => simp [splitTree,fieldNodeDepth] at hp
      | left =>
        rcases ihu n hp with ⟨a,b,ha⟩ | ⟨a,ha,hb⟩
        · exact SplitOrigin.old (T:=U.fork V) (n:=n) (.left::a) b ha
        · exact SplitOrigin.middle (T:=U.fork V) (n:=n) (.left::a) ha hb
      | right =>
        rcases ihv n hp with ⟨a,b,ha⟩ | ⟨a,ha,hb⟩
        · exact SplitOrigin.old (T:=U.fork V) (n:=n) (.right::a) b ha
        · exact SplitOrigin.middle (T:=U.fork V) (n:=n) (.right::a) ha hb
  | @advance d U ih =>
    by_cases h : n.val < d
    · have hs := skip_succ n h
      cases p with
      | nil =>
        have he : d+1+1 = j := by simpa only [splitTree,dite_eq_left h,fieldNodeDepth,Option.some.injEq] using hp
        rw [← he,← lift_top n]
        exact SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) [] _ rfl
      | cons e p =>
        cases e with
        | left => simp [splitTree,h,fieldNodeDepth] at hp
        | right => simp [splitTree,h,fieldNodeDepth] at hp
        | advance =>
          simp only [splitTree,dite_eq_left h,fieldNodeDepth] at hp
          rcases ih ⟨n.val,h⟩ hp with ⟨a,b,ha⟩ | ⟨a,ha,hb⟩
          · have h' := SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) (.advance::a) b ha
            simpa only [hs,doubleAdvance] using h'
          · exact SplitOrigin.middle (T:=FiniteTerminalGenealogy.advance U) (n:=n) (.advance::a) ha hb
    · have hn : n.val = d := by have := n.isLt; omega
      have hs : skip n = 0 := by unfold skip; omega
      cases p with
      | nil =>
        have he : d+1+1 = j := by simpa only [splitTree,dite_eq_right h,fieldNodeDepth,Option.some.injEq] using hp
        rw [← he,← lift_top n]
        exact SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) [] _ rfl
      | cons e p =>
        cases e with
        | left => simp [splitTree,h,fieldNodeDepth] at hp
        | right => simp [splitTree,h,fieldNodeDepth] at hp
        | advance =>
          cases p with
          | nil =>
            have he : d+1 = j := by simpa only [splitTree,dite_eq_right h,fieldNodeDepth,Option.some.injEq] using hp
            subst j
            simpa only [hn,List.nil_append] using (SplitOrigin.middle (T:=FiniteTerminalGenealogy.advance U) (n:=n) [] (by simp [fieldNodeDepth,hn]) (by simp [fieldNodeDepth,hn]))
          | cons e p =>
            cases e with
            | left => simp [splitTree,h,fieldNodeDepth] at hp
            | right => simp [splitTree,h,fieldNodeDepth] at hp
            | advance =>
              have hu : fieldNodeDepth U p = some j := by simpa only [splitTree,dite_eq_right h,fieldNodeDepth] using hp
              have hj := node_count U hu
              have old := SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) (.advance::p) j hu
              simpa only [hs,doubleAdvance,liftDepth,ite_eq_right (show ¬ n.val < j by omega)] using old

theorem undouble_middle (s : ℕ) (p : List FieldStep) (h : p.count .advance = s) :
    undouble s (p++[.advance]) = p++[.advance] := by
  induction p generalizing s with
  | nil =>
    simp at h
    subst s; rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s (by simpa [List.count_cons] using h))
    | right => exact congrArg (.right :: ·) (ih s (by simpa [List.count_cons] using h))
    | advance =>
      simp only [List.count_cons_self] at h
      subst s
      exact congrArg (.advance :: ·) (ih _ rfl)

theorem double_middle_child (s : ℕ) (p : List FieldStep) (h : p.count .advance = s) :
    doubleAdvance s (p++[.advance]) = (p++[.advance])++[.advance] := by
  induction p generalizing s with
  | nil => simp at h; subst s; rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s (by simpa [List.count_cons] using h))
    | right => exact congrArg (.right :: ·) (ih s (by simpa [List.count_cons] using h))
    | advance =>
      simp only [List.count_cons_self] at h
      subst s
      exact congrArg (.advance :: ·) (ih _ rfl)

def contractedPoint {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices) (n : Fin H.original.depth)
    (p : List FieldStep) : TreeAddress (H.vertices+1) :=
  let b := H.contraction.point (undouble (skip n) p)
  point a.1 a.2 (if p.count .advance = skip n+1 then (b.1,a.2) else b)

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

theorem node_prefix {d : ℕ} (T : FiniteTerminalGenealogy d) (p r : List FieldStep) {b : ℕ}
    (h : fieldNodeDepth T (p++r) = some b) : ∃ j, fieldNodeDepth T p = some j := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons e p => cases e <;> simp [fieldNodeDepth] at h
  | advance U ih =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons e p =>
      cases e with
      | advance => exact ih p h
      | left => simp [fieldNodeDepth] at h
      | right => simp [fieldNodeDepth] at h
  | fork U V ihu ihv =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons e p =>
      cases e with
      | advance => simp [fieldNodeDepth] at h
      | left => exact ihu p h
      | right => exact ihv p h

theorem node_prefix_depth {d : ℕ} (T : FiniteTerminalGenealogy d) {p z : List FieldStep}
    {j b : ℕ} (hp : fieldNodeDepth T p = some j) (hz : fieldNodeDepth T z = some b) (pre : p <+: z) : b ≤ j := by
  obtain ⟨r,rfl⟩ := pre
  have h1 := node_count T hp
  have h2 := node_count T hz
  rw [List.count_append] at h2
  omega

theorem upper_prefix_eq {k : ℕ} (G : OriginalTree k) {p c : List FieldStep} {n j : ℕ}
    (hp : fieldNodeDepth G.tree p = some (n+1)) (hc : fieldNodeDepth G.tree c = some j)
    (hpre : c <+: p++[.advance]) (hl : G.level (n+1) < G.level j) : c = p++[.advance] := by
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append p [.advance]) with h | h
  · have hle := G.schedule.1 (node_prefix_depth G.tree hc hp h)
    exact (hl.not_ge hle).elim
  · apply hpre.eq_of_length_le
    by_contra hn
    have le := h.length_le
    simp only [List.length_append,List.length_singleton] at hn
    have he : p = c := h.eq_of_length_le (by omega)
    subst c
    have hj := Option.some.inj (hp.symm.trans hc)
    exact (hl.ne (congrArg G.level hj)).elim

theorem exists_crossing (s : ℕ) (p : List FieldStep) (h : s < p.count .advance) :
    ∃ l r, p = l++(.advance::r) ∧ l.count .advance = s := by
  induction p generalizing s with
  | nil => simp at h
  | cons e p ih =>
    cases e with
    | left =>
      obtain ⟨l,r,he,hl⟩ := ih s (by simpa [List.count_cons] using h)
      exact ⟨.left::l,r,congrArg (.left::·) he,by simpa [List.count_cons] using hl⟩
    | right =>
      obtain ⟨l,r,he,hl⟩ := ih s (by simpa [List.count_cons] using h)
      exact ⟨.right::l,r,congrArg (.right::·) he,by simpa [List.count_cons] using hl⟩
    | advance =>
      cases s with
      | zero => exact ⟨[],p,rfl,rfl⟩
      | succ s =>
        obtain ⟨l,r,he,hl⟩ := ih s (by simpa using h)
        exact ⟨.advance::l,r,congrArg (.advance::·) he,by simp [hl]⟩

theorem ancestor_level {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v+1)}
    (h : onAncestry T a b) : T.level a ≤ T.level b := by
  obtain ⟨m,hm,rfl⟩ := h
  clear hm
  induction m with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases ez : ascend T b n = 0
    · simpa only [ascend,ez,T.rootParent] using ih
    · exact (T.parentEarlier _ ez).2.le.trans ih

theorem contracted_prefix {k : ℕ} (H : HistoryTree k) (p r : List FieldStep) {j : ℕ}
    (h : fieldNodeDepth H.original.tree (p++r) = some j) :
    onAncestry H.skeleton (H.contraction.point p).1 (H.contraction.point (p++r)).1 := by
  induction r using List.reverseRecOn generalizing j with
  | nil => simpa using ancestry_refl H.skeleton (H.contraction.point p).1
  | append_singleton xs e ih =>
    rw [← List.append_assoc] at h ⊢
    obtain ⟨n,hn⟩ := node_prefix H.original.tree (p++xs) [e] h
    apply ancestry_trans H.skeleton (ih hn)
    have edge := H.contraction.edge (p++xs) e n j hn h
    split at edge
    · rw [edge]; exact ancestry_refl _ _
    · rcases edge.2 with he | ⟨_,_,he⟩
      · rw [he]; exact ancestry_refl _ _
      · rw [← he]; exact ancestry_parent _ _

theorem crossing_at_point {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val) :
    ∃ p, fieldNodeDepth H.original.tree p = some (n.val+1) ∧
      fieldNodeDepth H.original.tree (p++[.advance]) = some n.val ∧
      (H.contraction.point (p++[.advance])).1 = a.1 := by
  obtain ⟨z,j,hz,ez⟩ := H.contraction.onto a.1
  have hlev : H.skeleton.level a.1 = H.original.level j :=
    (congrArg Prod.snd ez).symm.trans (H.contraction.location z j hz).2
  have hj : j ≤ n.val := by
    by_contra! e
    exact (hi.trans_le (hlev.symm ▸ H.original.schedule.1 e)).not_ge l.le
  have count := node_count H.original.tree hz
  have hc : skip n < z.count .advance := by unfold skip; have hd := n.isLt; omega
  obtain ⟨p,r,pe,cp⟩ := exists_crossing _ _ hc
  rw [pe] at hz ez
  have hz' : fieldNodeDepth H.original.tree ((p++[.advance])++r) = some j := by simpa using hz
  obtain ⟨v,hv⟩ := node_prefix H.original.tree (p++[.advance]) r hz'
  obtain ⟨w,hw⟩ := node_prefix H.original.tree p [.advance] hv
  have cv := node_count H.original.tree hv
  have cw := node_count H.original.tree hw
  simp only [List.count_append,List.count_singleton_self] at cv
  have hd := n.isLt
  unfold skip at cp
  obtain rfl : v = n.val := by omega
  obtain rfl : w = n.val+1 := by omega
  refine ⟨p,hw,hv,?_⟩
  have he := contracted_prefix H (p++[.advance]) r hz'
  have ez' : H.contraction.point ((p++[.advance])++r) = (a.1,H.skeleton.level a.1) := by simpa using ez
  rw [ez'] at he
  by_contra ne
  have hbound := ancestor_level H.skeleton (ancestry_parent_of_ne H.skeleton he ne)
  obtain ⟨legal,physical⟩ := H.contraction.location _ _ hv
  have top : (H.contraction.point (p++[.advance])).2 ≤ H.skeleton.level (H.contraction.point (p++[.advance])).1 :=
    legal.elim (·.le) (fun v => v.2.le)
  exact lo.not_ge (u.trans (physical ▸ top.trans hbound))

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)

theorem interpolate_legal {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b)
    (hs : samePositiveSegment T a b) {r : Level} (hl : a.2 < r) (hr : r ≤ b.2) :
    legalAddress T (b.1,r) := by
  have htop : b.2 ≤ T.level b.1 := hb.elim (fun h => h.le) (fun h => h.2.le)
  have low : T.level (T.parent b.1) < r := by
    rcases hs.2 with h | ⟨hp,hn,he⟩
    · rw [← h]
      rcases ha with ea | ea
      · have : a.2 < T.level a.1 := hl.trans_le (hr.trans (h.symm ▸ htop))
        exact (this.ne ea).elim
      · exact ea.1.trans hl
    · rw [he,← hp]
      exact hl
  rcases (hr.trans htop).eq_or_lt with e | h
  · exact Or.inl e
  · exact Or.inr ⟨low,h⟩

theorem interpolate_lower {a b : TreeAddress v} (hs : samePositiveSegment T a b) {r : Level}
    (h : a.2 < r) : samePositiveSegment T a (b.1,r) := ⟨h,hs.2⟩

theorem interpolate_upper (b : TreeAddress v) {r : Level} (hr : r < b.2) :
    samePositiveSegment T (b.1,r) b := ⟨hr,Or.inl rfl⟩

theorem segment_half {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b)
    (h : samePositiveSegment T a b) (half : b.2 ≤ q ∨ q ≤ a.2) :
    samePositiveSegment (skeleton T i q lo hi) (point i q a) (point i q b) := by
  refine ⟨h.1,?_⟩
  by_cases he : a.1 = b.1
  · by_cases e : a.1 = i
    · have e' := he.symm.trans e
      by_cases hq : b.2 ≤ q
      · left
        simp only [point,ite_eq_left (And.intro e (h.1.le.trans hq)),ite_eq_left (And.intro e' hq)]
      · have hqa := half.resolve_left hq
        by_cases eq : a.2 = q
        · right
          have hpa : a.1 = i ∧ a.2 ≤ q := ⟨e,eq.le⟩
          have hpb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => hq h.2
          simp only [point,ite_eq_left hpa,ite_eq_right hpb,skeleton,level_pivot]
          refine ⟨eq,keep_nonzero i (child_ne_root T i q lo hi) (e' ▸ child_ne_root T i q lo hi),?_⟩
          rw [parent_keep,ite_eq_left e']
        · left
          have hpa : ¬ (a.1 = i ∧ a.2 ≤ q) := fun h => eq (le_antisymm h.2 hqa)
          have hpb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => hq h.2
          simp only [point,ite_eq_right hpa,ite_eq_right hpb]
          exact congrArg _ he
    · left
      have e' : b.1 ≠ i := fun hb => e (he.trans hb)
      have ha' : ¬ (a.1 = i ∧ a.2 ≤ q) := fun h => e h.1
      have hb' : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => e' h.1
      simp only [point,ite_eq_right ha',ite_eq_right hb']
      exact congrArg _ he
  · obtain ⟨hlevel,hn,hpar⟩ := h.2.resolve_left he
    have pa : point i q a = (keep i a.1,a.2) := by
      change point i q (a.1,a.2) = _
      rw [hlevel,point_vertex T i q hi]
    rw [pa]
    by_cases e : b.1 = i
    · have upper : b.2 ≤ q := by
        rcases half with h | h
        · exact h
        · have e' : a.2 = T.level (T.parent i) := by rw [← e,hpar,hlevel]
          exact (lo.not_ge (e' ▸ h)).elim
      have pb : b.1 = i ∧ b.2 ≤ q := ⟨e,upper⟩
      right
      simp only [point,ite_eq_left pb,skeleton,level_keep,parent_pivot]
      exact ⟨hlevel,pivot_nonzero i (child_ne_root T i q lo hi),congrArg (keep i) (e ▸ hpar)⟩
    · right
      have pb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun p => e p.1
      simp only [point,ite_eq_right pb,skeleton,level_keep,parent_keep,ite_eq_right e]
      exact ⟨hlevel,keep_nonzero i (child_ne_root T i q lo hi) hn,congrArg (keep i) hpar⟩

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val)

private theorem count_parent {p : List FieldStep} (h : fieldNodeDepth H.original.tree p = some (n.val+1)) :
    p.count .advance = skip n := by
  have c := node_count H.original.tree h
  unfold skip; omega

theorem contracted_old (p : List FieldStep) :
    contractedPoint H a n (doubleAdvance (skip n) p) = point a.1 a.2 (H.contraction.point p) := by
  have h : (doubleAdvance (skip n) p).count FieldStep.advance ≠ skip n+1 := by
    rw [count_double]; split <;> omega
  simp only [contractedPoint,undouble_double,ite_eq_right h]

theorem contracted_middle (p : List FieldStep) (hp : fieldNodeDepth H.original.tree p = some (n.val+1)) :
    contractedPoint H a n (p++[FieldStep.advance]) = point a.1 a.2 ((H.contraction.point (p++[FieldStep.advance])).1,a.2) := by
  have c := count_parent H n hp
  have cc : (p++[FieldStep.advance]).count FieldStep.advance = skip n+1 := by simp [c]
  simp only [contractedPoint,undouble_middle _ _ c,ite_eq_left cc]

include l u in
theorem middle_legal (p : List FieldStep) (hp : fieldNodeDepth H.original.tree p = some (n.val+1))
    (hc : fieldNodeDepth H.original.tree (p++[FieldStep.advance]) = some n.val) :
    legalAddress H.skeleton ((H.contraction.point (p++[FieldStep.advance])).1,a.2) := by
  obtain ⟨lp,tp⟩ := H.contraction.location _ _ hp
  obtain ⟨lc,tc⟩ := H.contraction.location _ _ hc
  have old := H.contraction.edge p .advance _ _ hp hc
  rw [ite_eq_right (l.trans_le u).ne] at old
  exact interpolate_legal H.skeleton lp lc old (tp.symm ▸ l) (tc.symm ▸ u)

theorem contracted_location (p : List FieldStep) (j : ℕ) (h : fieldNodeDepth ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).tree p = some j) :
    legalAddress (skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi) (contractedPoint H a n p) ∧ (contractedPoint H a n p).2 = ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level j := by
  rcases origin H.original.tree n h with ⟨p,j,hp⟩ | ⟨p,hp,hc⟩
  · rw [contracted_old]
    obtain ⟨legal,time⟩ := H.contraction.location _ _ hp
    exact ⟨point_legal H.skeleton a.1 a.2 lo hi legal,time.trans (old_level _ _ _ _).symm⟩
  · rw [contracted_middle H a n p hp]
    exact ⟨point_legal H.skeleton a.1 a.2 lo hi (middle_legal H a n l u p hp hc),
      (splitSchedule_mid _ _ _).symm⟩

include lo hi in
theorem contracted_root : contractedPoint H a n [] = (0,0) := by
  rw [show ([] : List FieldStep) = doubleAdvance (skip n) [] from rfl,contracted_old,H.contraction.root]
  have hn := child_ne_root H.skeleton a.1 a.2 lo hi
  simp [point,Ne.symm hn,keep_zero _ hn]

theorem middle_node {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) {p : List FieldStep}
    (hp : fieldNodeDepth T p = some (n.val+1)) (hc : fieldNodeDepth T (p++[FieldStep.advance]) = some n.val) :
    fieldNodeDepth (splitTree T n) (p++[FieldStep.advance]) = some (n.val+1) := by
  have count := node_count T hp
  have c : p.count .advance = skip n := by unfold skip; omega
  have he := old_node T n hc
  rw [double_middle_child _ _ c] at he
  obtain ⟨m,hm⟩ := node_prefix (splitTree T n) (p++[FieldStep.advance]) [FieldStep.advance] he
  have h1 := node_count _ hm
  simp only [List.count_append,List.count_singleton_self] at h1
  have hh := n.isLt
  have em : m = n.val+1 := by omega
  exact em ▸ hm

theorem contracted_onto (j : Fin (H.vertices+2)) :
    ∃ p d, fieldNodeDepth ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).tree p = some d ∧ contractedPoint H a n p = (j,((skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi)).level j) := by
  rcases eq_or_ne j (pivot a.1) with rfl | h
  · obtain ⟨p,hp,hc,he⟩ := crossing_at_point H a lo hi n l u
    refine ⟨p++[FieldStep.advance],n.val+1,middle_node H.original.tree n hp hc,?_⟩
    rw [contracted_middle H a n p hp,he,point_pivot]
    exact Prod.ext rfl (level_pivot _ _ _).symm
  · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
    obtain ⟨p,d,hp,he⟩ := H.contraction.onto b
    refine ⟨_,_,old_node H.original.tree n hp,?_⟩
    rw [contracted_old,he,point_vertex H.skeleton a.1 a.2 hi]
    exact Prod.ext rfl (level_keep _ _ _ _).symm

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices) (n : Fin H.original.depth)
    (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val)

include l u in

private theorem equal_old_stage {j : ℕ} (he : H.original.level j = a.2) :
    H.original.level n.val = a.2 := by
  apply le_antisymm _ u
  by_cases hj : j ≤ n.val
  · exact (H.original.schedule.1 hj).trans_eq he
  · exact ((H.original.schedule.1 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hj))).not_gt (he.symm ▸ l)).elim

include l u in
private theorem old_middle_ancestor {p z : List FieldStep} {j : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some j)
    (hz : fieldNodeDepth H.original.tree z = some (n.val+1))
    (hc : fieldNodeDepth H.original.tree (z++[FieldStep.advance]) = some n.val)
    (he : contractedPoint H a n (doubleAdvance (skip n) p) = contractedPoint H a n (z++[FieldStep.advance])) :
    z++[FieldStep.advance] <+: doubleAdvance (skip n) p ∧ H.original.level j = a.2 := by
  rw [contracted_old,contracted_middle H a n z hz] at he
  have h := point_injective a.1 a.2 he
  have side := congrArg Prod.fst h
  have tim := congrArg Prod.snd h
  have time : H.original.level j = a.2 := (H.contraction.location _ _ hp).2.symm.trans tim
  have eu := equal_old_stage H a n l u time
  have childTime := (H.contraction.location _ _ hc).2
  have ep : H.contraction.point p = H.contraction.point (z++[FieldStep.advance]) :=
    Prod.ext side (tim.trans (childTime.trans eu).symm)
  obtain ⟨c,v,w,d,ev,ew,hd,_,hl⟩ := H.contraction.zeroOnly _ _ _ _ hp hc ep
  have ec : c = z++[FieldStep.advance] := upper_prefix_eq H.original hz hd ⟨w,ew.symm⟩ ((l.trans_le u).trans_eq hl.symm)
  have o : z++[FieldStep.advance] <+: p := ec ▸ (show c <+: p from ⟨v,ev.symm⟩)
  have cs : z.count .advance = skip n := by have := node_count H.original.tree hz; unfold skip; omega
  have bigger := double_prefix (skip n) o
  rw [double_middle_child _ _ cs] at bigger
  exact ⟨(List.prefix_append _ _).trans bigger,time⟩

include l u in
private theorem middle_unique {p z : List FieldStep}
    (hp : fieldNodeDepth H.original.tree p = some (n.val+1))
    (hp' : fieldNodeDepth H.original.tree (p++[FieldStep.advance]) = some n.val)
    (hz : fieldNodeDepth H.original.tree z = some (n.val+1))
    (hz' : fieldNodeDepth H.original.tree (z++[FieldStep.advance]) = some n.val)
    (he : contractedPoint H a n (p++[FieldStep.advance]) = contractedPoint H a n (z++[FieldStep.advance])) :
    p++[FieldStep.advance] = z++[FieldStep.advance] := by
  rw [contracted_middle H a n p hp,contracted_middle H a n z hz] at he
  have h := point_injective a.1 a.2 he
  have side := congrArg Prod.fst h
  have e : H.contraction.point (p++[FieldStep.advance]) = H.contraction.point (z++[FieldStep.advance]) :=
    Prod.ext side ((H.contraction.location _ _ hp').2.trans (H.contraction.location _ _ hz').2.symm)
  obtain ⟨c,v,w,d,ev,ew,hd,hl,_⟩ := H.contraction.zeroOnly _ _ _ _ hp' hz' e
  have t := (l.trans_le u).trans_eq hl.symm
  exact (upper_prefix_eq H.original hp hd ⟨v,ev.symm⟩ t).symm.trans
    (upper_prefix_eq H.original hz hd ⟨w,ew.symm⟩ t)

theorem contracted_zeroOnly (p z : List FieldStep) (j b : ℕ)
    (hpn : fieldNodeDepth ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).tree p = some j) (hzn : fieldNodeDepth ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).tree z = some b)
    (eq : contractedPoint H a n p = contractedPoint H a n z) :
    ∃ common r t d, p = common++r ∧ z = common++t ∧ fieldNodeDepth ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).tree common = some d ∧
      ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level d = ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level j ∧ ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level d = ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level b := by
  rcases origin H.original.tree n hpn with ⟨p,j,hp⟩ | ⟨p,hp,hp'⟩ <;>
    rcases origin H.original.tree n hzn with ⟨z,b,hz⟩ | ⟨z,hz,hz'⟩
  · rw [contracted_old,contracted_old] at eq
    obtain ⟨c,v,w,d,ev,ew,hd,ha,hb⟩ := H.contraction.zeroOnly _ _ _ _ hp hz (point_injective _ _ eq)
    obtain ⟨v',ev'⟩ := double_prefix (skip n) (show c <+: p from ⟨v,ev.symm⟩)
    obtain ⟨w',ew'⟩ := double_prefix (skip n) (show c <+: z from ⟨w,ew.symm⟩)
    refine ⟨_,v',w',_,ev'.symm,ew'.symm,old_node _ _ hd,?_,?_⟩ <;>
      change splitSchedule _ _ _ _ = splitSchedule _ _ _ _
    · simpa only [old_level] using ha
    · simpa only [old_level] using hb
  · obtain ⟨⟨r,er⟩,et⟩ := old_middle_ancestor H a n l u hp hz hz' eq
    refine ⟨_,r,[],_,er.symm,(List.append_nil _).symm,middle_node _ _ hz hz',?_,rfl⟩
    exact (splitSchedule_mid _ _ _).trans (et.symm.trans (old_level _ _ _ _).symm)
  · obtain ⟨⟨r,er⟩,et⟩ := old_middle_ancestor H a n l u hz hp hp' eq.symm
    refine ⟨_,[],r,_,(List.append_nil _).symm,er.symm,middle_node _ _ hp hp',rfl,?_⟩
    exact (splitSchedule_mid _ _ _).trans (et.symm.trans (old_level _ _ _ _).symm)
  · have he := middle_unique H a n l u hp hp' hz hz' eq
    exact ⟨p++[FieldStep.advance],[],[],_,(List.append_nil _).symm,he.symm.trans (List.append_nil _).symm,
      middle_node _ _ hp hp',rfl,rfl⟩

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

theorem terminal_congr_equiv {d : ℕ} {T U : FiniteTerminalGenealogy d} (h : T = U) {A : Type}
    (e : A ≃ SpinAddress T) (f : A ≃ SpinAddress U) (he : HEq e f) (s : A) :
    terminalNode T (e s) = terminalNode U (f s) := by
  subst U
  cases he
  rfl

theorem terminal_double {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) (s : SpinAddress T) :
    terminalNode (splitTree T n) (spinEquiv T n s) = doubleAdvance (skip n) (terminalNode T s) := by
  induction T with
  | leaf => exact n.elim0
  | @fork d U V ihu ihv =>
    cases s with
    | inl s => exact congrArg (.left :: ·) (ihu n s)
    | inr s => exact congrArg (.right :: ·) (ihv n s)
  | @advance d U ih =>
    by_cases h : n.val < d
    · have hskip : skip n = skip (⟨n.val,h⟩ : Fin d)+1 := by unfold skip; simp only; omega
      have hh : splitTree (.advance U) n = .advance (splitTree U ⟨n.val,h⟩) := by simp [splitTree,h]
      refine (terminal_congr_equiv hh _ (spinEquiv U ⟨n.val,h⟩) ?_ s).trans ?_
      · simp only [spinEquiv,h,dif_pos]
        first | rfl | exact HEq.trans (cast_heq _ _) (cast_heq _ _) | simp [eq_mpr_eq_cast]
      · simpa only [terminalNode,hskip,doubleAdvance] using congrArg (.advance :: ·) (ih ⟨n.val,h⟩ s)
    · have hn := n.isLt
      have hskip : skip n = 0 := by unfold skip; omega
      have hh : splitTree (.advance U) n = .advance (.advance U) := by simp [splitTree,h]
      refine (terminal_congr_equiv hh _ (Equiv.refl _) ?_ s).trans ?_
      · simp only [spinEquiv,h,dif_neg]
        first | rfl | exact HEq.trans (cast_heq _ _) (cast_heq _ _) | simp [eq_mpr_eq_cast]
      · simp only [terminalNode,hskip,doubleAdvance,Equiv.refl_apply]

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

theorem double_injective (s : ℕ) : Function.Injective (doubleAdvance s) :=
  fun p z h => (undouble_double s p).symm.trans ((congrArg (undouble s) h).trans (undouble_double s z))

theorem double_reflect_prefix (s : ℕ) {p z : List FieldStep}
    (h : doubleAdvance s p <+: doubleAdvance s z) : p <+: z := by
  induction p generalizing s z with
  | nil => exact List.nil_prefix
  | cons a p ih =>
    cases z with
    | nil => cases a <;> cases s <;> simp [doubleAdvance] at h
    | cons b z =>
      cases a <;> cases b <;> cases s <;> simp only [doubleAdvance,List.cons_prefix_cons] at h
      all_goals first
      | exact List.cons_prefix_cons.mpr ⟨rfl,ih _ h.2⟩
      | exact List.cons_prefix_cons.mpr ⟨rfl,h.2.2⟩
      | exact (by cases h.1)

theorem double_length (s : ℕ) (p : List FieldStep) :
    (doubleAdvance s p).length = p.length + if s < p.count .advance then 1 else 0 := by
  induction p generalizing s with
  | nil => simp [doubleAdvance]
  | cons e p ih =>
    cases e with
    | left => simp [doubleAdvance,List.count_cons,ih]; omega
    | right => simp [doubleAdvance,List.count_cons,ih]; omega
    | advance =>
      cases s with
      | zero => simp [doubleAdvance]
      | succ s => simp [doubleAdvance,ih]; omega

theorem old_adjacent (s : ℕ) (p z : List FieldStep) (e : FieldStep)
    (h : doubleAdvance s z = doubleAdvance s p ++ [e]) : ∃ t, z = p++[t] := by
  have hp := double_reflect_prefix s (p:=p) (z:=z) (h ▸ List.prefix_append _ _)
  obtain ⟨r,rfl⟩ := hp
  have len := congrArg List.length h
  simp only [List.length_append,List.length_singleton,double_length,List.count_append] at len
  have hr : r.length = 1 := by
    by_cases e1 : s < p.count .advance <;> by_cases e2 : s < p.count .advance + r.count .advance <;>
      simp only [e1,e2,ite_true,ite_false] at len <;> try omega
    cases r <;> simp_all
  obtain ⟨t,rt⟩ := List.length_eq_one_iff.mp hr
  exact ⟨t,rt ▸ rfl⟩

theorem node_half {d : ℕ} (T : FiniteTerminalGenealogy d) (level : ℕ → Level) (mono : Antitone level)
    (m : ℕ) (p : List FieldStep) (s : FieldStep) (j b : ℕ)
    (hp : fieldNodeDepth T p = some j) (hb : fieldNodeDepth T (p++[s]) = some b) :
    level b ≤ level m ∨ level m ≤ level j := by
  have h1 := node_count T hp
  have h2 := node_count T hb
  have hs : [s].count FieldStep.advance ≤ 1 := by cases s <;> decide
  rw [List.count_append] at h2
  rcases le_or_gt m b with h | h
  · exact Or.inl (mono h)
  · exact Or.inr (mono (by omega))

theorem middle_to_old {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d)
    {p z : List FieldStep} {s : FieldStep} (hp : fieldNodeDepth T p = some (n.val+1))
    (e : doubleAdvance (skip n) z = (p++[FieldStep.advance])++[s]) : z = p++[FieldStep.advance] := by
  have cs : p.count .advance = skip n := by have := node_count T hp; unfold skip; omega
  have cnt := congrArg (List.count FieldStep.advance) e
  rw [count_double] at cnt
  have sc : s = .advance := by
    cases s with
    | advance => rfl
    | left => simp [List.count_append,List.count_singleton,cs] at cnt; split at cnt <;> omega
    | right => simp [List.count_append,List.count_singleton,cs] at cnt; split at cnt <;> omega
  exact double_injective _ (e.trans (sc ▸ (double_middle_child _ _ cs).symm))

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val)

theorem contracted_edge_of_origins {p z : List FieldStep} {j b : ℕ} (s : FieldStep)
    (hp : SplitOrigin H.original.tree n p j) (hz : SplitOrigin H.original.tree n z b)
    (e : z = p++[s]) :
    if ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level j = ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level b then contractedPoint H a n z = contractedPoint H a n p
    else samePositiveSegment (skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi) (contractedPoint H a n p) (contractedPoint H a n z) := by
  cases hp with
  | old p j hp =>
    cases hz with
    | old z b hz =>
      obtain ⟨t,ht⟩ := old_adjacent _ _ _ s e
      subst z
      have raw := H.contraction.edge p t _ _ hp hz
      rw [contracted_old,contracted_old]
      change (if splitSchedule _ _ _ _ = splitSchedule _ _ _ _ then _ else _)
      rw [old_level,old_level]
      by_cases eq : H.original.level j = H.original.level b
      · rw [ite_eq_left eq] at raw ⊢
        exact congrArg (point a.1 a.2) raw
      · rw [ite_eq_right eq] at raw ⊢
        obtain ⟨pa,ta⟩ := H.contraction.location _ _ hp
        obtain ⟨pb,tb⟩ := H.contraction.location _ _ hz
        apply segment_half H.skeleton a.1 a.2 lo hi pa pb raw
        rw [ta,tb]
        have he' : fieldNodeDepth ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).tree (doubleAdvance (skip n) p ++ [s]) = some (liftDepth n b) :=
          e ▸ old_node H.original.tree n hz
        have half := node_half ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).tree ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).level ((original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u)).schedule.1 (n.val+1) _ s _ _ (old_node _ _ hp) he'
        change splitSchedule _ _ _ _ ≤ splitSchedule _ _ _ _ ∨ splitSchedule _ _ _ _ ≤ splitSchedule _ _ _ _ at half
        simpa only [old_level,splitSchedule_mid] using half
    | middle z hz hz' =>
      have len := congrArg List.length e
      simp only [List.length_append,List.length_singleton] at len
      have eqp : z = doubleAdvance (skip n) p := by
        have he := congrArg List.dropLast e
        simpa using he
      have count := node_count H.original.tree hz
      have cz : z.count .advance ≤ skip n := by unfold skip; omega
      have ep : p = z := double_injective _ (eqp.symm.trans (double_above _ _ cz).symm)
      clear eqp
      subst z
      have ij := Option.some.inj (hp.symm.trans hz)
      subst j
      change (if splitSchedule _ _ _ _ = splitSchedule _ _ _ _ then _ else _)
      rw [old_level,splitSchedule_mid,ite_eq_right l.ne,contracted_old,contracted_middle H a n p hz]
      have r := H.contraction.edge p .advance _ _ hz hz'
      rw [ite_eq_right (l.trans_le u).ne] at r
      obtain ⟨legal,time⟩ := H.contraction.location _ _ hz
      have cut := middle_legal H a n l u p hz hz'
      exact segment_half H.skeleton a.1 a.2 lo hi legal cut
        (interpolate_lower H.skeleton r (time.symm ▸ l)) (Or.inl le_rfl)
  | middle p hp hp' =>
    cases hz with
    | old z b hz =>
      have ez := middle_to_old H.original.tree n hp e
      subst z
      have eb := Option.some.inj (hz.symm.trans hp')
      subst b
      change (if splitSchedule _ _ _ _ = splitSchedule _ _ _ _ then _ else _)
      rw [splitSchedule_mid,old_level,contracted_old,contracted_middle H a n p hp]
      obtain ⟨leg,time⟩ := H.contraction.location _ _ hp'
      by_cases eq : a.2 = H.original.level n.val
      · rw [ite_eq_left eq]
        exact congrArg (point a.1 a.2) (Prod.ext rfl (time.trans eq.symm))
      · rw [ite_eq_right eq]
        have cut := middle_legal H a n l u p hp hp'
        exact segment_half H.skeleton a.1 a.2 lo hi cut leg
          (interpolate_upper H.skeleton _ (lt_of_le_of_ne u eq |>.trans_eq time.symm)) (Or.inr le_rfl)
    | middle z hz hz' =>
      have last := congrArg List.getLast? e
      have es : s = .advance := by simpa using last.symm
      subst s
      have c := congrArg (List.count FieldStep.advance) e
      simp only [List.count_append,List.count_singleton_self] at c
      have cp := node_count H.original.tree hp
      have cz := node_count H.original.tree hz
      omega

def nativeContraction : FieldContraction (skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi) (original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u) where
  point := contractedPoint H a n
  root := contracted_root H a lo hi n
  location := contracted_location H a lo hi n l u
  onto := contracted_onto H a lo hi n l u
  edge := fun p s j b hp hb => contracted_edge_of_origins H a lo hi n l u s
    (origin H.original.tree n hp) (origin H.original.tree n hb) rfl
  zeroOnly := contracted_zeroOnly H a n l u
  terminals := by
    intro x
    change contractedPoint H a n (terminalNode (splitTree H.original.tree n)
      (spinEquiv H.original.tree n (H.original.labels x))) = _
    rw [terminal_double,contracted_old,H.contraction.terminals]
    have e := H.skeleton.ends x
    rw [← e,point_vertex H.skeleton a.1 a.2 hi,e]
    rfl

end SKUpper.Subdivision
end

section
namespace SKUpper.Subdivision
open SourceConstruction

def nativePromotion {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1) :
    Promotion H a := by
  have h := exists_cut (d:=H.original.depth) H.original.level (q:=a.2)
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact lt_of_le_of_lt (show (0 : Level) ≤ _ from
      (H.skeleton.level _).property.1) lo)
  let n := h.choose
  have hl := h.choose_spec.1
  have hu := h.choose_spec.2
  exact promotion H a lo hi (nativeContraction H a lo hi n hl hu)

end SKUpper.Subdivision
end

section
namespace SKUpper.SourceConstruction
namespace Promotion

variable {k : ℕ} {H : HistoryTree k} {a : TreeAddress H.vertices}
    (P : Promotion H a) (B : AddressedAppend P.after)

def append : AddressedAppend H where
  arity := B.arity
  after := B.after
  first := B.first
  second := B.second
  distinct := B.distinct
  keep := {
    spin := B.keep.spin ∘ P.keep.spin
    spin_injective := B.keep.spin_injective.comp P.keep.spin_injective
    vertex := B.keep.vertex ∘ P.keep.vertex
    vertex_key := fun i => (B.keep.vertex_key _).trans (P.keep.vertex_key i)
    point := B.keep.point ∘ P.keep.point
    point_injective := fun u v hu hv he => P.keep.point_injective _ _ hu hv
      (B.keep.point_injective _ _ (P.keep.legality u hu) (P.keep.legality v hv) he)
    keep_vertex := fun i => (congrArg B.keep.point (P.keep.keep_vertex i)).trans (B.keep.keep_vertex _)
    same_time := fun u hu => (B.keep.same_time _ (P.keep.legality _ hu)).trans (P.keep.same_time u hu)
    legality := fun u hu => B.keep.legality _ (P.keep.legality u hu)
    ancestry := fun u v hu hv => (B.keep.ancestry _ _ (P.keep.legality _ hu) (P.keep.legality _ hv)).trans
      (P.keep.ancestry u v hu hv)
    terminals := fun i => (congrArg B.keep.vertex (P.keep.terminals i)).trans (B.keep.terminals _) }
  exhaustive := by
    intro i
    rcases B.exhaustive i with ⟨j,e⟩ | h | h
    · exact Or.inl ⟨j, (congrArg B.keep.spin (P.spin j)).trans e⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem freshExit {v t} (h : FreshExit B v t) : FreshExit (P.append B) v t := by
  refine ⟨fun j => h.1 (P.keep.spin j),?_⟩
  by_cases he : B.after.skeleton.level v = 1
  · simpa only [append,he,if_true] using h.2
  · have h' := h.2
    simp only [he,if_false] at h'
    change (if B.after.skeleton.level v = 1 then _ else _)
    rw [if_neg he]
    exact ⟨h'.1,h'.2.1,fun b hb => h'.2.2 _ (P.keep.legality b hb)⟩

theorem appendMarks {extra} (h : AppendMarks B extra) : AppendMarks (P.append B) extra := by
  refine ⟨h.1.trans (congrArg (· + 2) P.nextMark),?_⟩
  change B.after.marks = _
  rw [h.2,P.marks,List.map_map]
  rfl

theorem only {points : List (TreeAddress H.vertices)} {extra : List (Fin (B.after.vertices+1))}
    (ha : a ∈ points) (h : OnlyAppendVertices B (points.map P.keep.point) extra) :
    OnlyAppendVertices (P.append B) points extra := by
  intro v
  rcases h v with ⟨j,hj⟩ | ⟨b,hb,hl⟩ | ht
  · rcases P.vertices j with ⟨i,hi⟩ | hi
    · exact Or.inl ⟨i,(congrArg B.keep.vertex hi).trans hj⟩
    · subst j
      refine Or.inr (Or.inl ⟨a,ha,?_⟩)
      change B.keep.point (P.keep.point a) = _
      rw [P.position,B.keep.keep_vertex,hj]
      rfl
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact Or.inr (Or.inl ⟨c,hc,hl⟩)
  · exact Or.inr (Or.inr ht)

end Promotion

def choiceAt {v u : ℕ} (i : Fin (u+1)) : AddressChoice v → AddressChoice u
  | .inl _ => .inl i
  | .inr (_,w) => .inr (i,w)

theorem choiceAt_mark {u v n : ℕ} (i : Fin (u+1)) (b : AddressChoice v) (m : ℕ) (j : Fin (n+1)) :
    newChoiceMark m j (choiceAt i b) = newChoiceMark m j b := by
  cases b <;> rfl

theorem promoted_choice {k : ℕ} (D : Trial) (H : HistoryTree k) (b : AddressChoice H.vertices)
    (P : Promotion H (choiceAddress D H.skeleton b)) (hb : legalChoice D H.skeleton b) :
    choiceAddress D P.after.skeleton (choiceAt P.inserted b) = P.keep.point (choiceAddress D H.skeleton b) := by
  rw [P.position]
  cases b with
  | inl i => rfl
  | inr p =>
    obtain ⟨i,w⟩ := p
    have he := P.keep.same_time (choiceAddress D H.skeleton (.inr (i,w))) hb.2
    rw [P.position] at he
    exact Prod.ext rfl he.symm

end SKUpper.SourceConstruction
end

section
namespace SKUpper.SourceConstruction

namespace Promotion
variable {k : ℕ} {H : HistoryTree k} {a : TreeAddress H.vertices} (P : Promotion H a)

def imageChoice (D : Trial) : AddressChoice H.vertices → AddressChoice P.after.vertices
  | .inl i => .inl (P.keep.vertex i)
  | .inr (i,w) => .inr ((P.keep.point (i,freeQuantile D w)).1,w)

theorem imageChoice_address (D : Trial) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    choiceAddress D P.after.skeleton (P.imageChoice D b) = P.keep.point (choiceAddress D H.skeleton b) := by
  cases b with
  | inl i => exact (P.keep.keep_vertex i).symm
  | inr b =>
    obtain ⟨i,w⟩ := b
    exact Prod.ext rfl (P.keep.same_time _ hb.2).symm

theorem imageChoice_legal (D : Trial) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    legalChoice D P.after.skeleton (P.imageChoice D b) := by
  cases b with
  | inl i => trivial
  | inr b =>
    obtain ⟨i,w⟩ := b
    refine ⟨hb.1,?_⟩
    have h := P.keep.legality (choiceAddress D H.skeleton (.inr (i,w))) hb.2
    rw [← P.imageChoice_address D _ hb] at h
    exact h

theorem imageChoice_mark (D : Trial) {u : ℕ} (b : AddressChoice H.vertices) (n : ℕ) (v : Fin (u+1)) :
    newChoiceMark n v (P.imageChoice D b) = newChoiceMark n v b := by
  cases b <;> rfl

theorem separate_of_after (D : Trial) (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (ha : a ∈ [choiceAddress D H.skeleton b, choiceAddress D H.skeleton c])
    {B : AddressedAppend P.after}
    (h : SeparateGeometry D P.after (P.imageChoice D b) (P.imageChoice D c) B) :
    SeparateGeometry D H b c (P.append B) := by
  obtain ⟨v,w,hv,hw,ef,es,ds,ho,hm⟩ := h
  have eb := P.imageChoice_address D b hb
  have ec := P.imageChoice_address D c hc
  refine ⟨v,w,(congrArg B.keep.point eb.symm).trans hv,(congrArg B.keep.point ec.symm).trans hw,
    P.freshExit B ef,P.freshExit B es,ds,P.only B ha ?_,P.appendMarks B ?_⟩
  · simpa only [List.map_cons,List.map_nil, ← eb, ← ec, Promotion.append] using ho
  · rw [P.nextMark, P.imageChoice_mark, P.imageChoice_mark] at hm
    exact hm
end Promotion

end SKUpper.SourceConstruction
end

section
namespace SKUpper
namespace SourceConstruction

theorem keep_vertex_injective {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} (K : KeepsHistory H J) :
    Function.Injective K.vertex :=
  fun i j h => H.vertexKeyInjective ((K.vertex_key i).symm.trans ((congrArg J.vertexKey h).trans (K.vertex_key j)))

def composeKeep {k l m : ℕ} {H : HistoryTree k} {J : HistoryTree l} {L : HistoryTree m}
    (F : KeepsHistory H J) (G : KeepsHistory J L) : KeepsHistory H L where
  spin := G.spin ∘ F.spin
  spin_injective := G.spin_injective.comp F.spin_injective
  vertex := G.vertex ∘ F.vertex
  vertex_key := fun i => (G.vertex_key _).trans (F.vertex_key i)
  point := G.point ∘ F.point
  point_injective := fun _ _ hx hy h => F.point_injective _ _ hx hy
    (G.point_injective _ _ (F.legality _ hx) (F.legality _ hy) h)
  keep_vertex := fun i => (congrArg G.point (F.keep_vertex i)).trans (G.keep_vertex _)
  same_time := fun _ h => (G.same_time _ (F.legality _ h)).trans (F.same_time _ h)
  legality := fun a h => G.legality _ (F.legality a h)
  ancestry := fun _ _ ha hb => (G.ancestry _ _ (F.legality _ ha) (F.legality _ hb)).trans (F.ancestry _ _ ha hb)
  terminals := fun i => (congrArg G.vertex (F.terminals i)).trans (G.terminals _)

def OffImage {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} (K : KeepsHistory H J)
    (j : Fin (J.vertices+1)) : Prop :=
  ∀ b, legalAddress H.skeleton b → K.point b ≠ (j,J.skeleton.level j)

theorem OffImage.map {k l m : ℕ} {H : HistoryTree k} {J : HistoryTree l} {L : HistoryTree m}
    {F : KeepsHistory H J} (G : KeepsHistory J L) {j : Fin (J.vertices+1)} (h : OffImage F j) :
    OffImage (composeKeep F G) (G.vertex j) := by
  intro b hb he
  exact h b hb (G.point_injective _ _ (F.legality _ hb) (Or.inl rfl) (he.trans (G.keep_vertex j).symm))

structure FutureStem {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1)) (q : Level) where
  after : HistoryTree (k+1)
  keep : KeepsHistory H after
  fresh : Fin (k+1)
  fresh_spin : ∀ j, keep.spin j ≠ fresh
  exhaust : ∀ j, (∃ a, keep.spin a = j) ∨ j = fresh
  fork : Fin (after.vertices+1)
  time : after.skeleton.level fork = q
  off : OffImage keep fork
  nonroot : fork ≠ 0
  parent : after.skeleton.parent fork = keep.vertex i
  exitAtOne : q = 1 → after.skeleton.terminal fresh = fork
  exitBeforeOne : q ≠ 1 → let t := after.skeleton.terminal fresh
    t ≠ 0 ∧ after.skeleton.parent t = fork ∧ OffImage keep t
  vertices : ∀ j, (∃ a, keep.vertex a = j) ∨ j = fork ∨ j = after.skeleton.terminal fresh

private theorem nonroot_of_pos {v k : ℕ} (T : MarkedSkeleton v k) {i : Fin (v+1)}
    (h : (0 : Level) < T.level i) : i ≠ 0 := by
  rintro rfl
  exact (lt_irrefl 0) (T.rootLevel ▸ h)

end SourceConstruction
end SKUpper
end

section
namespace SKUpper.SourceConstruction
namespace FutureStem

variable {k : ℕ} {H : HistoryTree k} {i : Fin (H.vertices+1)} {q : Level} (S : FutureStem H i q)

abbrev grown := StructuralGraft.history S.after S.fork
abbrev graft := StructuralGraft.keep S.after S.fork
abbrev old := composeKeep S.keep S.graft

def transportedMark (m : HistoryMark H.vertices) : HistoryMark S.grown.vertices :=
  ⟨m.name,m.rank,S.old.vertex m.vertex⟩

theorem transportedMark_injective : Function.Injective S.transportedMark := by
  intro a b he
  cases a
  cases b
  simp only [transportedMark,HistoryMark.mk.injEq] at he ⊢
  exact ⟨he.1,he.2.1,keep_vertex_injective S.old he.2.2⟩

def output : HistoryTree (k+1+1) := {S.grown with
  nextMark := H.nextMark + 2
  marks := H.marks.map S.transportedMark
  marksNodup := H.marksNodup.map S.transportedMark_injective
  marksBelow := by
    intro m h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (H.marksBelow a ha).trans_le (Nat.le_add_right _ _)
  marksNamed := by
    intro a ha b hb he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact congrArg S.transportedMark (H.marksNamed _ hu _ hv he) }

def twoExits : AddressedAppend H where
  arity := k+1+1
  after := S.output
  first := S.fresh.castSucc
  second := Fin.last (k+1)
  distinct := Fin.castSucc_ne_last _
  keep := {
    spin := S.old.spin
    spin_injective := S.old.spin_injective
    vertex := S.old.vertex
    vertex_key := S.old.vertex_key
    point := S.old.point
    point_injective := S.old.point_injective
    keep_vertex := S.old.keep_vertex
    same_time := S.old.same_time
    legality := S.old.legality
    ancestry := S.old.ancestry
    terminals := S.old.terminals }
  exhaustive := by
    intro j
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast j =>
      rcases S.exhaust j with ⟨a,rfl⟩ | rfl
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr (Or.inl rfl)

theorem twoExits_marks : AppendMarks S.twoExits [] := ⟨rfl, (List.append_nil _).symm⟩

end FutureStem
end SKUpper.SourceConstruction
end

section
namespace SKUpper.SourceConstruction

theorem Promotion.future_of_after {k : ℕ} {H : HistoryTree k} (D : Trial)
    (b : AddressChoice H.vertices) (w : ℝ) (hb : legalChoice D H.skeleton b)
    (P : Promotion H (choiceAddress D H.skeleton b)) {B : AddressedAppend P.after}
    (h : FutureGeometry D P.after (P.imageChoice D b) w B) : FutureGeometry D H b w (P.append B) := by
  obtain ⟨v,z,hv,ho,ht,hn,hp,e₁,e₂,ed,only,hm⟩ := h
  have eb := P.imageChoice_address D b hb
  refine ⟨v,z,(congrArg B.keep.point eb.symm).trans hv,fun a ha => ho _ (P.keep.legality _ ha),ht,hn,hp,
    P.freshExit B e₁,P.freshExit B e₂,ed,P.only B (List.mem_singleton_self _) ?_,P.appendMarks B ?_⟩
  · simpa only [List.map_cons,List.map_nil, ← eb, Promotion.append] using only
  · rw [P.nextMark,P.imageChoice_mark] at hm
    exact hm

end SKUpper.SourceConstruction
end

namespace SKUpper.W.K_marked_chosen_source_charts_edd85edd7cd6
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open SKUpper.Marked SKUpper.SourceConstruction
open scoped Classical BigOperators ENNReal

private theorem measurable_extendedMean (D : Trial) : Measurable (extendedMean D) := by
  classical
  have anchorClosed : IsClosed (clockAnchors D) :=
    (((freeMeasure D).isClosed_support.isCompact).image continuous_subtype_val).isClosed.union
      ((finite_singleton (1 : ℝ)).insert 0).isClosed
  have anchorMeasurable : Measurable (anchorMean D) := by
    have overlapMeasurable :
        Measurable (fun x : ℝ => expectedSelfOverlap D (projIcc 0 1 zero_le_one x)) :=
      ((QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N)
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp continuous_projIcc).measurable
    unfold anchorMean
    exact Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const
      (Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const overlapMeasurable)
  have leftMono : Monotone (fun q : Level => sSup (clockAnchors D ∩ Iic (q : ℝ))) := by
    intro a b hab
    change (a : ℝ) ≤ (b : ℝ) at hab
    have bound : BddAbove (clockAnchors D ∩ Iic (b : ℝ)) :=
      ⟨b, fun _ hx => hx.2⟩
    have nonempty : (clockAnchors D ∩ Iic (a : ℝ)).Nonempty :=
      ⟨0, by simp [clockAnchors], a.property.1⟩
    apply csSup_le_csSup bound nonempty
    exact fun x hx => ⟨hx.1, hx.2.trans hab⟩
  have rightMono : Monotone (fun q : Level => sInf (clockAnchors D ∩ Ici (q : ℝ))) := by
    intro a b hab
    change (a : ℝ) ≤ (b : ℝ) at hab
    have bound : BddBelow (clockAnchors D ∩ Ici (a : ℝ)) :=
      ⟨a, fun _ hx => hx.2⟩
    have nonempty : (clockAnchors D ∩ Ici (b : ℝ)).Nonempty :=
      ⟨1, by simp [clockAnchors], b.property.2⟩
    apply csInf_le_csInf bound nonempty
    exact fun x hx => ⟨hx.1, hab.trans hx.2⟩
  have left := leftMono.measurable
  have right := rightMono.measurable
  have level : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  unfold extendedMean
  exact Measurable.ite (level anchorClosed.measurableSet) (anchorMeasurable.comp level)
    ((anchorMeasurable.comp left).add
      (((level.sub left).div (right.sub left)).mul
        ((anchorMeasurable.comp right).sub (anchorMeasurable.comp left))))

private theorem measurable_probeClock (D : Trial) (ζ : SourceParameters) (i) :
    Measurable ((twoProbeRow D ζ).clock i) := by
  unfold twoProbeRow
  dsimp only
  refine (measurable_subtype_coe.const_mul _).add ?_
  split_ifs <;> first | exact measurable_const | exact (measurable_extendedMean D).const_mul _

private theorem measurable_cdf (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe

private theorem measurable_freeQuantile (D : Trial) : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private theorem rawKernel {I : Type} [MeasurableSpace I] {m d : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Measurable (R.clock i)) (q : I → ℕ → Level)
    (hq : ∀ j, Measurable (fun i => q i j)) (T : FiniteTerminalGenealogy d) :
    ∃ K : Kernel I (RawSample m T), IsSFiniteKernel K ∧ ∀ i, K i = rawLaw R (q i) T := by
  letI : SFinite (rowRoot R) := by unfold rowRoot; infer_instance
  obtain ⟨k,hk,ek⟩ := scheduledContinuation R hc q hq T
  let next := k.comap (fun z : I × Couplings m => (z.1,z.2,0)) (by fun_prop)
  let K := Kernel.const I (rowRoot R) ⊗ₖ next
  refine ⟨K, inferInstance, fun i => ?_⟩
  dsimp only [K]
  rw [Kernel.compProd_apply_eq_compProd_sectR,measure_compProd_eq_bind_record,Kernel.const_apply,rawLaw]
  congr 1
  funext g
  rw [Kernel.sectR_apply,show next (i,g) = k (i,g,0) from rfl,ek]

private theorem measurable_originalTest_on_schedule {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (ζ : SourceParameters) (G : OriginalTree k) (P : SourceTest D k)
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun x => q x j))
    (hs : ∀ x, Antitone (q x) ∧ q x 0 = 1 ∧ q x G.depth = 0) :
    Measurable (fun x => originalTestValue D ζ {G with level := q x, schedule := hs x} P) := by
  obtain ⟨K, hK, eK⟩ := rawKernel (twoProbeRow D ζ) (measurable_probeClock D ζ) q hq G.tree
  let Z (x : RawSample ((D.N-1)+2) G.tree) := P (fun i => spinAt (G.labels i) x.2)
  have hZ : Measurable Z := (measurable_of_countable P).comp (Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)
  change Measurable (fun x => ∫ y, Z y ∂(rawLaw (twoProbeRow D ζ) (q x) G.tree))
  simp_rw [← eK]
  exact (hZ.stronglyMeasurable.integral_kernel (κ := K)).measurable

set_option maxHeartbeats 1200000 in

private theorem measurable_graftValue_on_schedule {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (ζ : Fin 2 → Level) (color : Fin 2)
    (G : Graft k) (P : (Fin k → Configuration ((D.N - 1) + 2)) → ℝ)
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun i => q i j))
    (hSchedule : ∀ i, Antitone (q i) ∧ q i 0 = 1 ∧ q i G.depth = 0) :
    Measurable (fun i => graftValue D ζ color { G with level := q i, schedule := hSchedule i } P) := by
  let n := D.N - 1
  let m := n + 2
  let R := twoProbeRow D ζ
  let site : Fin m := ⟨n + color.val, by omega⟩
  let spin (a : SpinAddress G.tree) (y : RawSample m G.tree) : Configuration m := spinAt a y.2
  let rest (s t : Configuration m) : ℝ :=
    overlap n (fun i => s ⟨i.val, by omega⟩) (fun i => t ⟨i.val, by omega⟩)
  let sign (s : Configuration m) : ℝ := Paper.spinSign (s site)
  let meetIndex := observationCommonLevel G.tree G.first G.second
  let Z (z : I × RawSample m G.tree) : ℝ :=
    P (fun i => spin (G.original i) z.2) *
      (sign (spin G.first z.2) * sign (spin G.second z.2)) *
      (rest (spin G.first z.2) (spin G.second z.2) - extendedMean D (q z.1 meetIndex))
  have hspin (a : SpinAddress G.tree) : Measurable (fun z : I × RawSample m G.tree => spin a z.2) :=
    (measurable_observationLeafSpin G.tree a).comp measurable_snd.snd
  have htest : Measurable (fun z : I × RawSample m G.tree => P (fun i => spin (G.original i) z.2)) :=
    (measurable_of_countable P).comp (Measurable.of_eval fun i => hspin (G.original i))
  have hsign (a : SpinAddress G.tree) :
      Measurable (fun z : I × RawSample m G.tree => sign (spin a z.2)) :=
    (measurable_of_countable sign).comp (hspin a)
  have hrest : Measurable (fun z : I × RawSample m G.tree => rest (spin G.first z.2) (spin G.second z.2)) :=
    (measurable_of_countable (Function.uncurry rest)).comp ((hspin G.first).prodMk (hspin G.second))
  have hmean := (measurable_extendedMean D).comp ((hq meetIndex).comp
    (measurable_fst : Measurable (Prod.fst : I × RawSample m G.tree → I)))
  have hZ : Measurable Z := (htest.mul ((hsign G.first).mul (hsign G.second))).mul (hrest.sub hmean)
  obtain ⟨K, hK, eK⟩ := rawKernel R (measurable_probeClock D ζ) q hq G.tree
  change Measurable (fun i => ∫ y, Z (i,y) ∂rawLaw R (q i) G.tree)
  simp_rw [← eK]
  exact (hZ.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

private theorem measurable_independentPairGraftValue (D : Trial) (ζ : Fin 2 → Level) (color : Fin 2) :
    Measurable (fun w =>
      graftValue D ζ color
        (pairGraft (IndependentGenealogy.pair (freeQuantile D w) w).history.original) (fun _ => 1)) := by
  let q (w : ℝ) := IndependentGenealogy.schedule (freeQuantile D w)
  let hs (w : ℝ) : Antitone (q w) :=
    (IndependentGenealogy.pair (freeQuantile D w) w).native.choose
  let orig (w : ℝ) : OriginalTree 2 :=
    ⟨2, IndependentGenealogy.tree, q w, ⟨hs w, rfl, rfl⟩, IndependentGenealogy.labels⟩
  have he (w : ℝ) : (IndependentGenealogy.pair (freeQuantile D w) w).history.original = orig w :=
    (IndependentGenealogy.pair (freeQuantile D w) w).native.choose_spec
  have hq (j : ℕ) : Measurable (fun w => q w j) := by
    match j with
    | 0 => exact measurable_const
    | 1 => exact QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
    | j + 2 => exact measurable_const
  simp_rw [he]
  exact measurable_graftValue_on_schedule D ζ color (pairGraft (orig 0)) (fun _ => 1) q hq
    (fun w => ⟨hs w, rfl, rfl⟩)

private def chartSchedule (tie : Bool) (z : ProtectedIndex) : ℕ → Level :=
  protectedSchedule (if tie = true then z.val.2 else z.val.1) z.val.2

private theorem measurable_chartSchedule (tie : Bool) (j : ℕ) :
    Measurable (fun z => chartSchedule tie z j) := by
  have hp : Measurable (fun z : ProtectedIndex => z.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hq : Measurable (fun z : ProtectedIndex => z.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  match j with
  | 0 => exact measurable_const
  | 1 =>
    cases tie with
    | false => exact hp
    | true => exact hq
  | 2 => exact hq
  | j+3 => exact measurable_const

private def protectedTerminal (D : Trial) (Z : SourceTest D 4)
    (x : RawSample ((D.N-1)+2) protectedTree) : ℝ :=
  Z (fun i => spinAt (ProtectedGenealogy.labels i) x.2)

private theorem measurable_protectedTerminal (D : Trial) (Z : SourceTest D 4) :
    Measurable (protectedTerminal D Z) :=
  (measurable_of_countable Z).comp (Measurable.of_eval fun i =>
    (measurable_observationLeafSpin protectedTree (ProtectedGenealogy.labels i)).comp measurable_snd)

private theorem protectedValue_eq_scheduled (D : Trial) (Z : SourceTest D 4)
    (ζ : SourceParameters) (tie : Bool) (z : ProtectedIndex) :
    (protectedFactor D Z z tie).value ζ =
      ∫ x, protectedTerminal D Z x ∂rawLaw (twoProbeRow D ζ) (chartSchedule tie z) protectedTree := by
  have ht := ProtectedGenealogy.tiedHistory_original ProtectedGenealogy.labels z.property.1
    (z.property.2.1.trans_lt z.property.2.2)
    ((protectedSchedule_antitone_iff z.val.2 z.val.2).2 le_rfl)
  cases tie with
  | true =>
    simp only [protectedFactor, true_or, dite_true, RawTreeTest.value, ht]
    rfl
  | false =>
    by_cases hz : z.val.1 = z.val.2
    · rw [← protectedFactor_at_tie D Z z hz]
      simp only [protectedFactor, true_or, dite_true, RawTreeTest.value, ht, chartSchedule,
        Bool.false_eq_true, ite_false, hz]
      rfl
    · have hp : z.val.2 < z.val.1 := lt_of_le_of_ne z.property.2.1 (Ne.symm hz)
      have hs := ProtectedGenealogy.strictHistory_original ProtectedGenealogy.labels z.property.1
        hp z.property.2.2 ((protectedSchedule_antitone_iff z.val.1 z.val.2).2 z.property.2.1)
      simp only [protectedFactor, Bool.false_eq_true, hz, or_false, dite_false, RawTreeTest.value, hs]
      rfl

private theorem measurable_protectedFactor_value (D : Trial) (Z : SourceTest D 4)
    (ζ : SourceParameters) (tie : Bool) :
    Measurable (fun z => (protectedFactor D Z z tie).value ζ) := by
  simp_rw [protectedValue_eq_scheduled]
  obtain ⟨K, hK, he⟩ := rawKernel (twoProbeRow D ζ) (measurable_probeClock D ζ)
    (chartSchedule tie) (measurable_chartSchedule tie) protectedTree
  simp_rw [← he]
  exact ((measurable_protectedTerminal D Z).stronglyMeasurable.integral_kernel (κ := K)).measurable

private theorem measurable_protectedJet_nil {D : Trial} (A : SourceChoices D) (Z : SourceTest D 4)
    (ζ : SourceParameters) :
    Measurable (protectedJet A Z (fun _ => 1) ζ []) := by
  have he : protectedJet A Z (fun _ => 1) ζ [] = fun z =>
      (protectedFactor D Z z true).value ζ - (protectedFactor D Z z false).value ζ := by
    funext z
    simp only [protectedJet, sourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, one_mul]
  rw [he]
  change Measurable ((fun z => (protectedFactor D Z z true).value ζ) -
    (fun z => (protectedFactor D Z z false).value ζ))
  exact (measurable_protectedFactor_value D Z ζ true).sub (measurable_protectedFactor_value D Z ζ false)

private theorem legal_point {D : Trial} {k : ℕ} {H : HistoryTree k}
    {b : AddressChoice H.vertices} (h : legalChoice D H.skeleton b) :
    legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact h.2

private def promoteAt {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (h : legalAddress H.skeleton a) (hn : a.2 ≠ H.skeleton.level a.1) : Promotion H a :=
  Subdivision.nativePromotion H a (h.resolve_left hn).1 (h.resolve_left hn).2

private def oldFreshOn {k : ℕ} (D : Trial) (H : HistoryTree k) (i : Fin k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  by_cases ha : a.2 = H.skeleton.level a.1
  · exact StructuralGraft.oldFreshAtVertex H a.1 i b
  · let p := promoteAt H a (legal_point hb) ha
    exact p.append (StructuralGraft.oldFreshAtVertex p.after p.inserted i (choiceAt p.inserted b))

private theorem oldFreshOn_geometry {k : ℕ} (D : Trial) (H : HistoryTree k) (i : Fin k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    OldFreshGeometry D H i b (oldFreshOn D H i b hb) := by
  classical
  let a := choiceAddress D H.skeleton b
  dsimp only [oldFreshOn]
  split
  next ha =>
    exact StructuralGraft.oldFreshAtVertex_geometry H a.1 D i b (Prod.ext rfl ha)
  next ha =>
    let p := promoteAt H a (legal_point hb) ha
    let b' := choiceAt p.inserted b
    have eqp := promoted_choice D H b p hb
    let B := StructuralGraft.oldFreshAtVertex p.after p.inserted i b'
    obtain ⟨v,hv,hfirst,exit,only,marks⟩ := StructuralGraft.oldFreshAtVertex_geometry
      p.after p.inserted D i b' (eqp.trans p.position)
    refine ⟨v,(congrArg B.keep.point eqp.symm).trans hv,?_,p.freshExit B exit,?_,?_⟩
    · change B.first = B.keep.spin (p.keep.spin i)
      rw [p.spin i]
      exact hfirst
    · apply p.only B (List.mem_singleton_self _)
      simp only [List.map_cons, List.map_nil]
      change OnlyAppendVertices B [p.keep.point (choiceAddress D H.skeleton b)] _
      rw [← eqp]
      exact only
    · apply p.appendMarks B
      simpa only [b',p.nextMark,choiceAt_mark, Promotion.append, B] using marks

private def sameOn {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  by_cases ha : a.2 = H.skeleton.level a.1
  · exact StructuralGraft.sameAtVertex H a.1 b
  · let p := promoteAt H a (legal_point hb) ha
    exact p.append (StructuralGraft.sameAtVertex p.after p.inserted (choiceAt p.inserted b))

private theorem sameOn_geometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    SameGeometry D H b (sameOn D H b hb) := by
  classical
  let a := choiceAddress D H.skeleton b
  dsimp only [sameOn]
  split
  next ha => exact StructuralGraft.sameAtVertex_geometry H a.1 D b (Prod.ext rfl ha)
  next ha =>
    let p := promoteAt H a (legal_point hb) ha
    let b' := choiceAt p.inserted b
    have eqp := promoted_choice D H b p hb
    let B := StructuralGraft.sameAtVertex p.after p.inserted b'
    obtain ⟨v,hv,e₁,e₂,distinct,only,marks⟩ := StructuralGraft.sameAtVertex_geometry
      p.after p.inserted D b' (eqp.trans p.position)
    refine ⟨v,(congrArg B.keep.point eqp.symm).trans hv,p.freshExit B e₁,p.freshExit B e₂,distinct,?_,?_⟩
    · apply p.only B (List.mem_singleton_self _)
      simp only [List.map_cons, List.map_nil]
      change OnlyAppendVertices B [p.keep.point (choiceAddress D H.skeleton b)] _
      rw [← eqp]
      exact only
    · apply p.appendMarks B
      simpa only [b',p.nextMark,choiceAt_mark, Promotion.append, B] using marks

private def separateAtFirst {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hc : legalChoice D H.skeleton c) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  let d := choiceAddress D H.skeleton c
  by_cases he : d.2 = H.skeleton.level d.1
  · exact StructuralGraft.separateAtVertices H a.1 d.1 b c
  · let p := promoteAt H d (legal_point hc) he
    exact p.append (StructuralGraft.separateAtVertices p.after (p.imageChoice D b |> choiceAddress D p.after.skeleton |>.1)
      p.inserted (p.imageChoice D b) (p.imageChoice D c))

private theorem separateAtFirst_geometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (he : (choiceAddress D H.skeleton b).2 = H.skeleton.level (choiceAddress D H.skeleton b).1) :
    SeparateGeometry D H b c (separateAtFirst D H b c hc) := by
  classical
  let a := choiceAddress D H.skeleton b
  let d := choiceAddress D H.skeleton c
  dsimp only [separateAtFirst]
  split
  next h => exact StructuralGraft.separateAtVertices_geometry H a.1 D d.1 b c (Prod.ext rfl he) (Prod.ext rfl h)
  next h =>
    let p := promoteAt H d (legal_point hc) h
    have hea : choiceAddress D H.skeleton b = (a.1,H.skeleton.level a.1) := Prod.ext rfl he
    have ea : choiceAddress D p.after.skeleton (p.imageChoice D b) =
        (p.keep.vertex a.1,p.after.skeleton.level (p.keep.vertex a.1)) :=
      (p.imageChoice_address D b hb).trans ((congrArg p.keep.point hea).trans (p.keep.keep_vertex _))
    let e := choiceAddress D p.after.skeleton (p.imageChoice D b)
    have hvertex : e.2 = p.after.skeleton.level e.1 := by simp only [e,ea]
    exact p.separate_of_after D b c hb hc (by simp [d])
      (StructuralGraft.separateAtVertices_geometry p.after e.1 D p.inserted
        (p.imageChoice D b) (p.imageChoice D c) (Prod.ext rfl hvertex)
        ((p.imageChoice_address D c hc).trans p.position))

private def separateOn {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hc : legalChoice D H.skeleton c) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  by_cases ha : a.2 = H.skeleton.level a.1
  · exact separateAtFirst D H b c hc
  · let p := promoteAt H a (legal_point hb) ha
    exact p.append (separateAtFirst D p.after (p.imageChoice D b) (p.imageChoice D c)
      (p.imageChoice_legal D c hc))

private theorem separateOn_geometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c) :
    SeparateGeometry D H b c (separateOn D H b c hb hc) := by
  classical
  dsimp only [separateOn]
  split
  next h => exact separateAtFirst_geometry D H b c hb hc h
  next h =>
    let p := promoteAt H (choiceAddress D H.skeleton b) (legal_point hb) h
    have e := (p.imageChoice_address D b hb).trans p.position
    have he : (choiceAddress D p.after.skeleton (p.imageChoice D b)).2 =
        p.after.skeleton.level (choiceAddress D p.after.skeleton (p.imageChoice D b)).1 := by rw [e]
    exact p.separate_of_after D b c hb hc (by simp)
      (separateAtFirst_geometry D p.after _ _ (p.imageChoice_legal D b hb) (p.imageChoice_legal D c hc) he)

private def makeStem {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices+1)) (q : Level) (hi : H.skeleton.level i < q) :
    FutureStem H i q := by
  let J := StructuralGraft.history H i
  let K := StructuralGraft.keep H i
  let l := Fin.last k
  let t := J.skeleton.terminal l
  let A := H.skeleton.attachTerminal i
  have hi1 : H.skeleton.level i ≠ 1 :=
    (lt_of_lt_of_le hi (show q ≤ 1 from q.property.2)).ne
  have hx := A.exit
  rw [ite_eq_right hi1] at hx
  have hpar : J.skeleton.parent t = K.vertex i := hx.1
  have hlev : J.skeleton.level (K.vertex i) = H.skeleton.level i := A.keepLevel i
  have tend : J.skeleton.level t = 1 := J.skeleton.ends l
  have offarm (r : Level) (a : TreeAddress H.vertices) : K.point a ≠ (t,r) :=
    fun he => hx.2.1 a.1 (congrArg Prod.fst he.symm)
  have toff : OffImage K t := fun b _ => offarm _ b
  have tn : t ≠ 0 := SourceConstruction.nonroot_of_pos J.skeleton (tend.symm ▸ (show (0 : ℝ) < 1 by norm_num))
  have hsel : ∀ j, (∃ a, K.spin a = j) ∨ j = l := by
    intro j
    induction j using Fin.lastCases with
    | last => exact Or.inr rfl
    | cast a => exact Or.inl ⟨a,rfl⟩
  by_cases hq : q = 1
  · refine ⟨J,K,l,fun j => Fin.castSucc_ne_last j,hsel,t,tend.trans hq.symm,toff,tn,hpar,
      fun _ => rfl,fun he => (he hq).elim,?_⟩
    intro j
    rcases A.allVertices j with h | e
    · exact Or.inl h
    · exact Or.inr (Or.inl e)
  have hlow : J.skeleton.level (J.skeleton.parent t) < q := hpar ▸ hlev.symm ▸ hi
  have hhigh : q < J.skeleton.level t := tend.symm ▸ lt_of_le_of_ne q.property.2 hq
  let P := Subdivision.nativePromotion J (t,q) hlow hhigh
  let F := composeKeep K P.keep
  have hp : legalAddress J.skeleton (t,q) := Or.inr ⟨hlow,hhigh⟩
  have ptime : P.after.skeleton.level P.inserted = q := by
    have h := P.keep.same_time (t,q) hp
    rw [P.position] at h
    exact h
  have poff : OffImage F P.inserted := by
    intro b hb he
    exact offarm q b (P.keep.point_injective _ _ (K.legality b hb) hp (he.trans P.position.symm))
  have pterm : P.after.skeleton.terminal (P.keep.spin l) = P.keep.vertex t := (P.keep.terminals l).symm
  refine ⟨P.after,F,P.keep.spin l,fun j he => Fin.castSucc_ne_last j (P.keep.spin_injective he),?_,
    P.inserted,ptime,poff,SourceConstruction.nonroot_of_pos _ (ptime.symm ▸ lt_of_le_of_lt (H.skeleton.level i).property.1 hi),
    P.parents.1.trans (congrArg P.keep.vertex hpar),fun he => (hq he).elim,?_,?_⟩
  · intro j
    rcases hsel j with ⟨a,ha⟩ | rfl
    · exact Or.inl ⟨a,(congrArg P.keep.spin ha).trans (P.spin j)⟩
    · exact Or.inr (P.spin l).symm
  · intro _
    rw [pterm]
    exact ⟨SourceConstruction.nonroot_of_pos _ (by
      have he := P.keep.same_time (t,J.skeleton.level t) (Or.inl rfl)
      rw [P.keep.keep_vertex,tend] at he
      change P.after.skeleton.level (P.keep.vertex t) = 1 at he
      rw [he]
      exact (show (0 : ℝ) < 1 by norm_num)),P.parents.2, OffImage.map P.keep toff⟩
  · intro j
    rcases P.vertices j with ⟨b,hb⟩ | e
    · rcases A.allVertices b with ⟨c,hc⟩ | hc
      · exact Or.inl ⟨c,(congrArg P.keep.vertex hc).trans hb⟩
      · exact Or.inr (Or.inr (hb.symm.trans ((congrArg P.keep.vertex hc).trans pterm.symm)))
    · exact Or.inr (Or.inl e)

private def stemAppend {k : ℕ} {H : HistoryTree k} {i : Fin (H.vertices+1)} {q : Level}
    (S : FutureStem H i q) (b : AddressChoice H.vertices) (w : ℝ) : AddressedAppend H :=
  StructuralGraft.attachRankMarks S.twoExits S.twoExits_marks b (.inr (i,w))
    (S.graft.vertex (S.keep.vertex i)) (S.graft.vertex S.fork)

variable {k : ℕ} {H : HistoryTree k} {i : Fin (H.vertices+1)} {q : Level} in
variable (S : FutureStem H i q) in
include S in
private theorem stemAppend_geometry (D : Trial) (b : AddressChoice H.vertices) (w : ℝ)
    (hb : choiceAddress D H.skeleton b = (i,H.skeleton.level i)) (hw : q = freeQuantile D w) :
    FutureGeometry D H b w (stemAppend S b w) := by
  let K := S.graft
  let A := S.after.skeleton.attachTerminal S.fork
  let v := K.vertex (S.keep.vertex i)
  let z := K.vertex S.fork
  let t := S.after.skeleton.terminal S.fresh
  let c : AddressChoice H.vertices := .inr (i,w)
  let B := StructuralGraft.attachRankMarks S.twoExits S.twoExits_marks b c v z
  have tz : B.after.skeleton.level z = q := (A.keepLevel _).trans S.time
  have rootmap : K.vertex 0 = 0 := S.after.skeleton.attachTerminal_keep_root S.fork
  have inj := keep_vertex_injective K
  have lold : B.after.skeleton.terminal B.first = K.vertex t := A.keepOld S.fresh
  have marks := StructuralGraft.attachRankMarks_marks S.twoExits S.twoExits_marks b c v z
  have hf : FreshExit B z B.first := by
    refine ⟨fun j e => S.fresh_spin j (Fin.castSucc_inj.mp e),?_⟩
    change (if B.after.skeleton.level z = 1 then _ else _)
    by_cases hq : q = 1
    · rw [ite_eq_left (tz.trans hq)]
      exact lold.trans (congrArg K.vertex (S.exitAtOne hq))
    · rw [ite_eq_right (fun h => hq (tz.symm.trans h))]
      obtain ⟨ht,hp,ho⟩ := S.exitBeforeOne hq
      rw [lold]
      exact ⟨fun h => ht (inj (h.trans rootmap.symm)),
        (S.after.skeleton.attachTerminal_keep_parent S.fork t).trans (congrArg K.vertex hp),OffImage.map K ho⟩
  let E := StructuralGraft.oldFresh S.after S.fork S.fresh
  obtain ⟨u,hu,_,hsecond,ho,_⟩ := StructuralGraft.oldFresh_geometry S.after S.fork S.fresh
  have eu : u = z := (congrArg Prod.fst ((E.keep.keep_vertex _).symm.trans hu)).symm
  subst u
  have hs : FreshExit B z B.second := by
    refine ⟨fun j => Fin.castSucc_ne_last _,?_⟩
    by_cases he : B.after.skeleton.level z = 1
    · have he' : E.after.skeleton.level z = 1 := he
      have h := hsecond.2
      rw [ite_eq_left he'] at h
      rw [ite_eq_left he]
      exact h
    · have he' : E.after.skeleton.level z ≠ 1 := he
      have h := hsecond.2
      rw [ite_eq_right he'] at h
      rw [ite_eq_right he]
      exact ⟨h.1,h.2.1,fun a ha => h.2.2 _ (S.keep.legality a ha)⟩
  refine ⟨v,z,?_,OffImage.map K S.off,tz.trans hw,fun h => S.nonroot (inj (h.trans rootmap.symm)),
    (S.after.skeleton.attachTerminal_keep_parent S.fork S.fork).trans (congrArg K.vertex S.parent),
    hf,hs,?_,?_,marks⟩
  · rw [hb]
    exact B.keep.keep_vertex _
  · intro e
    by_cases he : B.after.skeleton.level z = 1
    · exact ⟨rfl,he⟩
    · have hq := hs.2
      rw [ite_eq_right he] at hq

      have h := hsecond.2
      have he' : E.after.skeleton.level z ≠ 1 := he
      rw [ite_eq_right he'] at h
      exact (h.2.2 (t,S.after.skeleton.level t) (Or.inl rfl)
        ((E.keep.keep_vertex t).trans (congrArg (fun j => (j,E.after.skeleton.level j)) (lold.symm.trans e)))).elim
  · intro j
    rcases A.allVertices j with ⟨a,ha⟩ | h
    · rcases S.vertices a with ⟨x,hx⟩ | hx | hx
      · exact Or.inl ⟨x,(congrArg K.vertex hx).trans ha⟩
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl (ha.symm.trans (congrArg K.vertex hx)))))
      · exact Or.inr (Or.inr (by
          rw [ha.symm]
          exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl ((congrArg K.vertex hx).trans lold.symm)))) ))
    · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h))))))

private def futureOn {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (w : ℝ) (hb : legalChoice D H.skeleton b)
    (ht : (choiceAddress D H.skeleton b).2 < freeQuantile D w) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  by_cases ha : a.2 = H.skeleton.level a.1
  · exact stemAppend (makeStem H a.1 (freeQuantile D w) (ha ▸ ht)) b w
  · let p := promoteAt H a (legal_point hb) ha
    have he := p.keep.same_time _ (legal_point hb)
    rw [p.position] at he
    exact p.append (stemAppend (makeStem p.after p.inserted (freeQuantile D w) (he.trans_lt ht))
      (p.imageChoice D b) w)

private theorem futureOn_geometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (w : ℝ) (hb : legalChoice D H.skeleton b)
    (ht : (choiceAddress D H.skeleton b).2 < freeQuantile D w) :
    FutureGeometry D H b w (futureOn D H b w hb ht) := by
  classical
  dsimp only [futureOn]
  split
  next ha => exact stemAppend_geometry _ D b w (Prod.ext rfl ha) rfl
  next ha =>
    let p := promoteAt H (choiceAddress D H.skeleton b) (legal_point hb) ha
    exact p.future_of_after D b w hb
      (stemAppend_geometry _ D _ w ((p.imageChoice_address D b hb).trans p.position) rfl)

private def firstSpin : {d : ℕ} → (T : FiniteTerminalGenealogy d) → SpinAddress T
  | _, .leaf => ()
  | _, .advance T => firstSpin T
  | _, .fork T _ => Sum.inl (firstSpin T)

private theorem history_pos {k : ℕ} (H : HistoryTree k) : 0 < k :=
  Nat.zero_lt_of_lt (H.original.labels.symm (firstSpin H.original.tree)).isLt

private def chooseSource (D : Trial) : SourceChoices D := by
  classical
  intro k H
  let fallback := StructuralGraft.oldFresh H 0 ⟨0,history_pos H⟩
  exact {
    oldPair := reusePair H
    oldFresh := fun i b => if hb : legalChoice D H.skeleton b then oldFreshOn D H i b hb else fallback
    same := fun b => if hb : legalChoice D H.skeleton b then sameOn D H b hb else fallback
    separate := fun b c => if h : legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c then
      separateOn D H b c h.1 h.2 else fallback
    branch := fun b w => if h : legalChoice D H.skeleton b ∧ w ∈ Ioo 0 (1-D.s) ∧
        (choiceAddress D H.skeleton b).2 < freeQuantile D w then
      futureOn D H b w h.1 h.2.2 else fallback
    independent := independentPairHistory D }

private theorem chooseSource_geometry (D : Trial) (k : ℕ) (H : HistoryTree k) :
    CanonicalAppendGeometry (chooseSource D k H) := by
  classical
  refine ⟨reusePair_geometry H, ?_, ?_, ?_, ?_, fun w _ => independentPairGeometry D w⟩
  · intro i b hb
    change OldFreshGeometry D H i b ((chooseSource D k H).oldFresh i b)
    simpa [chooseSource, hb] using oldFreshOn_geometry D H i b hb
  · intro b c hb hc
    change SeparateGeometry D H b c ((chooseSource D k H).separate b c)
    simpa [chooseSource, hb, hc] using separateOn_geometry D H b c hb hc
  · intro b hb
    change SameGeometry D H b ((chooseSource D k H).same b)
    simpa [chooseSource, hb] using sameOn_geometry D H b hb
  · intro b w hb hw ht
    change FutureGeometry D H b w ((chooseSource D k H).branch b w)
    simpa [chooseSource, hb, hw.1, hw.2, ht] using futureOn_geometry D H b w hb ht

private theorem measurable_cover {I B C : Type} [MeasurableSpace I] [MeasurableSpace B]
    [Countable C] {f : I → B} (s : C → Set I) (hs : ∀ c, MeasurableSet (s c))
    (hc : ∀ x, ∃ c, x ∈ s c) (hf : ∀ c, Measurable (fun x : s c => f x)) : Measurable f := by
  intro t ht
  have he : f ⁻¹' t = ⋃ c, Subtype.val '' ((fun x : s c => f x) ⁻¹' t) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun hx => let ⟨c, hc⟩ := hc x; ⟨c, hc, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  rw [he]
  exact MeasurableSet.iUnion (fun c => (hs c).subtype_image (hf c ht))

private theorem measurable_fibers {I B C : Type} [MeasurableSpace I] [MeasurableSpace B]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {f : I → B}
    {g : I → C} (hg : Measurable g) (hf : ∀ c : C, Measurable (fun x : {x | g x = c} => f x)) :
    Measurable f :=
  measurable_cover (fun c => {x | g x = c}) (fun c => hg (measurableSet_singleton c))
    (fun x => ⟨g x, rfl⟩) hf

private theorem measurable_choice_finite {I B : Type} [MeasurableSpace I] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {p : I → B → Prop}
    (hp : ∀ i, ∃ b, p i b) (hm : ∀ b, MeasurableSet {i | p i b}) :
    Measurable (fun i => (hp i).choose) := by
  classical
  letI : MeasurableSpace (Set B) := ⊤
  haveI : MeasurableSingletonClass (Set B) := ⟨fun _ => trivial⟩
  have hs : Measurable (fun i => {b | p i b}) := by
    apply measurable_to_countable'
    intro s
    have he : {i | {b | p i b} = s} = ⋂ b : B, {i | p i b ↔ b ∈ s} := by
      ext i
      simp [Set.ext_iff]
    change MeasurableSet {i | {b | p i b} = s}
    rw [he]
    apply MeasurableSet.iInter
    intro b
    by_cases hb : b ∈ s
    · simpa only [hb, iff_true] using hm b
    · simp only [hb, iff_false]
      exact (hm b).compl
  apply measurable_fibers hs
  intro s
  by_cases h : Nonempty {i // {b | p i b} = s}
  · let i := h.some
    have heq : (fun j : {x | {b | p x b} = s} => (hp j).choose) = fun _ => (hp i).choose := by
      funext j
      have hpred : p j = p i := by
        funext b
        exact congrArg (fun u : Set B => b ∈ u) (j.property.trans i.property.symm)
      exact congrArg (fun (t : {f : B → Prop // ∃ b, f b}) => t.2.choose)
        (show (⟨p j, hp j⟩ : {f : B → Prop // ∃ b, f b}) = ⟨p i, hp i⟩ from Subtype.ext hpred)
    rw [heq]
    exact measurable_const
  · letI : IsEmpty {x | {b | p x b} = s} := not_nonempty_iff.mp h
    exact measurable_of_empty _

private inductive TreeCode
  | leaf
  | advance : TreeCode → TreeCode
  | fork : TreeCode → TreeCode → TreeCode
  deriving Countable

private def treeCode {d : ℕ} (T : FiniteTerminalGenealogy d) : TreeCode :=
  match T with
  | .leaf => .leaf
  | .advance U => .advance (treeCode U)
  | .fork U V => .fork (treeCode U) (treeCode V)
termination_by structural T

private def decodeTree : TreeCode → Option (Σ d, FiniteTerminalGenealogy d)
  | .leaf => some ⟨0, .leaf⟩
  | .advance u => (decodeTree u).map (fun ⟨d, U⟩ => ⟨d+1, .advance U⟩)
  | .fork u v => do
    let ⟨d, U⟩ ← decodeTree u
    let ⟨e, V⟩ ← decodeTree v
    if h : e = d then some ⟨d, .fork U (h ▸ V)⟩ else none

private theorem decode_treeCode {d : ℕ} (T : FiniteTerminalGenealogy d) :
    decodeTree (treeCode T) = some ⟨d, T⟩ := by
  induction T with
  | leaf => rfl
  | advance T ih => simp [treeCode, decodeTree, ih]
  | fork T U ihT ihU => simp [treeCode, decodeTree, ihT, ihU]

private instance (d : ℕ) : Countable (FiniteTerminalGenealogy d) := by
  refine Function.Injective.countable (f := treeCode) ?_
  intro u v h
  have he := congrArg decodeTree h
  rw [decode_treeCode, decode_treeCode] at he
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2

private instance {d : ℕ} (T : FiniteTerminalGenealogy d) : Finite (SpinAddress T) := by
  induction T with
  | leaf => exact inferInstanceAs (Finite Unit)
  | advance _ ih => exact ih
  | fork T U ihT ihU => exact inferInstanceAs (Finite (SpinAddress T ⊕ SpinAddress U))

private instance {d : ℕ} (T : FiniteTerminalGenealogy d) : Finite (FiniteCascadeRecordVertex T) := by
  induction T with
  | leaf =>
    refine Finite.of_injective (fun _ => ()) ?_
    intro a b _
    cases a
    cases b
    rfl
  | advance T ih =>
    let f : FiniteCascadeRecordVertex (.advance T) → Option (FiniteCascadeRecordVertex T)
      | .root _ => none
      | .child v => some v
    refine Finite.of_injective f ?_
    intro a b e
    cases a <;> cases b <;> simp_all [f]
  | fork T U ihT ihU =>
    let f : FiniteCascadeRecordVertex (.fork T U) →
        Option (FiniteCascadeRecordVertex T ⊕ FiniteCascadeRecordVertex U)
      | .root _ => none
      | .left v => some (.inl v)
      | .right v => some (.inr v)
    refine Finite.of_injective f ?_
    intro a b e
    cases a <;> cases b <;> simp_all [f]

private abbrev NativeShape (k : ℕ) :=
  Σ d, Σ T : FiniteTerminalGenealogy d, Fin k ≃ SpinAddress T

private abbrev GraftShape (k : ℕ) :=
  Σ d, Σ T : FiniteTerminalGenealogy d, (Fin k → SpinAddress T) × SpinAddress T × SpinAddress T

private instance (k : ℕ) : MeasurableSpace (NativeShape k) := ⊤
private instance (k : ℕ) : MeasurableSingletonClass (NativeShape k) := ⟨fun _ => trivial⟩
private instance (k : ℕ) : MeasurableSpace (GraftShape k) := ⊤
private instance (k : ℕ) : MeasurableSingletonClass (GraftShape k) := ⟨fun _ => trivial⟩

private def nativeShape {k : ℕ} (G : OriginalTree k) : NativeShape k :=
  ⟨G.depth, G.tree, G.labels⟩

private def graftShape {k : ℕ} (G : Graft k) : GraftShape k :=
  ⟨G.depth, G.tree, G.original, G.first, G.second⟩

private theorem native_retime_eq {k : ℕ} (G H : OriginalTree k) (e : nativeShape G = nativeShape H)
    (hs : Antitone G.level ∧ G.level 0 = 1 ∧ G.level H.depth = 0) :
    {H with level := G.level, schedule := hs} = G := by
  cases G
  cases H
  simp only [nativeShape, Sigma.mk.inj_iff, heq_eq_eq] at e
  obtain ⟨rfl, h⟩ := e
  simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

private theorem graft_retime_eq {k : ℕ} (G H : Graft k) (e : graftShape G = graftShape H)
    (hs : Antitone G.level ∧ G.level 0 = 1 ∧ G.level H.depth = 0) :
    {H with level := G.level, schedule := hs} = G := by
  cases G
  cases H
  simp only [graftShape, Sigma.mk.inj_iff, heq_eq_eq] at e
  obtain ⟨rfl, h⟩ := e
  simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

private theorem measurable_native_value {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (ζ : SourceParameters) (P : SourceTest D k) (G : I → OriginalTree k)
    (hn : Measurable (nativeShape ∘ G)) (hq : ∀ j, Measurable (fun x => (G x).level j)) :
    Measurable (fun x => originalTestValue D ζ (G x) P) := by
  apply measurable_fibers (g := fun x => nativeShape (G x)) hn
  intro s
  by_cases h : Nonempty {x // nativeShape (G x) = s}
  · let i := h.some
    let H := G i
    have he (x : {x // nativeShape (G x) = s}) : nativeShape (G x) = nativeShape H :=
      x.property.trans i.property.symm
    let hs (x : {x // nativeShape (G x) = s}) :
        Antitone (G x).level ∧ (G x).level 0 = 1 ∧ (G x).level H.depth = 0 :=
      ⟨(G x).schedule.1, (G x).schedule.2.1, by rw [← show (G x).depth = H.depth from congrArg Sigma.fst (he x)]; exact (G x).schedule.2.2⟩
    have hx : (fun x : {x | nativeShape (G x) = s} => originalTestValue D ζ (G x) P) =
        fun x : {x | nativeShape (G x) = s} => originalTestValue D ζ {H with level := (G x).level, schedule := hs x} P :=
      funext fun (x : {x | nativeShape (G x) = s}) => congrArg (fun a => originalTestValue D ζ a P) (native_retime_eq (G x) H (he x) (hs x)).symm
    rw [hx]
    exact measurable_originalTest_on_schedule D ζ H P _ (fun j => (hq j).comp measurable_subtype_coe) hs
  · letI : IsEmpty {x | nativeShape (G x) = s} := not_nonempty_iff.mp h
    exact measurable_of_empty _

private theorem measurable_graft_value {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (ζ : SourceParameters) (P : SourceTest D k) (color : Fin 2) (G : I → Graft k)
    (hn : Measurable (graftShape ∘ G)) (hq : ∀ j, Measurable (fun x => (G x).level j)) :
    Measurable (fun x => graftValue D ζ color (G x) P) := by
  apply measurable_fibers (g := fun x => graftShape (G x)) hn
  intro s
  by_cases h : Nonempty {x // graftShape (G x) = s}
  · let i := h.some
    let H := G i
    have he (x : {x // graftShape (G x) = s}) : graftShape (G x) = graftShape H :=
      x.property.trans i.property.symm
    let hs (x : {x // graftShape (G x) = s}) :
        Antitone (G x).level ∧ (G x).level 0 = 1 ∧ (G x).level H.depth = 0 :=
      ⟨(G x).schedule.1, (G x).schedule.2.1, by rw [← show (G x).depth = H.depth from congrArg Sigma.fst (he x)]; exact (G x).schedule.2.2⟩
    have hx : (fun x : {x | graftShape (G x) = s} => graftValue D ζ color (G x) P) =
        fun x : {x | graftShape (G x) = s} => graftValue D ζ color {H with level := (G x).level, schedule := hs x} P :=
      funext fun (x : {x | graftShape (G x) = s}) => congrArg (fun a => graftValue D ζ color a P) (graft_retime_eq (G x) H (he x) (hs x)).symm
    rw [hx]
    exact measurable_graftValue_on_schedule D ζ color H P _
      (fun j => (hq j).comp measurable_subtype_coe) hs
  · letI : IsEmpty {x | graftShape (G x) = s} := not_nonempty_iff.mp h
    exact measurable_of_empty _

private def vertexIndex {k : ℕ} (H : HistoryTree k) (j : ℕ) : Fin (H.vertices+1) :=
  ⟨min j H.vertices, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem vertexIndex_val {k : ℕ} (H : HistoryTree k) (j : Fin (H.vertices+1)) :
    vertexIndex H j.val = j := Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))

private def vertexLevel {k : ℕ} (H : HistoryTree k) (j : ℕ) : Level :=
  H.skeleton.level (vertexIndex H j)

private def pointData {k : ℕ} (H : HistoryTree k) (p : List FieldStep) : ℕ × Level :=
  ((H.contraction.point p).1.val, (H.contraction.point p).2)

private structure HistoryChart {I : Type} [MeasurableSpace I] {k : ℕ}
    (H : I → HistoryTree k) : Prop where
  native : Measurable (fun x => nativeShape (H x).original)
  schedule : ∀ j, Measurable (fun x => (H x).original.level j)
  size : Measurable (fun x => (H x).vertices)
  vertex : ∀ j, Measurable (fun x => vertexLevel (H x) j)
  point : ∀ p, Measurable (fun x => pointData (H x) p)

private theorem HistoryChart.comp {I J : Type} [MeasurableSpace I] [MeasurableSpace J] {k : ℕ}
    {H : J → HistoryTree k} (hH : HistoryChart H) {f : I → J} (hf : Measurable f) :
    HistoryChart (H ∘ f) :=
  ⟨hH.native.comp hf, fun j => (hH.schedule j).comp hf, hH.size.comp hf,
    fun j => (hH.vertex j).comp hf, fun p => (hH.point p).comp hf⟩

private theorem HistoryChart.const {I : Type} [MeasurableSpace I] {k : ℕ}
    (H : HistoryTree k) : HistoryChart (fun _ : I => H) :=
  ⟨measurable_const, fun _ => measurable_const, measurable_const,
    fun _ => measurable_const, fun _ => measurable_const⟩

private theorem measurable_at {I C B : Type} [MeasurableSpace I] [MeasurableSpace C]
    [Countable C] [MeasurableSingletonClass C] [MeasurableSpace B] {a : I → C}
    (ha : Measurable a) {g : C → I → B} (hg : ∀ j, Measurable (g j)) :
    Measurable (fun x => g (a x) x) := by
  apply measurable_fibers ha
  intro c
  have he : (fun x : {x | a x = c} => g (a x) x) = fun x : {x | a x = c} => g c x := by
    funext x
    rw [x.property]
  rw [he]
  exact (hg c).comp measurable_subtype_coe

private theorem HistoryChart.vertex_at {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    Measurable (fun x => (H x).skeleton.level (a x)) := by
  have h := measurable_at ha hH.vertex
  simpa only [vertexLevel, vertexIndex_val] using h

private def codeAddress {v : ℕ} (a : TreeAddress v) : ℕ × Level := (a.1.val, a.2)

private theorem subdivide_point_code {v : ℕ} (i : Fin (v+1)) (q : Level) (b : TreeAddress v) :
    codeAddress (Subdivision.point i q b) =
      (if b.1.val = i.val ∧ b.2 ≤ q then i.val
       else if b.1.val < i.val then b.1.val else b.1.val+1, b.2) := by
  unfold Subdivision.point codeAddress
  by_cases h : b.1.val = i.val ∧ b.2 ≤ q
  · rw [if_pos h, if_pos (show b.1 = i ∧ b.2 ≤ q from ⟨Fin.ext h.1, h.2⟩)]
    rfl
  · rw [if_neg h, if_neg (show ¬ (b.1 = i ∧ b.2 ≤ q) from
      fun hd => h ⟨congrArg Fin.val hd.1, hd.2⟩)]
    by_cases hl : b.1.castSucc < i.castSucc
    · rw [if_pos (show b.1.val < i.val from hl)]
      apply Prod.ext
      · change (i.castSucc.succAbove b.1).val = b.1.val
        exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt _ _ hl)
      · rfl
    · rw [if_neg (show ¬ b.1.val < i.val from hl)]
      apply Prod.ext
      · change (i.castSucc.succAbove b.1).val = b.1.val+1
        exact congrArg Fin.val (Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hl))
      · rfl

private def divideShape {k : ℕ} (s : NativeShape k) (n : ℕ) : NativeShape k :=
  if hn : n < s.1 then ⟨s.1+1, Subdivision.splitTree s.2.1 ⟨n,hn⟩,
    s.2.2.trans (Subdivision.spinEquiv s.2.1 ⟨n,hn⟩)⟩ else s

private def cutWitness {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) :
    ∃ n : Fin H.original.depth, H.original.level (n.val+1) < a.2 ∧ a.2 ≤ H.original.level n.val :=
  Subdivision.exists_cut H.original.level
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact (H.skeleton.level _).property.1.trans_lt lo)

private theorem measurable_cut {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H)
    {a : (x : I) → TreeAddress (H x).vertices} (ha : Measurable (fun x => (a x).2))
    (lo : ∀ x, (H x).skeleton.level ((H x).skeleton.parent (a x).1) < (a x).2) :
    Measurable (fun x => ((cutWitness (H x) (a x) (lo x)).choose).val) := by
  apply measurable_to_countable'
  intro n
  change MeasurableSet {x | ((cutWitness (H x) (a x) (lo x)).choose).val = n}
  have he : {x | ((cutWitness (H x) (a x) (lo x)).choose).val = n} =
      {x | (H x).original.level (n+1) < (a x).2 ∧ (a x).2 ≤ (H x).original.level n} := by
    ext x
    let e := cutWitness (H x) (a x) (lo x)
    change e.choose.val = n ↔ (H x).original.level (n+1) < (a x).2 ∧ (a x).2 ≤ (H x).original.level n
    constructor
    · intro h
      simpa only [h] using e.choose_spec
    · intro h
      rcases lt_trichotomy e.choose.val n with hl | he | hr
      · exact ((h.2.trans ((H x).original.schedule.1 (Nat.succ_le_of_lt hl))).not_gt e.choose_spec.1).elim
      · exact he
      · exact ((e.choose_spec.2.trans ((H x).original.schedule.1 (Nat.succ_le_of_lt hr))).not_gt h.1).elim
  rw [he]
  exact (measurableSet_lt (hH.schedule (n+1)) ha).inter (measurableSet_le (α := Level) ha (hH.schedule n))

private theorem promote_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H)
    {a : (x : I) → TreeAddress (H x).vertices} (ha : Measurable (fun x => (a x).1.val))
    (hq : Measurable (fun x => (a x).2))
    (lo : ∀ x, (H x).skeleton.level ((H x).skeleton.parent (a x).1) < (a x).2)
    (hi : ∀ x, (a x).2 < (H x).skeleton.level (a x).1) :
    HistoryChart (fun x => (Subdivision.nativePromotion (H x) (a x) (lo x) (hi x)).after) := by
  let cut (x : I) := (cutWitness (H x) (a x) (lo x)).choose
  have hcut := measurable_cut hH hq lo
  let E (x : I) := Subdivision.promotion (H x) (a x) (lo x) (hi x)
    (Subdivision.nativeContraction (H x) (a x) (lo x) (hi x) (cut x)
      (cutWitness (H x) (a x) (lo x)).choose_spec.1 (cutWitness (H x) (a x) (lo x)).choose_spec.2)
  change HistoryChart (fun x => (E x).after)
  refine ⟨?_, ?_, (measurable_of_countable Nat.succ).comp hH.size, ?_, ?_⟩
  · have e (x : I) : nativeShape (E x).after.original =
        divideShape (nativeShape (H x).original) (cut x).val := by
      unfold divideShape
      rw [dite_eq_left (show (cut x).val < (nativeShape (H x).original).1 from (cut x).isLt)]
      rfl
    simp_rw [e]
    exact (measurable_of_countable (Function.uncurry divideShape)).comp (hH.native.prodMk hcut)
  · intro j
    change Measurable (fun x => Subdivision.splitSchedule (H x).original.level (cut x).val (a x).2 j)
    apply measurable_fibers hcut
    intro n
    have e : (fun x : {x | (cut x).val = n} =>
        Subdivision.splitSchedule (H x).original.level (cut x).val (a x).2 j) =
        fun x : {x | (cut x).val = n} => Subdivision.splitSchedule (H x).original.level n (a x).2 j := by
      funext x
      rw [x.property]
    rw [e]
    unfold Subdivision.splitSchedule
    split_ifs
    · exact (hH.schedule j).comp measurable_subtype_coe
    · exact hq.comp measurable_subtype_coe
    · exact (hH.schedule (j-1)).comp measurable_subtype_coe
  · intro j
    let get (v i : ℕ) := min j (v+1)
    have hget : Measurable (fun x => get (H x).vertices (a x).1.val) :=
      (measurable_of_countable (Function.uncurry get)).comp (hH.size.prodMk ha)
    have hbranch : MeasurableSet {x | get (H x).vertices (a x).1.val = (a x).1.val} :=
      measurableSet_eq_fun hget ha
    let old (x : I) := if get (H x).vertices (a x).1.val < (a x).1.val
      then get (H x).vertices (a x).1.val else get (H x).vertices (a x).1.val - 1
    have hold : Measurable old :=
      (measurable_of_countable (fun p : ℕ × ℕ => if p.1 < p.2 then p.1 else p.1-1)).comp (hget.prodMk ha)
    have hm : Measurable (fun x =>
        if get (H x).vertices (a x).1.val = (a x).1.val then (a x).2 else vertexLevel (H x) (old x)) :=
      Measurable.ite hbranch hq (measurable_at hold hH.vertex)
    convert hm using 1
    funext x
    let pivot := Subdivision.pivot (a x).1
    let cur : Fin ((H x).vertices+2) := vertexIndex (E x).after j
    change Subdivision.level (H x).skeleton (a x).1 (a x).2 cur =
      if cur.val = (a x).1.val then (a x).2 else vertexLevel (H x) (old x)
    rcases eq_or_ne cur pivot with hc | h
    · rw [hc, if_pos (show pivot.val = (a x).1.val from rfl)]
      exact Subdivision.level_pivot _ _ _
    · obtain ⟨i, ei⟩ := Fin.exists_succAbove_eq h
      have hn : (pivot.succAbove i).val ≠ (a x).1.val :=
        fun e => Fin.ne_succAbove pivot i (Fin.ext e.symm)
      have hi' : old x = i.val := by
        change (if cur.val < (a x).1.val then cur.val else cur.val - 1) = i.val
        rw [← ei]
        by_cases hlt : i.castSucc < pivot
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          change (if i.val < (a x).1.val then i.val else i.val-1) = i.val
          exact if_pos hlt
        · have hnot : ¬ i.succ.val < (a x).1.val :=
            not_lt_of_ge (le_of_lt ((le_of_not_gt hlt).trans_lt Fin.castSucc_lt_succ))
          rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]
          rw [if_neg hnot] <;> exact Nat.add_sub_cancel _ _
      rw [← ei, if_neg hn, hi', vertexLevel, vertexIndex_val]
      exact Subdivision.level_keep _ _ _ _

  · intro p
    let v (x : I) := (H x).original.depth - ((cut x).val+1)
    have hv : Measurable v := (measurable_of_countable (fun p : ℕ × ℕ => p.1-(p.2+1))).comp
      (((measurable_of_countable (Sigma.fst : NativeShape k → ℕ)).comp hH.native).prodMk hcut)
    apply measurable_fibers hv
    intro s
    let b (x : {x | v x = s}) := pointData (H x) (Subdivision.undouble s p)
    have hb : Measurable b := (hH.point (Subdivision.undouble s p)).comp measurable_subtype_coe
    let c (x : {x | v x = s}) := if p.count .advance = s+1 then (b x |>.1, (a x).2) else b x
    have hq' : Measurable (fun x : {x | v x = s} => (a x).2) := hq.comp measurable_subtype_coe
    have hc : Measurable c := by
      by_cases he : p.count .advance = s+1
      · simp only [c, if_pos he]
        exact hb.fst.prodMk hq'
      · simp only [c, if_neg he]
        exact hb
    let t (x : {x | v x = s}) := (a x).1.val
    have ht : Measurable t := ha.comp measurable_subtype_coe
    have flag := (measurableSet_eq_fun hc.fst ht).inter (measurableSet_le (α := Level) hc.snd hq')
    have hr : Measurable (fun x : {x | v x = s} =>
        (if (c x).1 = t x ∧ (c x).2 ≤ (a x).2 then t x
         else if (c x).1 < t x then (c x).1 else (c x).1 + 1, (c x).2)) :=
      (Measurable.ite flag ht ((measurable_of_countable (fun z : ℕ × ℕ =>
        if z.1 < z.2 then z.1 else z.1+1)).comp (hc.fst.prodMk ht))).prodMk hc.snd
    convert hr using 1
    funext x
    have e : Subdivision.skip (cut x) = s := x.property
    unfold pointData
    change codeAddress (Subdivision.contractedPoint (H x) (a x) (cut x) p) = _
    unfold Subdivision.contractedPoint
    rw [e, subdivide_point_code]
    by_cases hf : p.count .advance = s+1 <;> simp only [c, b, t, pointData, hf, ite_true, ite_false]

private instance : Finite FieldStep := by
  refine Finite.of_injective (fun x : FieldStep => (match x with
    | .advance => (0 : Fin 3)
    | .left => 1
    | .right => 2)) ?_
  intro a b e
  cases a <;> cases b <;> first | rfl | contradiction

private instance : MeasurableSpace (List FieldStep) := ⊤
private instance : MeasurableSingletonClass (List FieldStep) := ⟨fun _ => trivial⟩

private theorem nativeCursor_via {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1))
    (s : NativeShape k) (e : nativeShape H.original = s) :
    ∃ v : FiniteCascadeRecordVertex s.2.1,
      pointData H (nativeVertexPath v) = (a.val, H.skeleton.level a) := by
  subst s
  exact ⟨H.nativeCursor a, congrArg codeAddress (H.nativeCursor_point a)⟩

private theorem nativeCursorPath_eq {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1))
    (s : NativeShape k) (e : nativeShape H.original = s) :
    nativeVertexPath (H.nativeCursor a) = nativeVertexPath (nativeCursor_via H a s e).choose := by
  subst s
  unfold HistoryTree.nativeCursor
  apply congrArg nativeVertexPath
  have hpred : (fun v : FiniteCascadeRecordVertex H.original.tree =>
      H.contraction.point (nativeVertexPath v) = (a, H.skeleton.level a)) =
      fun v => pointData H (nativeVertexPath v) = (a.val, H.skeleton.level a) := by
    funext v
    apply propext
    constructor
    · exact congrArg codeAddress
    · intro h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun z : ℕ × Level => z.2) h)
  let P := {p : FiniteCascadeRecordVertex H.original.tree → Prop // ∃ v, p v}
  let lhs : P := ⟨_, H.exists_nativeCursor a⟩
  let rhs : P := ⟨_, nativeCursor_via H a _ rfl⟩
  exact congrArg (fun p : P => p.2.choose) (show lhs = rhs from Subtype.ext hpred)

private theorem measurable_cursorPath {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    Measurable (fun x => nativeVertexPath ((H x).nativeCursor (a x))) := by
  apply measurable_fibers hH.native
  intro s
  let V := FiniteCascadeRecordVertex s.2.1
  letI : Fintype V := Fintype.ofFinite V
  letI : MeasurableSpace V := ⊤
  letI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  let J := {x | nativeShape (H x).original = s}
  let p (x : J) (v : V) := pointData (H x) (nativeVertexPath v) =
    ((a x).val, (H x).skeleton.level (a x))
  have hm (v : V) : MeasurableSet {x : J | p x v} :=
    measurableSet_eq_fun ((hH.point _).comp measurable_subtype_coe)
      ((ha.prodMk (hH.vertex_at ha)).comp measurable_subtype_coe)
  have hs (x : J) : ∃ v, p x v := nativeCursor_via (H x) (a x) s x.property
  have he : (fun x : J => nativeVertexPath ((H x).nativeCursor (a x))) =
      fun x => nativeVertexPath (hs x).choose :=
    funext fun x => nativeCursorPath_eq (H x) (a x) s x.property
  rw [he]
  exact (measurable_of_countable nativeVertexPath).comp (measurable_choice_finite hs hm)

private def cursorFromPath {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) :
    FiniteCascadeRecordVertex T := (nativeVertexAt T p).getD (.root T)

private theorem cursorFromPath_path {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : cursorFromPath T (nativeVertexPath v) = v := by
  rw [cursorFromPath, nativeVertexAt_path]
  rfl

private def growShape {k : ℕ} (s : NativeShape k) (p : List FieldStep) : NativeShape (k+1) :=
  let v := cursorFromPath s.2.1 p
  ⟨s.1, finiteCascadeVertexGraft v,
    ((finSuccEquiv' (Fin.last k)).trans (Equiv.optionCongr s.2.2)).trans (appendEquiv v)⟩

private theorem append_native {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    Measurable (fun x => nativeShape ((H x).appendOriginalAt (a x))) := by
  have he (x : I) : nativeShape ((H x).appendOriginalAt (a x)) =
      growShape (nativeShape (H x).original) (nativeVertexPath ((H x).nativeCursor (a x))) := by
    dsimp only [growShape, nativeShape]
    rw [cursorFromPath_path]
    rfl
  simp_rw [he]
  exact (measurable_of_countable (Function.uncurry growShape)).comp
    (hH.native.prodMk (measurable_cursorPath hH ha))

private theorem attach_keep_val {k v : ℕ} (T : MarkedSkeleton v k) (a i : Fin (v+1)) :
    ((T.attachTerminal a).keep i).val = i.val := by
  let P (A : MarkedSkeleton.TerminalAttachment T a) : Prop := (A.keep i).val = i.val
  change P (T.attachTerminal a)
  unfold MarkedSkeleton.attachTerminal
  by_cases e : T.level a = 1
  · rw [dite_eq_left e]; rfl
  · rw [dite_eq_right e]; rfl

private theorem keep_index_val {k : ℕ} (H : HistoryTree k) (a i : Fin (H.vertices+1)) :
    ((StructuralGraft.keep H a).vertex i).val = i.val :=
  attach_keep_val H.skeleton a i

private theorem fresh_terminal_val {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) :
    ((StructuralGraft.history H a).skeleton.terminal (Fin.last k)).val =
      if H.skeleton.level a = 1 then a.val else H.vertices+1 := by
  let P (A : MarkedSkeleton.TerminalAttachment H.skeleton a) :=
    (A.after.terminal (Fin.last k)).val
  change P (H.skeleton.attachTerminal a) = _
  unfold MarkedSkeleton.attachTerminal
  by_cases e : H.skeleton.level a = 1
  · rw [dite_eq_left e, if_pos e]
    simp [P, MarkedSkeleton.appendGibbs]
  · rw [dite_eq_right e, if_neg e]
    simp only [P, MarkedSkeleton.appendArm, Fin.lastCases_last]
    rfl

private theorem append_size_eq {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) :
    (StructuralGraft.history H a).vertices =
      if H.skeleton.level a = 1 then H.vertices else H.vertices+1 := by
  change (H.skeleton.attachTerminal a).vertices = _
  unfold MarkedSkeleton.attachTerminal
  split <;> simp_all

private theorem append_vertex_eq {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) (j : ℕ) :
    vertexLevel (StructuralGraft.history H a) j =
      if H.skeleton.level a = 1 ∨ j ≤ H.vertices then vertexLevel H j else 1 := by
  by_cases e : H.skeleton.level a = 1
  · rw [if_pos (Or.inl e)]
    let P (A : MarkedSkeleton.TerminalAttachment H.skeleton a) :=
      A.after.level ⟨min j A.vertices, Nat.lt_succ_of_le (min_le_right _ _)⟩
    change P (H.skeleton.attachTerminal a) = _
    unfold MarkedSkeleton.attachTerminal
    rw [dite_eq_left e]
    rfl
  · have el : H.skeleton.level a < 1 := lt_of_le_of_ne (H.skeleton.level a).property.2 e
    by_cases h : j ≤ H.vertices
    · rw [if_pos (Or.inr h)]
      let w : Fin (H.vertices+1) := ⟨j, Nat.lt_succ_of_le h⟩
      have hi : vertexIndex (StructuralGraft.history H a) j = (StructuralGraft.keep H a).vertex w := by
        apply Fin.ext
        simp only [vertexIndex, append_size_eq, if_neg e, keep_index_val, w,
          min_eq_left (h.trans (Nat.le_succ _))]
      rw [vertexLevel, hi]
      exact (H.skeleton.attachTerminal a).keepLevel w |>.trans
        (congrArg H.skeleton.level (Fin.ext (min_eq_left h).symm))
    · rw [if_neg (fun hd => hd.elim e h)]
      have hi : vertexIndex (StructuralGraft.history H a) j =
          (StructuralGraft.history H a).skeleton.terminal (Fin.last k) := by
        apply Fin.ext
        simp only [vertexIndex, append_size_eq, fresh_terminal_val, if_neg e,
          min_eq_right (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))]
      rw [vertexLevel, hi]
      exact (StructuralGraft.history H a).skeleton.ends _

private instance : MeasurableSpace (Option (List FieldStep)) := ⊤
private instance : MeasurableSingletonClass (Option (List FieldStep)) := ⟨fun _ => trivial⟩

private instance : MeasurableSpace (ℕ ⊕ Option (List FieldStep)) := ⊤
private instance : MeasurableSingletonClass (ℕ ⊕ Option (List FieldStep)) := ⟨fun _ => trivial⟩

private def growPointCode {k : ℕ} (s : NativeShape k) (p r : List FieldStep) :
    ℕ ⊕ (Option (List FieldStep)) :=
  let v := cursorFromPath s.2.1 p
  if h : ∃ n, r = graftFreshPath v n then .inl (v.depth-h.choose)
  else if r = p then .inr none
  else .inr (some (if h : ∃ u, r = graftOldPath v u then h.choose else []))

private theorem append_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    HistoryChart (fun x => StructuralGraft.history (H x) (a x)) := by
  have hlevel := hH.vertex_at ha
  have hOne := measurableSet_eq_fun hlevel (measurable_const (a := (1 : Level)))
  refine ⟨append_native hH ha, hH.schedule, ?_, ?_, ?_⟩
  · simp_rw [append_size_eq]
    exact Measurable.ite hOne hH.size ((measurable_of_countable Nat.succ).comp hH.size)
  · intro j
    simp_rw [append_vertex_eq]
    have hj : MeasurableSet {x | j ≤ (H x).vertices} := measurableSet_le measurable_const hH.size
    exact Measurable.ite (hOne.union hj) (hH.vertex j) measurable_const
  · intro r
    let code (x : I) := growPointCode (nativeShape (H x).original)
      (nativeVertexPath ((H x).nativeCursor (a x))) r
    have hcode : Measurable code := (measurable_of_countable (fun z : NativeShape k × List FieldStep =>
      growPointCode z.1 z.2 r)).comp (hH.native.prodMk (measurable_cursorPath hH ha))
    let J (x : I) := StructuralGraft.history (H x) (a x)
    have hterminal : Measurable (fun x => ((J x).skeleton.terminal (Fin.last k)).val) := by
      simp_rw [J, fresh_terminal_val]
      exact Measurable.ite hOne ha ((measurable_of_countable Nat.succ).comp hH.size)
    let φ : (ℕ ⊕ Option (List FieldStep)) → I → ℕ × Level
      | .inl n => fun x =>
        (if (H x).original.level n = (H x).skeleton.level (a x) then (a x).val
          else ((J x).skeleton.terminal (Fin.last k)).val, (H x).original.level n)
      | .inr none => fun x => ((a x).val, (H x).skeleton.level (a x))
      | .inr (some p) => fun x => pointData (H x) p
    have hφ (c) : Measurable (φ c) := by
      rcases c with n | (_ | p)
      · exact (Measurable.ite (measurableSet_eq_fun (hH.schedule n) hlevel) ha hterminal).prodMk
          (hH.schedule n)
      · exact ha.prodMk hlevel
      · exact hH.point p
    have he : (fun x => pointData (J x) r) = fun x => φ (code x) x := by
      funext x
      change codeAddress (StructuralGraft.point (H x) (a x) r) = _
      dsimp only [code, growPointCode, nativeShape]
      rw [cursorFromPath_path]
      dsimp only [StructuralGraft.point]
      by_cases hf : ∃ n, r = graftFreshPath ((H x).nativeCursor (a x)) n
      · rw [dite_eq_left hf, dite_eq_left hf]
        dsimp only [φ, MarkedSkeleton.attachTerminalFreshPoint]
        split <;> simp_all only [codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val] <;> rfl
      · rw [dite_eq_right hf, dite_eq_right hf]
        by_cases hs : r = nativeVertexPath ((H x).nativeCursor (a x))
        · simp only [ite_eq_left hs, φ, codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val]
        · rw [ite_eq_right hs, ite_eq_right hs]
          by_cases ho : ∃ u, r = graftOldPath ((H x).nativeCursor (a x)) u
          · simp only [dite_eq_left ho, φ, codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val,
              pointData]
          · simp only [dite_eq_right ho, φ, codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val,
              pointData]
    rw [he]
    exact measurable_at hcode hφ

private structure GraftChart {I : Type} [MeasurableSpace I] {k : ℕ}
    (G : I → Graft k) : Prop where
  shape : Measurable (fun x => graftShape (G x))
  level : ∀ j, Measurable (fun x => (G x).level j)

private theorem GraftChart.restrictCases {I : Type} [MeasurableSpace I] {k : ℕ}
    {G : I → Graft k} {s : Set I} (hs : MeasurableSet s)
    (ha : GraftChart (fun x : s => G x))
    (hb : GraftChart (fun x : (sᶜ : Set I) => G x)) : GraftChart G :=
  ⟨measurable_of_restrict_of_restrict_compl hs ha.shape hb.shape,
    fun j => measurable_of_restrict_of_restrict_compl hs (ha.level j) (hb.level j)⟩

private def graftFromNative {k l : ℕ} (s : NativeShape l) (i : Fin k → Fin l) (a b : Fin l) :
    GraftShape k := ⟨s.1, s.2.1, s.2.2 ∘ i, s.2.2 a, s.2.2 b⟩

private theorem graft_chart_from {I : Type} [MeasurableSpace I] {k l : ℕ}
    {G : I → Graft k} {J : I → HistoryTree l} (hJ : HistoryChart J)
    (i : Fin k → Fin l) (a b : Fin l)
    (hs : ∀ x, graftShape (G x) = graftFromNative (nativeShape (J x).original) i a b)
    (hq : ∀ x j, (G x).level j = (J x).original.level j) : GraftChart G := by
  constructor
  · simp_rw [hs]
    exact (measurable_of_countable (fun s => graftFromNative s i a b)).comp hJ.native
  · intro j
    simp_rw [hq]
    exact hJ.schedule j

private theorem oldFresh_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) (i : Fin k) :
    GraftChart (fun x => addressedGraft (StructuralGraft.oldFresh (H x) (a x) i)) :=
  graft_chart_from (append_chart hH ha) Fin.castSucc i.castSucc (Fin.last k) (fun _ => rfl) (fun _ _ => rfl)

private theorem separate_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a b : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) (hb : Measurable (fun x => (b x).val)) :
    GraftChart (fun x => addressedGraft (StructuralGraft.separate (H x) (a x) (b x))) := by
  have hc : Measurable (fun x => ((StructuralGraft.keep (H x) (a x)).vertex (b x)).val) := by
    simp_rw [keep_index_val]
    exact hb
  exact graft_chart_from (append_chart (append_chart hH ha) hc) (Fin.castSucc ∘ Fin.castSucc)
    (Fin.last k).castSucc (Fin.last (k+1)) (fun _ => rfl) (fun _ _ => rfl)

private theorem oldPair_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) (i j : Fin k) (h : i ≠ j) :
    GraftChart (fun x => addressedGraft (reusePair (H x) i j h)) :=
  graft_chart_from hH id i j (fun _ => rfl) (fun _ _ => rfl)

private theorem addressedGraft_promotion {k : ℕ} {H : HistoryTree k} {a : TreeAddress H.vertices}
    (p : Promotion H a) (B : AddressedAppend p.after) :
    addressedGraft (p.append B) = addressedGraft B := by
  simp only [addressedGraft, Promotion.append, Function.comp_apply, p.spin]
  rfl

private theorem promoted_address_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} {a b : (x : I) → TreeAddress (H x).vertices}
    (ha : Measurable (fun x => codeAddress (a x))) (hb : Measurable (fun x => codeAddress (b x)))
    (h : ∀ x, legalAddress (H x).skeleton (a x))
    (hn : ∀ x, (a x).2 ≠ (H x).skeleton.level (a x).1) :
    Measurable (fun x => codeAddress ((promoteAt (H x) (a x) (h x) (hn x)).keep.point (b x))) := by
  let f (z : ℕ × ℕ) := if z.2 < z.1 then z.2 else z.2+1
  have hlt : Measurable (fun x => f ((a x).1.val, (b x).1.val)) :=
    (measurable_of_countable f).comp (ha.fst.prodMk hb.fst)
  have hs := (measurableSet_eq_fun hb.fst ha.fst).inter (measurableSet_le hb.snd ha.snd)
  have e (x : I) : codeAddress ((promoteAt (H x) (a x) (h x) (hn x)).keep.point (b x)) =
      (if (b x).1.val = (a x).1.val ∧ (b x).2 ≤ (a x).2 then (a x).1.val
        else f ((a x).1.val, (b x).1.val), (b x).2) := by
    change codeAddress (Subdivision.point (a x).1 (a x).2 (b x)) = _
    exact subdivide_point_code (a x).1 (a x).2 (b x)
  simp_rw [e]
  exact (Measurable.ite hs ha.fst hlt).prodMk hb.snd

private theorem promoteAt_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → TreeAddress (H x).vertices}
    (ha : Measurable (fun x => codeAddress (a x)))
    (h : ∀ x, legalAddress (H x).skeleton (a x))
    (hn : ∀ x, (a x).2 ≠ (H x).skeleton.level (a x).1) :
    HistoryChart (fun x => (promoteAt (H x) (a x) (h x) (hn x)).after) :=
  promote_chart hH ha.fst ha.snd (fun x => ((h x).resolve_left (hn x)).1)
    (fun x => ((h x).resolve_left (hn x)).2)

private theorem measurable_atVertex {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → TreeAddress (H x).vertices}
    (ha : Measurable (fun x => codeAddress (a x))) :
    MeasurableSet {x | (a x).2 = (H x).skeleton.level (a x).1} :=
  measurableSet_eq_fun ha.snd (hH.vertex_at ha.fst)

private theorem measurable_rankmark_image {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} {b c : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x))
    (hc : ∀ x, legalChoice D (H x).skeleton (c x))
    (hn : ∀ x, let a := choiceAddress D (H x).skeleton (b x)
      a.2 ≠ (H x).skeleton.level a.1)
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x))))
    (hC : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (c x)))) :
    let p (x : I) := promoteAt (H x) (choiceAddress D (H x).skeleton (b x)) (legal_point (hb x)) (hn x)
    Measurable (fun x => codeAddress (choiceAddress D (p x).after.skeleton ((p x).imageChoice D (c x)))) := by
  dsimp only
  simp_rw [Promotion.imageChoice_address _ _ _ (hc _)]
  exact promoted_address_chart hB hC (fun x => legal_point (hb x)) hn

private theorem oldFreshOn_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H) (i : Fin k)
    {b : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x)))) :
    GraftChart (fun x => addressedGraft (oldFreshOn D (H x) i (b x) (hb x))) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let s : Set I := {x | (a x).2 = (H x).skeleton.level (a x).1}
  apply GraftChart.restrictCases (s := s) (measurable_atVertex hH hB)
  · have e (x : s) : oldFreshOn D (H x) i (b x) (hb x) =
        StructuralGraft.oldFreshAtVertex (H x) (a x).1 i (b x) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 = (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [oldFreshOn]
      rw [dite_eq_left hx]
    simp_rw [e]
    exact oldFresh_chart (hH.comp measurable_subtype_coe) (hB.fst.comp measurable_subtype_coe) i
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (a x) (legal_point (hb x)) x.property
    have e (x : t) : addressedGraft (oldFreshOn D (H x) i (b x) (hb x)) =
        addressedGraft (StructuralGraft.oldFresh (p x).after (p x).inserted i) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 ≠ (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [oldFreshOn]
      rw [dite_eq_right hx, addressedGraft_promotion]
      rfl
    simp_rw [e]
    exact oldFresh_chart (promoteAt_chart (hH.comp measurable_subtype_coe)
      (a := fun x : t => a x) (hB.comp measurable_subtype_coe) (fun x : t => legal_point (hb x)) (fun x => x.property))
      (hB.fst.comp measurable_subtype_coe) i

private theorem sameOn_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    {b : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x)))) :
    GraftChart (fun x => addressedGraft (sameOn D (H x) (b x) (hb x))) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let s : Set I := {x | (a x).2 = (H x).skeleton.level (a x).1}
  apply GraftChart.restrictCases (s := s) (measurable_atVertex hH hB)
  · have e (x : s) : sameOn D (H x) (b x) (hb x) =
        StructuralGraft.sameAtVertex (H x) (a x).1 (b x) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 = (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [sameOn]
      rw [dite_eq_left hx]
    simp_rw [e]
    exact separate_chart (hH.comp measurable_subtype_coe)
      (hB.fst.comp measurable_subtype_coe) (hB.fst.comp measurable_subtype_coe)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (a x) (legal_point (hb x)) x.property
    have e (x : t) : addressedGraft (sameOn D (H x) (b x) (hb x)) =
        addressedGraft (StructuralGraft.separate (p x).after (p x).inserted (p x).inserted) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 ≠ (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [sameOn]
      rw [dite_eq_right hx, addressedGraft_promotion]
      rfl
    simp_rw [e]
    exact separate_chart (promoteAt_chart (hH.comp measurable_subtype_coe)
      (a := fun x : t => a x) (hB.comp measurable_subtype_coe) (fun x : t => legal_point (hb x)) (fun x => x.property))
      (hB.fst.comp measurable_subtype_coe) (hB.fst.comp measurable_subtype_coe)

private theorem separateAtFirst_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    {b c : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x)) (hc : ∀ x, legalChoice D (H x).skeleton (c x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x))))
    (hC : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (c x)))) :
    GraftChart (fun x => addressedGraft (separateAtFirst D (H x) (b x) (c x) (hc x))) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let d (x : I) := choiceAddress D (H x).skeleton (c x)
  let s : Set I := {x | (d x).2 = (H x).skeleton.level (d x).1}
  apply GraftChart.restrictCases (s := s) (measurable_atVertex hH hC)
  · have e (x : s) : addressedGraft (separateAtFirst D (H x) (b x) (c x) (hc x)) =
        addressedGraft (StructuralGraft.separate (H x) (a x).1 (d x).1) := by
      have hx : (choiceAddress D (H x).skeleton (c x)).2 = (H x).skeleton.level (choiceAddress D (H x).skeleton (c x)).1 := x.property
      dsimp only [separateAtFirst]
      rw [dite_eq_left hx]
      rfl
    simp_rw [e]
    exact separate_chart (hH.comp measurable_subtype_coe)
      (hB.fst.comp measurable_subtype_coe) (hC.fst.comp measurable_subtype_coe)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (d x) (legal_point (hc x)) x.property
    let u (x : t) := (choiceAddress D (p x).after.skeleton ((p x).imageChoice D (b x))).1
    have e (x : t) : addressedGraft (separateAtFirst D (H x) (b x) (c x) (hc x)) =
        addressedGraft (StructuralGraft.separate (p x).after (u x) (p x).inserted) := by
      have hx : (choiceAddress D (H x).skeleton (c x)).2 ≠ (H x).skeleton.level (choiceAddress D (H x).skeleton (c x)).1 := x.property
      dsimp only [separateAtFirst]
      rw [dite_eq_right hx, addressedGraft_promotion]
      rfl
    simp_rw [e]
    have hu : Measurable (fun x : t => (u x).val) :=
      (measurable_rankmark_image D (fun x : t => hc x) (fun x : t => hb x) (fun x => x.property)
        (hC.comp measurable_subtype_coe) (hB.comp measurable_subtype_coe)).fst
    exact separate_chart (promoteAt_chart (hH.comp measurable_subtype_coe)
      (a := fun x : t => d x) (hC.comp measurable_subtype_coe) (fun x : t => legal_point (hc x)) (fun x => x.property))
      hu (hC.fst.comp measurable_subtype_coe)

private theorem separateOn_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    {b c : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x)) (hc : ∀ x, legalChoice D (H x).skeleton (c x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x))))
    (hC : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (c x)))) :
    GraftChart (fun x => addressedGraft (separateOn D (H x) (b x) (c x) (hb x) (hc x))) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let s : Set I := {x | (a x).2 = (H x).skeleton.level (a x).1}
  apply GraftChart.restrictCases (s := s) (measurable_atVertex hH hB)
  · have e (x : s) : separateOn D (H x) (b x) (c x) (hb x) (hc x) =
        separateAtFirst D (H x) (b x) (c x) (hc x) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 = (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [separateOn]
      rw [dite_eq_left hx]
    simp_rw [e]
    exact separateAtFirst_chart D (hH.comp measurable_subtype_coe) (b := fun x : s => b x) (c := fun x : s => c x) (fun x : s => hb x) (fun x : s => hc x)
      (hB.comp measurable_subtype_coe) (hC.comp measurable_subtype_coe)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (a x) (legal_point (hb x)) x.property
    have e (x : t) : addressedGraft (separateOn D (H x) (b x) (c x) (hb x) (hc x)) =
        addressedGraft (separateAtFirst D (p x).after ((p x).imageChoice D (b x)) ((p x).imageChoice D (c x))
          ((p x).imageChoice_legal D (c x) (hc x))) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 ≠ (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [separateOn]
      rw [dite_eq_right hx, addressedGraft_promotion]
    simp_rw [e]
    exact separateAtFirst_chart D (promoteAt_chart (hH.comp measurable_subtype_coe)
      (a := fun x : t => a x) (hB.comp measurable_subtype_coe) (fun x : t => legal_point (hb x)) (fun x => x.property))
      (fun x => (p x).imageChoice_legal D (b x) (hb x)) (fun x => (p x).imageChoice_legal D (c x) (hc x))
      (measurable_rankmark_image D (fun x : t => hb x) (fun x : t => hb x) (fun x => x.property)
        (hB.comp measurable_subtype_coe) (hB.comp measurable_subtype_coe))
      (measurable_rankmark_image D (fun x : t => hb x) (fun x : t => hc x) (fun x => x.property)
        (hB.comp measurable_subtype_coe) (hC.comp measurable_subtype_coe))

private theorem stem_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) {q : I → Level} (hq : Measurable q)
    (hs : ∀ x, (H x).skeleton.level (a x) < q x)
    (b : (x : I) → AddressChoice (H x).vertices) (w : I → ℝ) :
    GraftChart (fun x => addressedGraft (stemAppend (makeStem (H x) (a x) (q x) (hs x)) (b x) (w x))) := by
  let J (x : I) := StructuralGraft.history (H x) (a x)
  let t (x : I) := (J x).skeleton.terminal (Fin.last k)
  have hJ : HistoryChart J := append_chart hH ha
  have ht : Measurable (fun x => (t x).val) := by
    have hle := measurableSet_eq_fun (hH.vertex_at ha) (measurable_const (a := (1 : Level)))
    simp_rw [t, J, fresh_terminal_val]
    exact Measurable.ite hle ha ((measurable_of_countable Nat.succ).comp hH.size)
  let s : Set I := {x | q x = 1}
  apply GraftChart.restrictCases (s := s) (measurableSet_eq_fun hq measurable_const)
  · let L (x : s) := StructuralGraft.history (J x) (t x)
    have hL : HistoryChart L := append_chart (hJ.comp measurable_subtype_coe) (ht.comp measurable_subtype_coe)
    apply graft_chart_from hL (Fin.castSucc ∘ Fin.castSucc) (Fin.last k).castSucc (Fin.last (k+1))
    · intro x
      dsimp only [stemAppend, makeStem]
      rw [dite_eq_left (show q x = 1 from x.property)]
      rfl
    · intro x n
      dsimp only [stemAppend, makeStem]
      rw [dite_eq_left (show q x = 1 from x.property)]
      rfl
  · let S := (sᶜ : Set I)
    let a' (x : S) : TreeAddress (J x).vertices := (t x,q x)
    have low (x : S) : (J x).skeleton.level ((J x).skeleton.parent (t x)) < q x := by
      have he : (H x).skeleton.level (a x) ≠ 1 := (hs x |>.trans_le (q x).property.2).ne
      let A := (H x).skeleton.attachTerminal (a x)
      have hx := A.exit
      rw [ite_eq_right he] at hx
      change A.after.level (A.after.parent (A.after.terminal (Fin.last k))) < q x
      rw [hx.1, A.keepLevel]
      exact hs x
    have high (x : S) : q x < (J x).skeleton.level (t x) := by
      rw [(J x).skeleton.ends]
      exact lt_of_le_of_ne (q x).property.2 x.property
    let p (x : S) := Subdivision.nativePromotion (J x) (a' x) (low x) (high x)
    have hp : HistoryChart (fun x : S => (p x).after) := promote_chart (hJ.comp measurable_subtype_coe)
      (ht.comp measurable_subtype_coe) (hq.comp measurable_subtype_coe) low high
    let L (x : S) := StructuralGraft.history (p x).after (p x).inserted
    have hL : HistoryChart L := append_chart hp (ht.comp measurable_subtype_coe)
    apply graft_chart_from hL (Fin.castSucc ∘ Fin.castSucc) (Fin.last k).castSucc (Fin.last (k+1))
    · intro x
      dsimp only [stemAppend, makeStem]
      rw [dite_eq_right (show q x ≠ 1 from x.property)]
      rfl
    · intro x n
      dsimp only [stemAppend, makeStem]
      rw [dite_eq_right (show q x ≠ 1 from x.property)]
      rfl

private theorem futureOn_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    {b : (x : I) → AddressChoice (H x).vertices} {w : I → ℝ} (hw : Measurable w)
    (hb : ∀ x, legalChoice D (H x).skeleton (b x))
    (ht : ∀ x, (choiceAddress D (H x).skeleton (b x)).2 < freeQuantile D (w x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x)))) :
    GraftChart (fun x => addressedGraft (futureOn D (H x) (b x) (w x) (hb x) (ht x))) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let s : Set I := {x | (a x).2 = (H x).skeleton.level (a x).1}
  have hq := (measurable_freeQuantile D).comp hw
  apply GraftChart.restrictCases (s := s) (measurable_atVertex hH hB)
  · have hl (x : s) : (H x).skeleton.level (a x).1 < freeQuantile D (w x) :=
      (show (a x).2 = _ from x.property) ▸ ht x
    have e (x : s) : futureOn D (H x) (b x) (w x) (hb x) (ht x) =
        stemAppend (makeStem (H x) (a x).1 (freeQuantile D (w x)) (hl x)) (b x) (w x) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 = (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [futureOn]
      rw [dite_eq_left hx]
    simp_rw [e]
    exact stem_chart (hH.comp measurable_subtype_coe) (hB.fst.comp measurable_subtype_coe)
      (hq.comp measurable_subtype_coe) hl (fun x => b x) (fun x => w x)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (a x) (legal_point (hb x)) x.property
    have hl (x : t) : (p x).after.skeleton.level (p x).inserted < freeQuantile D (w x) := by
      have h := (p x).keep.same_time _ (legal_point (hb x))
      rw [(p x).position] at h
      exact h.trans_lt (ht x)
    have e (x : t) : addressedGraft (futureOn D (H x) (b x) (w x) (hb x) (ht x)) =
        addressedGraft (stemAppend (makeStem (p x).after (p x).inserted (freeQuantile D (w x)) (hl x))
          ((p x).imageChoice D (b x)) (w x)) := by
      have hx : (choiceAddress D (H x).skeleton (b x)).2 ≠ (H x).skeleton.level (choiceAddress D (H x).skeleton (b x)).1 := x.property
      dsimp only [futureOn]
      rw [dite_eq_right hx, addressedGraft_promotion]
    simp_rw [e]
    exact stem_chart (promoteAt_chart (hH.comp measurable_subtype_coe)
      (a := fun x : t => a x) (hB.comp measurable_subtype_coe) (fun x : t => legal_point (hb x)) (fun x => x.property))
      (hB.fst.comp measurable_subtype_coe) (hq.comp measurable_subtype_coe) hl
      (fun x => (p x).imageChoice D (b x)) (fun x => w x)

private def castChoice {v w : ℕ} (e : v = w) (b : AddressChoice w) : AddressChoice v :=
  e.symm ▸ b

private theorem cast_choiceAddress {v k : ℕ} (D : Trial) (H : HistoryTree k)
    (e : H.vertices = v) (b : AddressChoice v) :
    codeAddress (choiceAddress D H.skeleton (castChoice e b)) =
      codeAddress (choiceAddress D (e ▸ H.skeleton) b) := by
  cases e
  rfl

private theorem cast_legalChoice {v k : ℕ} (D : Trial) (H : HistoryTree k)
    (e : H.vertices = v) (b : AddressChoice v) :
    legalChoice D H.skeleton (castChoice e b) ↔ legalChoice D (e ▸ H.skeleton) b := by
  cases e
  rfl

private theorem measurable_address_from {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hT : ∀ j, Measurable (fun x => (T x).level j)) :
    Measurable (fun p : I × AddressChoice v => codeAddress (choiceAddress D (T p.1) p.2)) := by

  let g (p : (I × Fin (v+1)) ⊕ (I × (Fin (v+1) × ℝ))) :=
    Sum.elim (fun z : I × Fin (v+1) => (z.2.val,(T z.1).level z.2))
      (fun z : I × (Fin (v+1) × ℝ) => (z.2.1.val,freeQuantile D z.2.2)) p
  have hg : Measurable g := by
    apply measurable_fun_sum
    · exact ((measurable_of_countable Fin.val).comp measurable_snd).prodMk
        (measurable_at measurable_snd (fun j => (hT j).comp measurable_fst))
    · exact ((measurable_of_countable Fin.val).comp measurable_snd.fst).prodMk
        ((measurable_freeQuantile D).comp measurable_snd.snd)
  let E := MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)
  have he : (fun p : I × AddressChoice v => codeAddress (choiceAddress D (T p.1) p.2)) = g ∘ E := by
    funext z
    obtain ⟨x,b⟩ := z
    cases b <;> rfl
  rw [he]
  exact hg.comp E.measurable

private theorem measurable_legal_from {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hT : ∀ j, Measurable (fun x => (T x).level j))
    (hP : ∀ j, Measurable (fun x => (T x).parent j)) :
    MeasurableSet {p : I × AddressChoice v | legalChoice D (T p.1) p.2} := by
  let E := MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)
  let S : Set ((I × Fin (v+1)) ⊕ (I × (Fin (v+1) × ℝ))) :=
    {z | Sum.elim (fun _ => True) (fun p : I × (Fin (v+1) × ℝ) =>
      p.2.2 ∈ Ioo 0 (1-D.s) ∧ legalAddress (T p.1) (p.2.1,freeQuantile D p.2.2)) z}
  have hS : MeasurableSet S := by
    rw [measurableSet_sum_iff]
    refine ⟨MeasurableSet.univ,?_⟩
    let V := I × (Fin (v+1) × ℝ)
    have hn : Measurable (fun p : V => (T p.1).parent p.2.1) :=
      measurable_at measurable_snd.fst (fun j => (hP j).comp measurable_fst)
    have lo : Measurable (fun p : V => (T p.1).level ((T p.1).parent p.2.1)) :=
      measurable_at hn (fun j => (hT j).comp measurable_fst)
    have hi : Measurable (fun p : V => (T p.1).level p.2.1) :=
      measurable_at measurable_snd.fst (fun j => (hT j).comp measurable_fst)
    have hq : Measurable (fun p : V => freeQuantile D p.2.2) :=
      (measurable_freeQuantile D).comp measurable_snd.snd
    exact (measurable_snd.snd measurableSet_Ioo).inter
      ((measurableSet_eq_fun hq hi).union ((measurableSet_lt (α := Level) lo hq).inter (measurableSet_lt (α := Level) hq hi)))
  have he : {p : I × AddressChoice v | legalChoice D (T p.1) p.2} = E ⁻¹' S := by
    ext ⟨x,b⟩
    cases b <;> rfl
  rw [he]
  exact E.measurable hS

private def chartTests {I : Type} {v k : ℕ} (D : Trial) (H : I → HistoryTree k)
    (sh : ∀ x, (H x).vertices = v) (ζ : SourceParameters) (color : Fin 2)
    (P : SourceTest D k) (x : I) : RankedSourceTests v k :=
  sh x ▸ rankedSourceTests D (chooseSource D k (H x)) ζ color P

private theorem chartTests_unfold {I : Type} {v k : ℕ} (D : Trial) (H : I → HistoryTree k)
    (sh : ∀ x, (H x).vertices = v) (ζ : SourceParameters) (color : Fin 2)
    (P : SourceTest D k) (x : I) :
    chartTests D H sh ζ color P x =
      { oldPair := (rankedSourceTests D (chooseSource D k (H x)) ζ color P).oldPair
        oldFresh := fun i b => (rankedSourceTests D (chooseSource D k (H x)) ζ color P).oldFresh i (castChoice (sh x) b)
        separate := fun b c => (rankedSourceTests D (chooseSource D k (H x)) ζ color P).separate
          (castChoice (sh x) b) (castChoice (sh x) c)
        same := fun b => (rankedSourceTests D (chooseSource D k (H x)) ζ color P).same (castChoice (sh x) b)
        branch := fun b w => (rankedSourceTests D (chooseSource D k (H x)) ζ color P).branch (castChoice (sh x) b) w
        independent := (rankedSourceTests D (chooseSource D k (H x)) ζ color P).independent } := by
  unfold chartTests
  generalize sh x = e
  cases e
  rfl

private theorem graft_values {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {G : I → Graft k} (h : GraftChart G) :
    Measurable (fun x => graftValue D ζ color (G x) P) :=
  measurable_graft_value D ζ P color G h.shape h.level

private theorem measurable_chosen_ranks {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    (sh : ∀ x, (H x).vertices = v)
    (hP : ∀ j, Measurable (fun x => ((sh x ▸ (H x).skeleton : MarkedSkeleton v k).parent j)))
    (ζ : SourceParameters) (c : Fin 2) (P : SourceTest D k) :
    let F := chartTests D H sh ζ c P
    (∀ i j, Measurable (fun x => (F x).oldPair i j)) ∧
    (∀ i, Measurable (fun z : I × AddressChoice v => (F z.1).oldFresh i z.2)) ∧
    Measurable (fun z : I × AddressChoice v × AddressChoice v => (F z.1).separate z.2.1 z.2.2) ∧
    Measurable (fun z : I × AddressChoice v => (F z.1).same z.2) ∧
    Measurable (fun z : I × AddressChoice v × ℝ => (F z.1).branch z.2.1 z.2.2) ∧
    Measurable (fun z : I × ℝ => (F z.1).independent z.2) := by
  let T (x : I) : MarkedSkeleton v k := sh x ▸ (H x).skeleton
  have hT (j : Fin (v+1)) : Measurable (fun x => (T x).level j) := by
    have e (x : I) : (T x).level j = vertexLevel (H x) j.val := by
      dsimp only [T]
      generalize sh x = h
      cases h
      rw [vertexLevel, vertexIndex_val]
    simp_rw [e]
    exact hH.vertex j.val
  have hA := measurable_address_from D T hT
  have hL := measurable_legal_from D T hT hP
  have hOld := measurable_native_value D ζ P (fun x => (H x).original) hH.native hH.schedule
  dsimp only
  simp_rw [chartTests_unfold D H sh ζ c P]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j
    by_cases h : i ≠ j
    · simpa only [rankedSourceTests, dite_eq_left h, chooseSource] using
        graft_values D ζ c P (oldPair_chart hH i j h)
    · simpa only [rankedSourceTests, dite_eq_right h] using (measurable_const (a := (0 : ℝ)))
  · intro i
    let V := I × AddressChoice v
    let s : Set V := {z | legalChoice D (T z.1) z.2}
    have h := hH.comp (measurable_fst : Measurable (Prod.fst : V → I))
    apply measurable_of_restrict_of_restrict_compl (s := s) hL
    · let b (z : s) := castChoice (sh z.val.1) z.val.2
      have hb (z : s) : legalChoice D (H z.val.1).skeleton (b z) :=
        (cast_legalChoice D _ _ _).mpr z.property
      have hB : Measurable (fun z : s => codeAddress (choiceAddress D (H z.val.1).skeleton (b z))) := by
        simp_rw [b, cast_choiceAddress]
        exact hA.comp measurable_subtype_coe
      have hG := graft_values D ζ c P (oldFreshOn_chart D (h.comp measurable_subtype_coe) (b := b) i hb hB)
      have e (z : s) : (chooseSource D k (H z.val.1)).oldFresh i (b z) =
          oldFreshOn D (H z.val.1) i (b z) (hb z) := by
        dsimp only [chooseSource]
        rw [dite_eq_left (hb z)]
      change Measurable (fun z : s => graftValue D ζ c
        (addressedGraft ((chooseSource D k (H z.val.1)).oldFresh i (b z))) P)
      simp_rw [e]
      exact hG
    · let t := (sᶜ : Set V)
      have e (z : t) : ¬ legalChoice D (H z.val.1).skeleton (castChoice (sh z.val.1) z.val.2) :=
        fun hb => z.property ((cast_legalChoice D _ _ _).mp hb)

      by_cases hi : 0 < k
      · have hm := graft_values D ζ c P (oldFresh_chart (h.comp measurable_subtype_coe)
          (a := fun _ : t => 0) measurable_const ⟨0,hi⟩)
        have ep (z : t) : (chooseSource D k (H z.val.1)).oldFresh i (castChoice (sh z.val.1) z.val.2) =
            StructuralGraft.oldFresh (H z.val.1) 0 ⟨0,hi⟩ := by
          dsimp only [chooseSource]
          rw [dite_eq_right (e z)]
        change Measurable (fun z : t => graftValue D ζ c
          (addressedGraft ((chooseSource D k (H z.val.1)).oldFresh i (castChoice (sh z.val.1) z.val.2))) P)
        simp_rw [ep]
        exact hm
      · have : IsEmpty t := ⟨fun z => hi (history_pos (H z.val.1))⟩
        exact measurable_of_empty _
  · let V := I × AddressChoice v × AddressChoice v
    let f (z : V) := (z.1,z.2.1)
    let g (z : V) := (z.1,z.2.2)
    have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
    have hg : Measurable g := measurable_fst.prodMk measurable_snd.snd
    let s : Set V := {z | legalChoice D (T z.1) z.2.1 ∧ legalChoice D (T z.1) z.2.2}
    have h := hH.comp (measurable_fst : Measurable (Prod.fst : V → I))
    apply measurable_of_restrict_of_restrict_compl (s := s) ((hf hL).inter (hg hL))
    · let b (z : s) := castChoice (sh z.val.1) z.val.2.1
      let d (z : s) := castChoice (sh z.val.1) z.val.2.2
      have hb (z : s) : legalChoice D (H z.val.1).skeleton (b z) :=
        (cast_legalChoice D _ _ _).mpr z.property.1
      have hd (z : s) : legalChoice D (H z.val.1).skeleton (d z) :=
        (cast_legalChoice D _ _ _).mpr z.property.2
      have hB : Measurable (fun z : s => codeAddress (choiceAddress D (H z.val.1).skeleton (b z))) := by
        simp_rw [b, cast_choiceAddress]
        exact hA.comp (hf.comp measurable_subtype_coe)
      have hD : Measurable (fun z : s => codeAddress (choiceAddress D (H z.val.1).skeleton (d z))) := by
        simp_rw [d, cast_choiceAddress]
        exact hA.comp (hg.comp measurable_subtype_coe)
      have hG := graft_values D ζ c P (separateOn_chart D (h.comp measurable_subtype_coe) hb hd hB hD)
      have e (z : s) : (chooseSource D k (H z.val.1)).separate (b z) (d z) =
          separateOn D (H z.val.1) (b z) (d z) (hb z) (hd z) := by
        dsimp only [chooseSource]
        rw [dite_eq_left (And.intro (hb z) (hd z))]
      change Measurable (fun z : s => graftValue D ζ c
        (addressedGraft ((chooseSource D k (H z.val.1)).separate (b z) (d z))) P)
      simp_rw [e]
      exact hG
    · let t := (sᶜ : Set V)
      have e (z : t) : ¬ (legalChoice D (H z.val.1).skeleton (castChoice (sh z.val.1) z.val.2.1) ∧
          legalChoice D (H z.val.1).skeleton (castChoice (sh z.val.1) z.val.2.2)) :=
        fun hb => z.property ⟨(cast_legalChoice D _ _ _).mp hb.1, (cast_legalChoice D _ _ _).mp hb.2⟩
      by_cases hi : 0 < k
      · have hm := graft_values D ζ c P (oldFresh_chart (h.comp measurable_subtype_coe)
          (a := fun _ : t => 0) measurable_const ⟨0,hi⟩)
        have ep (z : t) : (chooseSource D k (H z.val.1)).separate (castChoice (sh z.val.1) z.val.2.1) (castChoice (sh z.val.1) z.val.2.2) =
            StructuralGraft.oldFresh (H z.val.1) 0 ⟨0,hi⟩ := by
          dsimp only [chooseSource]
          rw [dite_eq_right (e z)]
        change Measurable (fun z : t => graftValue D ζ c
          (addressedGraft ((chooseSource D k (H z.val.1)).separate (castChoice (sh z.val.1) z.val.2.1) (castChoice (sh z.val.1) z.val.2.2))) P)
        simp_rw [ep]
        exact hm
      · have : IsEmpty t := ⟨fun z => hi (history_pos (H z.val.1))⟩
        exact measurable_of_empty _
  · let V := I × AddressChoice v
    let s : Set V := {z | legalChoice D (T z.1) z.2}
    have h := hH.comp (measurable_fst : Measurable (Prod.fst : V → I))
    apply measurable_of_restrict_of_restrict_compl (s := s) hL
    · let b (z : s) := castChoice (sh z.val.1) z.val.2
      have hb (z : s) : legalChoice D (H z.val.1).skeleton (b z) :=
        (cast_legalChoice D _ _ _).mpr z.property
      have hB : Measurable (fun z : s => codeAddress (choiceAddress D (H z.val.1).skeleton (b z))) := by
        simp_rw [b, cast_choiceAddress]
        exact hA.comp measurable_subtype_coe
      have hG := graft_values D ζ c P (sameOn_chart D (h.comp measurable_subtype_coe) hb hB)
      have e (z : s) : (chooseSource D k (H z.val.1)).same (b z) =
          sameOn D (H z.val.1) (b z) (hb z) := by
        dsimp only [chooseSource]
        rw [dite_eq_left (hb z)]
      change Measurable (fun z : s => graftValue D ζ c
        (addressedGraft ((chooseSource D k (H z.val.1)).same (b z))) P)
      simp_rw [e]
      exact hG
    · let t := (sᶜ : Set V)
      have e (z : t) : ¬ legalChoice D (H z.val.1).skeleton (castChoice (sh z.val.1) z.val.2) :=
        fun hb => z.property ((cast_legalChoice D _ _ _).mp hb)
      by_cases hi : 0 < k
      · have hm := graft_values D ζ c P (oldFresh_chart (h.comp measurable_subtype_coe)
          (a := fun _ : t => 0) measurable_const ⟨0,hi⟩)
        have ep (z : t) : (chooseSource D k (H z.val.1)).same (castChoice (sh z.val.1) z.val.2) =
            StructuralGraft.oldFresh (H z.val.1) 0 ⟨0,hi⟩ := by
          dsimp only [chooseSource]
          rw [dite_eq_right (e z)]
        change Measurable (fun z : t => graftValue D ζ c
          (addressedGraft ((chooseSource D k (H z.val.1)).same (castChoice (sh z.val.1) z.val.2))) P)
        simp_rw [ep]
        exact hm
      · have : IsEmpty t := ⟨fun z => hi (history_pos (H z.val.1))⟩
        exact measurable_of_empty _
  · let V := I × AddressChoice v × ℝ
    let f (z : V) := (z.1,z.2.1)
    have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
    let s : Set V := {z | legalChoice D (T z.1) z.2.1 ∧ z.2.2 ∈ Ioo 0 (1-D.s) ∧
      (choiceAddress D (T z.1) z.2.1).2 < freeQuantile D z.2.2}
    have hs : MeasurableSet s := (hf hL).inter ((measurable_snd.snd measurableSet_Ioo).inter
      (measurableSet_lt (α := Level) (hA.snd.comp hf) ((measurable_freeQuantile D).comp measurable_snd.snd)))
    have h := hH.comp (measurable_fst : Measurable (Prod.fst : V → I))
    apply measurable_of_restrict_of_restrict_compl hs
    · let b (z : s) := castChoice (sh z.val.1) z.val.2.1
      have hb (z : s) : legalChoice D (H z.val.1).skeleton (b z) :=
        (cast_legalChoice D _ _ _).mpr z.property.1
      have ht (z : s) : (choiceAddress D (H z.val.1).skeleton (b z)).2 < freeQuantile D z.val.2.2 := by
        have e := congrArg (fun a : ℕ × Level => a.2) (cast_choiceAddress D (H z.val.1) (sh z.val.1) z.val.2.1)
        exact e.symm ▸ z.property.2.2
      have hB : Measurable (fun z : s => codeAddress (choiceAddress D (H z.val.1).skeleton (b z))) := by
        simp_rw [b, cast_choiceAddress]
        exact hA.comp (hf.comp measurable_subtype_coe)
      have hG := graft_values D ζ c P (futureOn_chart D (h.comp measurable_subtype_coe)
        (w := fun z : s => z.val.2.2) (measurable_snd.snd.comp measurable_subtype_coe) hb ht hB)
      have e (z : s) : (chooseSource D k (H z.val.1)).branch (b z) z.val.2.2 =
          futureOn D (H z.val.1) (b z) z.val.2.2 (hb z) (ht z) := by
        dsimp only [chooseSource]
        rw [dite_eq_left (And.intro (hb z) (And.intro z.property.2.1 (ht z)))]
      change Measurable (fun z : s => graftValue D ζ c
        (addressedGraft ((chooseSource D k (H z.val.1)).branch (b z) z.val.2.2)) P)
      simp_rw [e]
      exact hG
    · let t := (sᶜ : Set V)
      have e (z : t) : ¬ (legalChoice D (H z.val.1).skeleton (castChoice (sh z.val.1) z.val.2.1) ∧
          z.val.2.2 ∈ Ioo 0 (1-D.s) ∧
          (choiceAddress D (H z.val.1).skeleton (castChoice (sh z.val.1) z.val.2.1)).2 < freeQuantile D z.val.2.2) := by
        rintro ⟨hb,hw,ht⟩
        have eq := congrArg (fun a : ℕ × Level => a.2) (cast_choiceAddress D (H z.val.1) (sh z.val.1) z.val.2.1)
        exact z.property ⟨(cast_legalChoice D _ _ _).mp hb, hw, eq ▸ ht⟩
      by_cases hi : 0 < k
      · have hm := graft_values D ζ c P (oldFresh_chart (h.comp measurable_subtype_coe)
          (a := fun _ : t => 0) measurable_const ⟨0,hi⟩)
        have ep (z : t) : (chooseSource D k (H z.val.1)).branch (castChoice (sh z.val.1) z.val.2.1) z.val.2.2 =
            StructuralGraft.oldFresh (H z.val.1) 0 ⟨0,hi⟩ := by
          dsimp only [chooseSource]
          rw [dite_eq_right (e z)]
        change Measurable (fun z : t => graftValue D ζ c
          (addressedGraft ((chooseSource D k (H z.val.1)).branch (castChoice (sh z.val.1) z.val.2.1) z.val.2.2)) P)
        simp_rw [ep]
        exact hm
      · have : IsEmpty t := ⟨fun z => hi (history_pos (H z.val.1))⟩
        exact measurable_of_empty _
  · have ho : Measurable (fun z : I × ℝ => originalTestValue D ζ (H z.1).original P) :=
      hOld.comp measurable_fst
    have hq : Measurable (fun z : I × ℝ => graftValue D ζ c
        (pairGraft (IndependentGenealogy.pair (freeQuantile D z.2) z.2).history.original) (fun _ => 1)) :=
      (measurable_independentPairGraftValue D ζ c).comp measurable_snd
    change Measurable (fun z : I × ℝ => originalTestValue D ζ (H z.1).original P *
      graftValue D ζ c (pairGraft (IndependentGenealogy.pair (freeQuantile D z.2) z.2).history.original) (fun _ => 1))
    exact (show Measurable (fun y : ℝ × ℝ => y.1 * y.2) from measurable_mul).comp (ho.prodMk hq)

private theorem rankKernel {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hT : ∀ j, Measurable (fun x => (T x).level j))
    (hP : ∀ j, Measurable (fun x => (T x).parent j))
    (hO : ∀ j, Measurable (fun x => outgoingCount (T x) j)) :
    ∃ K : Kernel I (AddressChoice v), IsSFiniteKernel K ∧ ∀ x, K x = addressRankMeasure D (T x) := by
  have hFin := freeRanks_finite D
  let emb (j : Fin (v+1)) (w : ℝ) : AddressChoice v := Sum.inr (j,w)
  have hEmb (j : Fin (v+1)) : Measurable (emb j) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  let weight (j : Fin (v+1)) (x : I) : ℝ≥0∞ :=
    ENNReal.ofReal (((outgoingCount (T x) j : ℝ)-1) * cdf D ((T x).level j))
  have hw (j : Fin (v+1)) : Measurable (weight j) :=
    (((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hO j)).sub measurable_const)).mul
      ((measurable_cdf D).comp (hT j))).ennreal_ofReal
  let atVertex (j : Fin (v+1)) := (Kernel.const I (Measure.dirac (Sum.inl j : AddressChoice v))).withDensity
    (fun x _ => weight j x)
  haveI (j : Fin (v+1)) : IsSFiniteKernel (atVertex j) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)
  let L (j : Fin (v+1)) (x : I) : Set ℝ := {w | legalAddress (T x) (j,freeQuantile D w)}
  let density (j : Fin (v+1)) (x : I) (w : ℝ) : ℝ≥0∞ := (L j x).indicator (fun _ => 1) w
  have hden (j : Fin (v+1)) : Measurable (Function.uncurry (density j)) := by
    let U := I × ℝ
    have lo : Measurable (fun z : U => (T z.1).level ((T z.1).parent j)) :=
      measurable_at ((hP j).comp measurable_fst) (fun i => (hT i).comp measurable_fst)
    have hi : Measurable (fun z : U => (T z.1).level j) := (hT j).comp measurable_fst
    have hq : Measurable (fun z : U => freeQuantile D z.2) := (measurable_freeQuantile D).comp measurable_snd
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator
      ((measurableSet_eq_fun hq hi).union ((measurableSet_lt (α := Level) lo hq).inter (measurableSet_lt (α := Level) hq hi)))
  let ranks (j : Fin (v+1)) := (Kernel.const I (freeRanks D.s)).withDensity (density j)
  haveI (j : Fin (v+1)) : IsSFiniteKernel (ranks j) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun x w => by
      by_cases h : w ∈ L j x <;> simp [density, h])
  let μ (j : Fin (v+1)) := atVertex j + (ranks j).map (emb j)
  let K := Kernel.sum μ
  haveI (j : Fin (v+1)) : IsSFiniteKernel (μ j) := by dsimp only [μ]; infer_instance
  refine ⟨K, inferInstance, fun x => ?_⟩
  change Kernel.sum μ x = _
  rw [Kernel.sum_apply, Measure.sum_fintype, addressRankMeasure]
  apply Finset.sum_congr rfl
  intro j _
  have hm (x : I) : MeasurableSet (L j x) :=
    (measurable_freeQuantile D) (show MeasurableSet
      ({(T x).level j} ∪ Ioo ((T x).level ((T x).parent j)) ((T x).level j)) from
      (measurableSet_singleton _).union measurableSet_Ioo)
  dsimp only [μ, atVertex, ranks, density]
  have hWh : Measurable (Function.uncurry (fun (x : I) (_ : AddressChoice v) => weight j x)) :=
    (hw j).comp measurable_fst
  have hr : (freeRanks D.s).withDensity (density j x) = (freeRanks D.s).restrict (L j x) := by
    change (freeRanks D.s).withDensity ((L j x).indicator (1 : ℝ → ℝ≥0∞)) = _
    exact withDensity_indicator_one (hm x)
  rw [Kernel.add_apply, Kernel.map_apply _ (hEmb j),
    Kernel.withDensity_apply _ hWh, Kernel.const_apply, withDensity_const,
    Kernel.withDensity_apply _ (hden j), Kernel.const_apply, hr] <;> rfl

private theorem cast_evaluation {v k : ℕ} (D : Trial) (H : HistoryTree k) (e : H.vertices = v)
    (F : RankedSourceTests H.vertices k) :
    rankedSourceEvaluation D (e ▸ H.skeleton : MarkedSkeleton v k) (e ▸ F) =
      rankedSourceEvaluation D H.skeleton F := by
  cases e
  rfl

private theorem measurable_rank_evaluation {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    (sh : ∀ x, (H x).vertices = v)
    (hP : ∀ j, Measurable (fun x => ((sh x ▸ (H x).skeleton : MarkedSkeleton v k).parent j)))
    (hO : ∀ j, Measurable (fun x => outgoingCount (sh x ▸ (H x).skeleton : MarkedSkeleton v k) j))
    (ζ : SourceParameters) (c : Fin 2) (P : SourceTest D k) :
    Measurable (fun x => rankedSourceEvaluation D (H x).skeleton
      (rankedSourceTests D (chooseSource D k (H x)) ζ c P)) := by
  let T (x : I) : MarkedSkeleton v k := sh x ▸ (H x).skeleton
  let F := chartTests D H sh ζ c P
  have hT (j : Fin (v+1)) : Measurable (fun x => (T x).level j) := by
    have e (x : I) : (T x).level j = vertexLevel (H x) j.val := by
      dsimp only [T]
      generalize sh x = h
      cases h
      rw [vertexLevel, vertexIndex_val]
    simp_rw [e]
    exact hH.vertex j.val
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := measurable_chosen_ranks D hH sh hP ζ c P
  obtain ⟨K,hK,eK⟩ := rankKernel D T hT hP hO
  have hi (x : I) : rankedSourceEvaluation D (H x).skeleton
        (rankedSourceTests D (chooseSource D k (H x)) ζ c P) = rankedSourceEvaluation D (T x) (F x) :=
    (cast_evaluation D _ (sh x) _).symm
  have a (i : Fin k) : Measurable (fun x => ∫ u, (F x).oldFresh i u ∂K x) :=
    ((h₁ i).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  let L : Kernel (I × AddressChoice v) (AddressChoice v) :=
    K.comap (Prod.fst : I × AddressChoice v → I) measurable_fst
  have b' : Measurable (fun z : I × AddressChoice v => ∫ u, (F z.1).separate z.2 u ∂L z) :=
    ((h₂.comp (show Measurable (fun z : (I × AddressChoice v) × AddressChoice v => (z.1.1,z.1.2,z.2)) by
      fun_prop)).stronglyMeasurable.integral_kernel_prod_right' (κ := L)).measurable
  have b : Measurable (fun x => ∫ u, (∫ y, (F x).separate u y ∂K x) ∂K x) :=
    (b'.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hAddr := measurable_address_from D T hT
  have d : Measurable (fun x => ∫ u, cdf D (choiceAddress D (T x) u).2 * (F x).same u ∂K x) :=
    ((((measurable_cdf D).comp hAddr.snd).mul h₃).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hFin := freeRanks_finite D
  let M := Kernel.const (I × AddressChoice v) (freeRanks D.s)
  let W (z : (I × AddressChoice v) × ℝ) :=
    if (choiceAddress D (T z.1.1) z.1.2).2 < freeQuantile D z.2 then (F z.1.1).branch z.1.2 z.2 else 0
  have hW : Measurable W := by
    apply Measurable.ite
      (measurableSet_lt (α := Level) (hAddr.snd.comp measurable_fst) ((measurable_freeQuantile D).comp measurable_snd))
      (h₄.comp (show Measurable (fun z : (I × AddressChoice v) × ℝ => (z.1.1,z.1.2,z.2)) by fun_prop))
      measurable_const
  have e' : Measurable (fun z : I × AddressChoice v =>
      ∫ w in {w | (choiceAddress D (T z.1) z.2).2 < freeQuantile D w}, (F z.1).branch z.2 w ∂freeRanks D.s) := by
    have hI := (hW.stronglyMeasurable.integral_kernel_prod_right' (κ := M)).measurable
    convert hI using 1
    funext z
    let s : Set ℝ := {w | (choiceAddress D (T z.1) z.2).2 < freeQuantile D w}
    have hs : MeasurableSet s :=
      (measurable_freeQuantile D) (measurableSet_Ioi (a := (choiceAddress D (T z.1) z.2).2))
    change (∫ w in s, (F z.1).branch z.2 w ∂freeRanks D.s) = _
    rw [← integral_indicator hs]
    rfl
  have e : Measurable (fun x => ∫ u, (∫ w in {w | (choiceAddress D (T x) u).2 < freeQuantile D w},
      (F x).branch u w ∂freeRanks D.s) ∂K x) :=
    (e'.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have f : Measurable (fun x => ∫ w, (F x).independent w ∂freeRanks D.s) :=
    (h₅.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const I (freeRanks D.s))).measurable
  have hsum : Measurable (fun x => ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else (F x).oldPair i j) :=
    Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => by
      split_ifs
      · exact measurable_const
      · exact h₀ i j))
  have ha := Finset.measurable_sum Finset.univ (fun i _ => a i)
  have hAll := ((((hsum.sub (ha.const_mul 2)).add b).add d).add e).add (f.const_mul D.s)
  simp_rw [hi, rankedSourceEvaluation, ← eK]
  exact hAll

private theorem chosen_sections (D : Trial) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (c : Fin 2) (P : SourceTest D k) :
    RankedSourceSections D H.skeleton (rankedSourceTests D (chooseSource D k H) ζ c P) := by
  let h : HistoryChart (fun _ : Unit => H) := HistoryChart.const H
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ :=
    measurable_chosen_ranks D h (fun _ => rfl) (fun _ => measurable_const) ζ c P
  have hAc := (measurable_choiceAddress D H.skeleton).snd
  refine ⟨fun i => ((h₁ i).comp ((measurable_const (a := ())).prodMk measurable_id)).aestronglyMeasurable, ?_, ?_, ?_, ?_⟩
  · exact (h₂.comp ((measurable_const (a := ())).prodMk measurable_id)).aestronglyMeasurable
  · exact (((measurable_cdf D).comp hAc).mul (h₃.comp
      ((measurable_const (a := ())).prodMk measurable_id))).aestronglyMeasurable
  · exact (Measurable.ite (measurableSet_lt (α := Level) (hAc.comp measurable_fst)
      ((measurable_freeQuantile D).comp measurable_snd))
      (h₄.comp ((measurable_const (a := ())).prodMk measurable_id)) measurable_const).aestronglyMeasurable
  · exact (h₅.comp ((measurable_const (a := ())).prodMk measurable_id)).aestronglyMeasurable

open ProtectedGenealogy in
private theorem plan_chart {I : Type} [MeasurableSpace I] {n v : ℕ}
    (P : Plan n v) (f : I → Fin (n+1) → Level)
    (hm : ∀ j, Measurable (fun x => f x j))
    (hf : ∀ x, StrictMono (f x)) (h0 : ∀ x, f x 0 = 0) (h1 : ∀ x, f x (Fin.last n) = 1)
    (key : Fin (v+1) → ℕ) (hkey : Function.Injective key) (early late : Fin (v+1)) :
    HistoryChart (fun x => P.history (f x) (hf x) (h0 x) (h1 x) labels key hkey early late) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change Measurable (fun _ : I => (⟨3,protectedTree,labels⟩ : NativeShape 4))
    exact measurable_const
  · intro j
    exact hm (P.time (clampDepth j))
  · change Measurable (fun _ : I => v)
    exact measurable_const
  · intro j
    exact hm (P.height ⟨min j v, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  · intro p
    have he (x : I) : pointData (P.history (f x) (hf x) (h0 x) (h1 x) labels key hkey early late) p =
        codeAddress (P.point (f x) p) := rfl
    simp_rw [he, Plan.point]
    by_cases h : nodeIndex p < 15
    · simp only [dite_eq_left h]
      exact (measurable_const (a := (P.node ⟨nodeIndex p,h⟩).val)).prodMk
        (hm (P.time (nodeDepth ⟨nodeIndex p,h⟩)))
    · simp only [dite_eq_right h]
      exact measurable_const

private theorem measurable_tied_rank_eval (D : Trial) (ζ : SourceParameters)
    (c : Fin 2) (Z : SourceTest D 4) :
    Measurable (fun z : ProtectedIndex =>
      let H := ProtectedGenealogy.tiedHistory ProtectedGenealogy.labels z.property.1
        (z.property.2.1.trans_lt z.property.2.2)
      rankedSourceEvaluation D H.skeleton (rankedSourceTests D (chooseSource D 4 H) ζ c Z)) := by
  open ProtectedGenealogy in
  let H (z : ProtectedIndex) := tiedHistory labels z.property.1 (z.property.2.1.trans_lt z.property.2.2)
  open ProtectedGenealogy in
  have hH : HistoryChart H := by
    have hq : Measurable (fun z : ProtectedIndex => z.val.2) := measurable_snd.comp measurable_subtype_coe
    exact plan_chart tiedPlan (fun z : ProtectedIndex => tiedLevels z.val.2)
      (fun j => by fin_cases j <;> first | exact measurable_const | exact hq)
      (fun z => tiedLevels_mono z.property.1 (z.property.2.1.trans_lt z.property.2.2))
      (fun _ => rfl) (fun _ => rfl) tiedKey tiedKey_injective 1 1
  apply measurable_rank_evaluation D hH (v := 5) (fun _ => rfl) _ _ ζ c Z
  · intro j
    change Measurable (fun _ : ProtectedIndex => ProtectedGenealogy.tiedPlan.parent j)
    exact measurable_const
  · intro j
    let p := ProtectedGenealogy.tiedPlan
    let d := (Finset.univ.filter (fun i : Fin 6 => i ≠ 0 ∧ p.parent i = j)).card +
      (Finset.univ.filter (fun a : Fin 4 =>
        (p.terminal ∘ ProtectedGenealogy.spinLabels.symm ∘ ProtectedGenealogy.labels) a = j)).card
    change Measurable (fun _ : ProtectedIndex => d)
    exact measurable_const

private abbrev StrictProtected : Set ProtectedIndex := {z : ProtectedIndex | z.val.1 ≠ z.val.2}

private theorem measurable_strict_rank_eval (D : Trial) (ζ : SourceParameters)
    (c : Fin 2) (Z : SourceTest D 4) :
    Measurable (fun z : StrictProtected =>
      let H := ProtectedGenealogy.strictHistory ProtectedGenealogy.labels z.val.property.1
        (lt_of_le_of_ne z.val.property.2.1 (Ne.symm z.property)) z.val.property.2.2
      rankedSourceEvaluation D H.skeleton (rankedSourceTests D (chooseSource D 4 H) ζ c Z)) := by
  open ProtectedGenealogy in
  let H (z : StrictProtected) := strictHistory labels z.val.property.1
    (lt_of_le_of_ne z.val.property.2.1 (Ne.symm z.property)) z.val.property.2.2
  open ProtectedGenealogy in
  have hH : HistoryChart H := by
    have hp : Measurable (fun z : StrictProtected => z.val.val.1) :=
      measurable_fst.comp (measurable_subtype_coe.comp measurable_subtype_coe)
    have hq : Measurable (fun z : StrictProtected => z.val.val.2) :=
      measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe)
    exact plan_chart strictPlan (fun z : StrictProtected => strictLevels z.val.val.1 z.val.val.2)
      (fun j => by fin_cases j <;> first | exact measurable_const | exact hq | exact hp)
      (fun z => strictLevels_mono z.val.property.1
        (lt_of_le_of_ne z.val.property.2.1 (Ne.symm z.property)) z.val.property.2.2)
      (fun _ => rfl) (fun _ => rfl) Fin.val Fin.val_injective 1 2
  apply measurable_rank_evaluation D hH (v := 6) (fun _ => rfl) _ _ ζ c Z
  · intro j
    change Measurable (fun _ : StrictProtected => ProtectedGenealogy.strictPlan.parent j)
    exact measurable_const
  · intro j
    let p := ProtectedGenealogy.strictPlan
    let d := (Finset.univ.filter (fun i : Fin 7 => i ≠ 0 ∧ p.parent i = j)).card +
      (Finset.univ.filter (fun a : Fin 4 =>
        (p.terminal ∘ ProtectedGenealogy.spinLabels.symm ∘ ProtectedGenealogy.labels) a = j)).card
    change Measurable (fun _ : StrictProtected => d)
    exact measurable_const

private theorem measurable_protected_one (D : Trial) (Z : SourceTest D 4)
    (ζ : SourceParameters) (c : Fin 2) :
    Measurable (protectedJet (chooseSource D) Z (fun _ => 1) ζ [c]) := by
  let S : Set ProtectedIndex := {z | z.val.1 = z.val.2}
  have hs : MeasurableSet S := measurableSet_eq_fun (measurable_fst.comp measurable_subtype_coe)
    (measurable_snd.comp measurable_subtype_coe)
  apply measurable_of_restrict_of_restrict_compl hs
  · have he : (fun z : S => protectedJet (chooseSource D) Z (fun _ => 1) ζ [c] z) = fun _ : S => 0 :=
      funext (fun z => protectedJet_at_tie _ _ _ _ _ z.val z.property)
    change Measurable (fun z : S => protectedJet (chooseSource D) Z (fun _ => 1) ζ [c] z)
    rw [he]
    exact measurable_const
  · have ha := (measurable_tied_rank_eval D ζ c Z).comp
      (measurable_subtype_coe : Measurable (Subtype.val : StrictProtected → ProtectedIndex))
    have hb := measurable_strict_rank_eval D ζ c Z
    change Measurable (fun z : StrictProtected => protectedJet (chooseSource D) Z (fun _ => 1) ζ [c] z.val)
    let T (z : StrictProtected) := ProtectedGenealogy.tiedHistory ProtectedGenealogy.labels z.val.property.1
      (z.val.property.2.1.trans_lt z.val.property.2.2)
    let J (z : StrictProtected) := ProtectedGenealogy.strictHistory ProtectedGenealogy.labels z.val.property.1
      (lt_of_le_of_ne z.val.property.2.1 (Ne.symm z.property)) z.val.property.2.2
    have ht (z : StrictProtected) : protectedFactor D Z z.val true = ⟨4,T z,Z⟩ := by
      dsimp only [protectedFactor]
      rw [dite_eq_left (show true = true ∨ z.val.val.1 = z.val.val.2 from Or.inl rfl)]
    have hj (z : StrictProtected) : protectedFactor D Z z.val false = ⟨4,J z,Z⟩ := by
      dsimp only [protectedFactor]
      rw [dite_eq_right (show ¬(false = true ∨ z.val.val.1 = z.val.val.2) from
        fun h => h.elim Bool.noConfusion z.property)]
    have ep (z : StrictProtected) : protectedJet (chooseSource D) Z (fun _ => 1) ζ [c] z.val =
        incidentVariance D / 2 * rankedSourceEvaluation D (T z).skeleton
          (rankedSourceTests D (chooseSource D 4 (T z)) ζ c Z) -
        incidentVariance D / 2 * rankedSourceEvaluation D (J z).skeleton
          (rankedSourceTests D (chooseSource D 4 (J z)) ζ c Z) := by
      unfold protectedJet
      rw [one_mul, ht z, hj z, sourceJet_singleton_one, sourceJet_singleton_one]
    simp_rw [ep]
    exact (ha.const_mul (incidentVariance D / 2)).sub (hb.const_mul (incidentVariance D / 2))

public theorem main : SKUpper.RowKernelStatement → SKUpper.Marked.ChosenSourceChartsStatement := by
  intro _ D _ _ _
  refine ⟨chooseSource D, (fun _ H _ => ⟨chooseSource_geometry D _ H, fun ζ c P => chosen_sections D H ζ c P⟩), ?_⟩
  intro Z ζ moves hlen
  cases moves with
  | nil => exact measurable_protectedJet_nil (chooseSource D) Z ζ
  | cons c ms =>
    have h : ms = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
    subst ms
    exact measurable_protected_one D Z ζ c

end SKUpper.W.K_marked_chosen_source_charts_edd85edd7cd6
