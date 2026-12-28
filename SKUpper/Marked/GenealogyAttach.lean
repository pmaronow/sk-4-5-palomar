module
public import SKUpper.Definitions.Grafts

@[expose] public section
noncomputable section
open Set
open scoped BigOperators Classical
namespace SKUpper
namespace MarkedSkeleton

def appendGibbs {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i = 1) : MarkedSkeleton v (k+1) where
  level := T.level
  parent := T.parent
  terminal := Fin.lastCases i T.terminal
  rootLevel := T.rootLevel
  rootParent := T.rootParent
  parentEarlier := T.parentEarlier
  ends := by
    intro a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simpa using hi
    · simpa using T.ends j
  continues := T.continues
  occupied := by
    intro j hj
    obtain ⟨a, ha⟩ := T.occupied j hj
    exact ⟨a.castSucc, by simpa using ha⟩

def appendArm {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) : MarkedSkeleton (v+1) (k+1) where
  level := Fin.lastCases 1 T.level
  parent := Fin.lastCases i.castSucc (fun j => (T.parent j).castSucc)
  terminal := Fin.lastCases (Fin.last (v+1)) (fun a => (T.terminal a).castSucc)
  rootLevel := by
    change Fin.lastCases (motive := fun _ => Level) 1 T.level (0 : Fin (v+1)).castSucc = (0 : Level)
    rw [Fin.lastCases_castSucc, T.rootLevel]
  rootParent := by
    change Fin.lastCases i.castSucc (fun j => (T.parent j).castSucc) (0 : Fin (v+1)).castSucc =
      (0 : Fin (v+1)).castSucc
    rw [Fin.lastCases_castSucc, T.rootParent]
  parentEarlier := by
    intro j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · intro _
      simpa using And.intro (Fin.castSucc_lt_last i) hi
    · intro ha
      have h0 : a ≠ 0 := fun h => ha (congrArg Fin.castSucc h)
      obtain ⟨hp, ht⟩ := T.parentEarlier a h0
      simpa using And.intro (show (T.parent a).castSucc < a.castSucc from hp) ht
  ends := by
    intro a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp
    · simpa using T.ends j
  continues := by
    intro j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simp
    · intro ha
      obtain ⟨b, h0, hp⟩ := T.continues a (by simpa using ha)
      have hne : b.castSucc ≠ (0 : Fin (v+1)).castSucc := fun h => h0 (Fin.castSucc_inj.mp h)
      exact ⟨b.castSucc, hne, by simp [hp]⟩
  occupied := by
    intro j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · intro _
      exact ⟨Fin.last k, by simp⟩
    · intro ha
      obtain ⟨b, hb⟩ := T.occupied a (by simpa using ha)
      exact ⟨b.castSucc, by simp [hb]⟩

@[simp] theorem appendGibbs_terminal_old {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i = 1) (a : Fin k) :
    (T.appendGibbs i hi).terminal a.castSucc = T.terminal a := by simp [appendGibbs]

@[simp] theorem appendGibbs_terminal_new {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i = 1) :
    (T.appendGibbs i hi).terminal (Fin.last k) = i := by simp [appendGibbs]

@[simp] theorem appendArm_level_old {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) (j : Fin (v+1)) :
    (T.appendArm i hi).level j.castSucc = T.level j := by simp [appendArm]

@[simp] theorem appendArm_level_new {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) :
    (T.appendArm i hi).level (Fin.last (v+1)) = 1 := by simp [appendArm]

@[simp] theorem appendArm_parent_old {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) (j : Fin (v+1)) :
    (T.appendArm i hi).parent j.castSucc = (T.parent j).castSucc := by simp [appendArm]

@[simp] theorem appendArm_parent_new {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) :
    (T.appendArm i hi).parent (Fin.last (v+1)) = i.castSucc := by simp [appendArm]

@[simp] theorem appendArm_terminal_old {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) (a : Fin k) :
    (T.appendArm i hi).terminal a.castSucc = (T.terminal a).castSucc := by simp [appendArm]

@[simp] theorem appendArm_terminal_new {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) :
    (T.appendArm i hi).terminal (Fin.last k) = Fin.last (v+1) := by simp [appendArm]

private theorem card_filter_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ i : Fin n, if p i then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem outgoingCount_eq_sums {v k : ℕ} (T : MarkedSkeleton v k) (a : Fin (v+1)) :
    outgoingCount T a = (∑ j : Fin (v+1), if j ≠ 0 ∧ T.parent j = a then 1 else 0) +
      (∑ i : Fin k, if T.terminal i = a then 1 else 0) := by
  unfold outgoingCount
  rw [card_filter_fin, card_filter_fin]

theorem outgoingCount_appendGibbs {v k : ℕ} (T : MarkedSkeleton v k) (i j : Fin (v+1))
    (hi : T.level i = 1) :
    outgoingCount (T.appendGibbs i hi) j = outgoingCount T j + (if i = j then 1 else 0) := by
  rw [outgoingCount_eq_sums, outgoingCount_eq_sums]
  simp only [Fin.sum_univ_castSucc (n := k), appendGibbs_terminal_old, appendGibbs_terminal_new,
    Nat.add_assoc]
  rfl

private theorem castSucc_eq_zero_iff {n : ℕ} (a : Fin (n+1)) :
    a.castSucc = 0 ↔ a = 0 := by
  change a.castSucc = (0 : Fin (n+1)).castSucc ↔ _
  exact Fin.castSucc_inj

theorem outgoingCount_appendArm {v k : ℕ} (T : MarkedSkeleton v k) (i j : Fin (v+1))
    (hi : T.level i < 1) :
    outgoingCount (T.appendArm i hi) j.castSucc = outgoingCount T j + (if i = j then 1 else 0) := by
  rw [outgoingCount_eq_sums, outgoingCount_eq_sums]
  have hlast : (Fin.last (v+1)) ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    change v+1 = 0 at he
    omega
  simp only [Fin.sum_univ_castSucc (n := v+1), Fin.sum_univ_castSucc (n := k),
    appendArm_parent_old, appendArm_parent_new, appendArm_terminal_old, appendArm_terminal_new,
    Fin.castSucc_inj, ne_eq, castSucc_eq_zero_iff, hlast, not_false_eq_true, true_and,
    Ne.symm (Fin.castSucc_ne_last j), ite_false, Nat.add_zero]
  omega

theorem outgoingCount_appendArm_new {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) :
    outgoingCount (T.appendArm i hi) (Fin.last (v+1)) = 1 := by
  rw [outgoingCount_eq_sums]
  simp only [Fin.sum_univ_castSucc (n := v+1), Fin.sum_univ_castSucc (n := k),
    appendArm_parent_old, appendArm_parent_new, appendArm_terminal_old, appendArm_terminal_new,
    Fin.castSucc_ne_last, and_false, ite_false, Finset.sum_const_zero, ite_true, Nat.zero_add]

theorem legalAddress_appendArm_iff {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) (a : TreeAddress v) :
    legalAddress (T.appendArm i hi) (a.1.castSucc, a.2) ↔ legalAddress T a := by
  simp [legalAddress]

@[simp] theorem ascend_appendGibbs {v k : ℕ} (T : MarkedSkeleton v k) (i j : Fin (v+1))
    (hi : T.level i = 1) (d : ℕ) :
    ascend (T.appendGibbs i hi) j d = ascend T j d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change T.parent (ascend (T.appendGibbs i hi) j d) = T.parent (ascend T j d)
    rw [ih]

@[simp] theorem ascend_appendArm {v k : ℕ} (T : MarkedSkeleton v k) (i j : Fin (v+1))
    (hi : T.level i < 1) (d : ℕ) :
    ascend (T.appendArm i hi) j.castSucc d = (ascend T j d).castSucc := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [ascend, ih, appendArm_parent_old]

theorem ascend_val_le {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (d : ℕ) :
    (ascend T i d).val ≤ i.val - d := by
  induction d with
  | zero => simp [ascend]
  | succ d ih =>
    rw [ascend]
    by_cases h : ascend T i d = 0
    · rw [h, T.rootParent]
      exact Nat.zero_le _
    · have hl : (T.parent (ascend T i d)).val < (ascend T i d).val := (T.parentEarlier _ h).1
      omega

theorem ascend_eq_root {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (d : ℕ)
    (hd : i.val ≤ d) : ascend T i d = 0 := by
  apply Fin.ext
  have h := ascend_val_le T i d
  change (ascend T i d).val = 0
  omega

@[simp] theorem onAncestry_appendArm_iff {v k : ℕ} (T : MarkedSkeleton v k) (i a b : Fin (v+1))
    (hi : T.level i < 1) :
    onAncestry (T.appendArm i hi) a.castSucc b.castSucc ↔ onAncestry T a b := by
  simp only [onAncestry, ascend_appendArm, Fin.castSucc_inj]
  constructor
  · rintro ⟨d, hd, he⟩
    by_cases h : d ≤ v
    · exact ⟨d, h, he⟩
    · have hb := b.isLt
      have hroot := ascend_eq_root T b d (by omega)
      exact ⟨v, le_rfl, (ascend_eq_root T b v (by omega)).trans (hroot.symm.trans he)⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨d, hd.trans (Nat.le_succ _), he⟩

@[simp] theorem not_onAncestry_appendArm_new {v k : ℕ} (T : MarkedSkeleton v k)
    (i b : Fin (v+1)) (hi : T.level i < 1) :
    ¬ onAncestry (T.appendArm i hi) (Fin.last (v+1)) b.castSucc := by
  rintro ⟨d, _, he⟩
  rw [ascend_appendArm] at he
  exact Fin.castSucc_ne_last _ he

theorem addressMeet_appendGibbs {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i = 1) (a b : TreeAddress v) :
    addressMeet (T.appendGibbs i hi) a b = addressMeet T a b := by
  have ha (x y : Fin (v+1)) : onAncestry (T.appendGibbs i hi) x y ↔ onAncestry T x y := by
    simp only [onAncestry, ascend_appendGibbs]
  by_cases he : a.1 = b.1
  · simp [addressMeet, he]
  by_cases hab : onAncestry T a.1 b.1 <;> by_cases hba : onAncestry T b.1 a.1 <;>
    simp only [addressMeet, he, ha, hab, hba, ite_true, ite_false]
  rfl

theorem addressMeet_appendArm {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (hi : T.level i < 1) (a b : TreeAddress v) :
    addressMeet (T.appendArm i hi) (a.1.castSucc, a.2) (b.1.castSucc, b.2) =
      addressMeet T a b := by
  have hs : {r : ℝ | ∃ u, onAncestry (T.appendArm i hi) u a.1.castSucc ∧
        onAncestry (T.appendArm i hi) u b.1.castSucc ∧ r = ((T.appendArm i hi).level u : ℝ)} =
      {r : ℝ | ∃ u, onAncestry T u a.1 ∧ onAncestry T u b.1 ∧ r = (T.level u : ℝ)} := by
    ext r
    constructor
    · rintro ⟨u, ha, hb, hr⟩
      refine Fin.lastCases (motive := fun u =>
        onAncestry (T.appendArm i hi) u a.1.castSucc →
        onAncestry (T.appendArm i hi) u b.1.castSucc →
        r = ((T.appendArm i hi).level u : ℝ) → _) ?_ (fun j => ?_) u ha hb hr
      · intro ha _ _
        exact (not_onAncestry_appendArm_new T i a.1 hi ha).elim
      · intro ha hb hr
        exact ⟨j, (onAncestry_appendArm_iff T i j a.1 hi).mp ha,
          (onAncestry_appendArm_iff T i j b.1 hi).mp hb, by simpa using hr⟩
    · rintro ⟨u, ha, hb, hr⟩
      exact ⟨u.castSucc, (onAncestry_appendArm_iff T i u a.1 hi).mpr ha,
        (onAncestry_appendArm_iff T i u b.1 hi).mpr hb, by simpa using hr⟩
  simp only [addressMeet, Fin.castSucc_inj, onAncestry_appendArm_iff, hs]

structure TerminalAttachment {v k : ℕ} (T : MarkedSkeleton v k) (atVertex : Fin (v+1)) where
  vertices : ℕ
  after : MarkedSkeleton vertices (k+1)
  keep : Fin (v+1) ↪ Fin (vertices+1)
  keepLevel : ∀ j, after.level (keep j) = T.level j
  keepOld : ∀ a, after.terminal a.castSucc = keep (T.terminal a)
  keepAddress : ∀ a : TreeAddress v, legalAddress after (keep a.1, a.2) ↔ legalAddress T a
  keepMeet : ∀ a b : TreeAddress v,
    addressMeet after (keep a.1, a.2) (keep b.1, b.2) = addressMeet T a b
  degree : ∀ j, outgoingCount after (keep j) = outgoingCount T j + (if atVertex = j then 1 else 0)
  exit : let t := after.terminal (Fin.last k)
    if T.level atVertex = 1 then t = keep atVertex else
      after.parent t = keep atVertex ∧ (∀ j, t ≠ keep j) ∧ outgoingCount after t = 1
  allVertices : ∀ u, (∃ j, keep j = u) ∨ u = after.terminal (Fin.last k)

def attachTerminal {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    TerminalAttachment T i := by
  by_cases hi : T.level i = 1
  · refine ⟨v, T.appendGibbs i hi, Function.Embedding.refl _, fun _ => rfl,
      T.appendGibbs_terminal_old i hi, fun _ => Iff.rfl, T.addressMeet_appendGibbs i hi,
      fun j => T.outgoingCount_appendGibbs i j hi, ?_, fun j => Or.inl ⟨j, rfl⟩⟩
    rw [ite_eq_left hi, appendGibbs_terminal_new]
    rfl
  · have hlt : T.level i < 1 := lt_of_le_of_ne (show T.level i ≤ (1 : Level) from
      (T.level i).property.2) hi
    refine ⟨v+1, T.appendArm i hlt, ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_inj.mp h⟩,
      T.appendArm_level_old i hlt, T.appendArm_terminal_old i hlt,
      T.legalAddress_appendArm_iff i hlt, T.addressMeet_appendArm i hlt,
      fun j => T.outgoingCount_appendArm i j hlt, ?_, ?_⟩
    · change (if T.level i = (1 : Level) then _ else _)
      rw [ite_eq_right hi, appendArm_terminal_new, appendArm_parent_new]
      exact ⟨rfl, fun j => (Fin.castSucc_ne_last j).symm, T.outgoingCount_appendArm_new i hlt⟩
    · intro u
      induction u using Fin.lastCases with
      | last => exact Or.inr (T.appendArm_terminal_new i hlt).symm
      | cast j => exact Or.inl ⟨j, rfl⟩

def TerminalAttachment.second {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    (A : TerminalAttachment T i) (j : Fin (v+1)) : TerminalAttachment A.after (A.keep j) :=
  A.after.attachTerminal (A.keep j)

theorem TerminalAttachment.second_degree {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    (A : TerminalAttachment T i) (j u : Fin (v+1)) :
    outgoingCount (A.second j).after ((A.second j).keep (A.keep u)) =
      outgoingCount T u + (if i = u then 1 else 0) + (if j = u then 1 else 0) := by
  simp only [(A.second j).degree, A.degree, A.keep.injective.eq_iff]

theorem TerminalAttachment.second_sameTerminal_iff {v k : ℕ} {T : MarkedSkeleton v k}
    {i : Fin (v+1)} (A : TerminalAttachment T i) (j : Fin (v+1)) :
    (A.second j).after.terminal (Fin.last k).castSucc =
        (A.second j).after.terminal (Fin.last (k+1)) ↔ i = j ∧ T.level i = 1 := by
  let B := A.second j
  change B.after.terminal (Fin.last k).castSucc = B.after.terminal (Fin.last (k+1)) ↔ _
  rw [B.keepOld]
  have hb := B.exit
  simp only [A.keepLevel] at hb
  by_cases hj : T.level j = 1
  · rw [ite_eq_left hj] at hb
    rw [hb, B.keep.injective.eq_iff]
    have ha := A.exit
    by_cases hi : T.level i = 1
    · rw [ite_eq_left hi] at ha
      simp [ha, A.keep.injective.eq_iff, hi]
    · rw [ite_eq_right hi] at ha
      simp [ha.2.1 j, hi]
  · rw [ite_eq_right hj] at hb
    constructor
    · intro h
      exact (hb.2.1 _ h.symm).elim
    · rintro ⟨rfl, h⟩
      exact (hj h).elim

end MarkedSkeleton
end SKUpper
