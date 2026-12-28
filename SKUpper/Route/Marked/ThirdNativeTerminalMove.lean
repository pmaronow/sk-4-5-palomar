module
public import SKUpper.Route.Marked.ThirdNativeMoveOverlay
public import SKUpper.Route.Marked.ThirdNativeExtraWithin

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

def rankDrawAt (D : Trial) (w : ℝ) (z : Level) : Prop :=
  w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w = z

def moveSlots (r : ℝ × ℝ) : Fin 2 → ℝ := ![r.1,r.2]

theorem addressCDF_unit (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (b : AddressChoice v) :
    addressCDF D T b ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ⟨Paper.parisiCDF_nonneg _ _,Paper.parisiCDF_le_one _ _⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem moveCDF_unit (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (m : WithinMove v k) :
    moveCDF D T m ∈ Icc (0 : ℝ) 1 := by
  have mul (x y : ℝ) (a : x ∈ Icc (0 : ℝ) 1) (b : y ∈ Icc (0 : ℝ) 1) : x*y ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg a.1 b.1,(mul_le_of_le_one_right a.1 b.2).trans a.2⟩
  cases m with
  | oldPair a b ne => exact ⟨zero_le_one,le_rfl⟩
  | oldFresh _ b | branch b _ => exact addressCDF_unit D T b
  | separate b c => exact mul _ _ (addressCDF_unit D T b) (addressCDF_unit D T c)
  | same b =>
    exact mul _ _ (addressCDF_unit D T b) ⟨Paper.parisiCDF_nonneg _ _,Paper.parisiCDF_le_one _ _⟩

theorem occupiedAddress_legal {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k} {b : AddressChoice v}
    (h : occupiedAddress D T b) : legalChoice D T b := by
  cases b
  · trivial
  · exact h

theorem occupiedMove_legal {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k} {u : WithinMove v k}
    (h : occupiedMove D T u) : legalMove D T u := by
  cases u with
  | oldPair a b ne => trivial
  | oldFresh a b | same b => exact occupiedAddress_legal h
  | separate b c => exact ⟨occupiedAddress_legal h.1,occupiedAddress_legal h.2⟩
  | branch b w => exact ⟨occupiedAddress_legal h.1,h.2⟩

private theorem occupied_addressCoefficient_ne {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {b : AddressChoice v} (occ : occupiedAddress D T b) (pay : addressCDF D T b ≠ 0) :
    addressCoefficient D T b ≠ 0 := by
  cases b with
  | inl i =>
    have hn : (2 : ℝ) ≤ outgoingCount T i := by exact_mod_cast (show 2 ≤ outgoingCount T i from occ)
    have hDeg : 0 < ((outgoingCount T i : ℝ)-1) := by linarith
    rw [addressCoefficient,ite_eq_left (show legalChoice D T (.inl i) from trivial)]
    exact mul_ne_zero hDeg.ne' pay
  | inr p =>
    rw [addressCoefficient,ite_eq_left (occupiedAddress_legal occ)]
    exact one_ne_zero

theorem occupiedMove_coefficient_ne {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k} {u : WithinMove v k}
    (occ : occupiedMove D T u) (pay : moveCDF D T u ≠ 0) : u.coefficient D T ≠ 0 := by
  cases u with
  | oldPair a b ne => exact one_ne_zero
  | oldFresh _ b => exact mul_ne_zero (by norm_num) (occupied_addressCoefficient_ne occ pay)
  | separate b c =>
    exact mul_ne_zero (occupied_addressCoefficient_ne occ.1 (left_ne_zero_of_mul pay))
      (occupied_addressCoefficient_ne occ.2 (right_ne_zero_of_mul pay))
  | same b =>
    exact mul_ne_zero (right_ne_zero_of_mul pay) (occupied_addressCoefficient_ne occ (left_ne_zero_of_mul pay))
  | branch b w =>
    change (if w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T b).2 < freeQuantile D w then
      addressCoefficient D T b else 0) ≠ 0
    rw [ite_eq_left occ.2]
    exact occupied_addressCoefficient_ne occ.1 pay

private theorem choiceRank_active {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {b : AddressChoice v} (occ : occupiedAddress D T b) {w : ℝ} (hw : w ∈ choiceRanks b) :
    addressRank b = w ∧ w ∈ Ioo 0 (1-D.s) := by
  cases b with
  | inl i => simp [choiceRanks] at hw
  | inr p =>
    rcases p with ⟨i,r⟩
    rw [show choiceRanks (.inr (i,r) : AddressChoice v) = [r] from rfl, List.mem_singleton] at hw
    subst w
    exact ⟨rfl,occ.1⟩

theorem occupiedMove_creation_slot {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k} {u : WithinMove v k}
    (occ : occupiedMove D T u) {w : ℝ} (hw : w ∈ u.creationRanks) :
    ∃ i : Fin 2, moveSlots (moveRankPair u) i = w ∧ w ∈ Ioo 0 (1-D.s) := by
  cases u with
  | oldPair a b ne => simp [WithinMove.creationRanks] at hw
  | oldFresh _ b | same b => exact ⟨0,choiceRank_active occ hw⟩
  | separate b c =>
    rcases List.mem_append.mp hw with hb | hc
    · exact ⟨0,choiceRank_active occ.1 hb⟩
    · exact ⟨1,choiceRank_active occ.2 hc⟩
  | branch b r =>
    rcases List.mem_append.mp hw with hb | hr
    · exact ⟨0,choiceRank_active occ.1 hb⟩
    · have he : w = r := List.mem_singleton.mp hr
      subst w
      exact ⟨1,rfl,occ.2.1⟩

private theorem atLevel_address_payment {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {b : AddressChoice v} (occ : occupiedAddress D T b) {z : Level}
    (h : (choiceAddress D T b).2 = z) : addressCDF D T b ≤ cdf D z ∨ rankDrawAt D (addressRank b) z := by
  cases b with
  | inl i =>
    left
    change cdf D (T.level i) ≤ cdf D z
    rw [show T.level i = z from h]
  | inr p => exact Or.inr ⟨occ.1,h⟩

theorem withinExtraChild_terminal_charge {D : Trial} {k : ℕ} {H : HistoryTree k}
    {u : WithinMove H.vertices k} (occ : occupiedMove D H.skeleton u) {z : Level}
    (paid : WithinExtraChildPayment (D := D) H z u) :
    moveCDF D H.skeleton u ≤ cdf D z ∨
      (HasOldMeet H z ∧ ∃ i : Fin 2, rankDrawAt D (moveSlots (moveRankPair u) i) z) ∨
      (rankDrawAt D (moveSlots (moveRankPair u) 0) z ∧
        rankDrawAt D (moveSlots (moveRankPair u) 1) z) := by
  cases u with
  | oldPair a b ne => exact False.elim paid
  | oldFresh _ b =>
    rcases atLevel_address_payment occ paid.2 with pay | rank
    · exact Or.inl pay
    · exact Or.inr (Or.inl ⟨paid.1,0,rank⟩)
  | same b =>
    have h : (choiceAddress D H.skeleton b).2 = z := paid
    exact Or.inl ((mul_le_of_le_one_left (Paper.parisiCDF_nonneg _ _)
      (addressCDF_unit D H.skeleton b).2).trans_eq (congrArg (cdf D) (congrArg Subtype.val h)))
  | branch b _ =>
    rcases atLevel_address_payment occ.1 paid.2 with pay | rank
    · exact Or.inl pay
    · exact Or.inr (Or.inl ⟨paid.1,0,rank⟩)
  | separate a b =>
    have left (h : (choiceAddress D H.skeleton a).2 = z) :
        addressCDF D H.skeleton a * addressCDF D H.skeleton b ≤ cdf D z ∨
          rankDrawAt D (addressRank a) z :=
      (atLevel_address_payment occ.1 h).imp_left fun x =>
        (mul_le_of_le_one_right (addressCDF_unit D H.skeleton a).1
          (addressCDF_unit D H.skeleton b).2).trans x
    have right (h : (choiceAddress D H.skeleton b).2 = z) :
        addressCDF D H.skeleton a * addressCDF D H.skeleton b ≤ cdf D z ∨
          rankDrawAt D (addressRank b) z :=
      (atLevel_address_payment occ.2 h).imp_left fun x =>
        (mul_le_of_le_one_left (addressCDF_unit D H.skeleton b).1
          (addressCDF_unit D H.skeleton a).2).trans x
    rcases paid with ⟨old,ha | hb⟩ | ⟨ha,hb⟩
    · exact (left ha).imp_right (fun rank => Or.inl ⟨old,0,rank⟩)
    · exact (right hb).imp_right (fun rank => Or.inl ⟨old,1,rank⟩)
    · rcases left ha with h | r
      · exact Or.inl h
      rcases right hb with h | s
      · exact Or.inl h
      exact Or.inr (Or.inr ⟨r,s⟩)

end SKUpper.Route.MarkedHeat.ThirdNative
