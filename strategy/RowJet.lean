module
public import Cavity

@[expose] public section

namespace SKSharp.Cavity
noncomputable section

open Finset
open scoped Nat

abbrev Labels := Finset ℕ

def Streaming (S : Labels) (W : Labels → ℝ → ℝ) : Prop :=
  ∀ A, Disjoint S A → ∀ i ∉ S ∪ A, ∀ x ∈ I,
    HasDerivWithinAt (W A) (W (insert i A) x) I x

private theorem uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one

variable {S A : Labels} {W : Labels → ℝ → ℝ}

lemma Streaming.step (h : Streaming S W) (hd : Disjoint S A) {i : ℕ}
    (hi : i ∉ S ∪ A) : Set.EqOn (derivWithin (W A) I) (W (insert i A)) I :=
  fun x hx => (h A hd i hi x hx).derivWithin (uniq x hx)

private lemma fresh (A : Labels) : ∃ i, i ∉ A :=
  ⟨A.sup id + 1, fun h => by
    have : A.sup id + 1 ≤ A.sup id := le_sup (f := id) h
    omega⟩

lemma Streaming.smooth (h : Streaming S W) (hd : Disjoint S A) (k : ℕ) :
    ContDiffOn ℝ k (W A) I := by
  have diff (V : Labels) (hv : Disjoint S V) : DifferentiableOn ℝ (W V) I := by
    obtain ⟨i,hi⟩ := fresh (S ∪ V)
    exact fun x hx => (h V hv i hi x hx).differentiableWithinAt
  induction k generalizing A with
  | zero => simpa using (diff A hd).continuousOn
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin uniq]
    refine ⟨diff A hd, by simp, ?_⟩
    obtain ⟨i,hi⟩ := fresh (S ∪ A)
    have hs : i ∉ S := fun h => hi (mem_union_left _ h)
    exact (ih (disjoint_insert_right.mpr ⟨hs,hd⟩)).congr (h.step hd hi)

lemma Streaming.jet (h : Streaming S W) (hd : Disjoint S A) :
    Set.EqOn (iteratedDerivWithin A.card (W ∅) I) (W A) I := by
  induction A using Finset.induction_on with
  | empty => simp only [card_empty, iteratedDerivWithin_zero]; exact Set.eqOn_refl ..
  | @insert i A hi ih =>
    obtain ⟨his,hsa⟩ := disjoint_insert_right.mp hd
    rw [card_insert_of_notMem hi, iteratedDerivWithin_succ]
    have heq : Set.EqOn (derivWithin (iteratedDerivWithin A.card (W ∅) I) I)
        (derivWithin (W A) I) I := by
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
      exact iteratedDerivWithin_congr (ih hsa)
    exact heq.trans (h.step hsa (by simp [his,hi]))

def poolAverage (K : Labels) (j : ℕ) (f : Labels → ℝ) : ℝ :=
  (K.card.choose j : ℝ)⁻¹ * ∑ S ∈ K.powersetCard j, f S

lemma poolAverage_const (K : Labels) {j : ℕ} (hj : j ≤ K.card) (z : ℝ) :
    poolAverage K j (fun _ => z) = z := by
  have pos : (K.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  simp only [poolAverage, sum_const, card_powersetCard, nsmul_eq_mul, inv_mul_cancel_left₀ pos]

lemma abs_poolAverage_le (K : Labels) {j : ℕ} (hj : j ≤ K.card) {f : Labels → ℝ}
    {r : ℝ} (h : ∀ S ∈ K.powersetCard j, |f S| ≤ r) : |poolAverage K j f| ≤ r := by
  unfold poolAverage
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (K.card.choose j : ℝ)⁻¹ by positivity)]
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum h))
    (by positivity)).trans_eq (poolAverage_const K hj r)

lemma poolAverage_count (K : Labels) {n j : ℕ} (hn : n ≤ K.card) (hj : j ≤ n)
    (f : Labels → ℝ) :
    poolAverage K n (fun A => ∑ S ∈ A.powersetCard j, f S) =
      (n.choose j : ℝ) * poolAverage K j f := by
  have double : (∑ A ∈ K.powersetCard n, ∑ S ∈ A.powersetCard j, f S) =
      ((K.card - j).choose (n-j) : ℝ) * (∑ S ∈ K.powersetCard j, f S) := by
    calc
      _ = ∑ A ∈ K.powersetCard n, ∑ S ∈ K.powersetCard j, if S ⊆ A then f S else 0 := by
        refine sum_congr rfl fun A hA => ?_
        rw [← sum_filter]
        congr 1
        ext S
        rw [mem_filter,mem_powersetCard,mem_powersetCard]
        exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hA).1,h.2⟩,h.1⟩,
          fun h => ⟨h.2,h.1.2⟩⟩
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        obtain ⟨hSK,hs⟩ := mem_powersetCard.mp hS
        rw [← sum_filter, sum_const, card_filter_powersetCard_subset S K n hSK (hs ▸ hj),
          hs,nsmul_eq_mul]
  have pn : (K.card.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have pj : (K.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hj.trans hn)).ne'
  have hm : (K.card.choose n : ℝ) * n.choose j =
      (K.card.choose j : ℝ) * (K.card-j).choose (n-j) := by
    exact_mod_cast Nat.choose_mul (n := K.card) hj
  unfold poolAverage
  rw [double]
  field_simp
  linear_combination -(∑ S ∈ K.powersetCard j, f S) * hm

structure PairFlow where
  B : Labels → ℝ → ℝ
  C : Labels → Labels → ℝ → ℝ
  db : Streaming ∅ B
  dc : ∀ S, Streaming S (C S)
  atZero : ∀ A, B A 0 = ∑ S ∈ A.powerset, C S (A \ S) 0

namespace PairFlow

variable (D : PairFlow) (K : Labels)

def coeff (j : ℕ) (x : ℝ) := poolAverage K j (fun S => D.C S ∅ x)

lemma coeff_smooth (j k : ℕ) : ContDiffOn ℝ k (D.coeff K j) I := by
  refine contDiffOn_const.mul ?_
  exact ContDiffOn.sum fun S _ => (D.dc S).smooth (disjoint_empty_right _) k

lemma coeff_jet (j l : ℕ) {x : ℝ} (hx : x ∈ I) :
    derivOn (D.coeff K j) l x =
      poolAverage K j (fun S => derivOn (D.C S ∅) l x) := by
  have hs (S : Labels) :=
    (D.dc S).smooth (disjoint_empty_right _) l x hx
  unfold derivOn coeff poolAverage
  rw [iteratedDerivWithin_const_mul hx uniq _ (ContDiffOn.sum (fun S _ =>
    (D.dc S).smooth (disjoint_empty_right _) l) x hx)]
  congr 1
  have he : (fun z => ∑ S ∈ K.powersetCard j, D.C S ∅ z) =
      ∑ S ∈ K.powersetCard j, D.C S ∅ := by funext; rw [Finset.sum_apply]
  rw [he,iteratedDerivWithin_sum hx uniq (fun S _ => hs S)]

lemma db_at_zero (A : Labels) :
    derivOn (D.B ∅) A.card 0 =
      ∑ j ∈ range (A.card+1), ∑ S ∈ A.powersetCard j,
        derivOn (D.C S ∅) (A.card-j) 0 := by
  have h0 : (0:ℝ) ∈ I := Set.left_mem_Icc.mpr zero_le_one
  unfold derivOn
  rw [D.db.jet (disjoint_empty_left _) h0, D.atZero, sum_powerset]
  refine sum_congr rfl fun j _ => sum_congr rfl fun S hs => ?_
  obtain ⟨hS,hj⟩ := mem_powersetCard.mp hs
  rw [← hj, ← card_sdiff_of_subset hS]
  exact ((D.dc S).jet disjoint_sdiff h0).symm

lemma taylor_identity (n : ℕ) (hn : n ≤ K.card) :
    derivOn (D.B ∅) n 0 = ∑ S ∈ (range n).powerset,
      derivOn (D.coeff K S.card) (n-S.card) 0 := by
  have h0 : (0:ℝ) ∈ I := Set.left_mem_Icc.mpr zero_le_one
  let f := fun j S => derivOn (D.C S ∅) (n-j) 0
  calc
    _ = poolAverage K n (fun _ => derivOn (D.B ∅) n 0) := (poolAverage_const K hn _).symm
    _ = poolAverage K n (fun A => ∑ j ∈ range (n+1), ∑ S ∈ A.powersetCard j, f j S) := by
      unfold poolAverage
      refine congrArg (_ * ·) (sum_congr rfl fun A ha => ?_)
      have h := D.db_at_zero A
      rw [(mem_powersetCard.mp ha).2] at h
      exact h
    _ = ∑ j ∈ range (n+1), poolAverage K n (fun A => ∑ S ∈ A.powersetCard j, f j S) := by
      simp only [poolAverage]
      rw [sum_comm, mul_sum]
    _ = _ := by
      rw [sum_powerset_apply_card (fun j => derivOn (D.coeff K j) (n-j) 0), card_range]
      refine sum_congr rfl fun j hj => ?_
      rw [nsmul_eq_mul, D.coeff_jet K _ _ h0]
      exact poolAverage_count K hn (Nat.le_of_lt_succ (mem_range.mp hj)) _

theorem expansion (k : ℕ) (hk : k+1 ≤ K.card) (b : ℝ) (r : ℕ → ℝ)
    (hb : ∀ A : Labels, A.card = k+1 → ∀ x ∈ I, |D.B A x| ≤ b)
    (hr : ∀ S V : Labels, Disjoint S V → S.card + V.card = k+1 →
      ∀ x ∈ I, |D.C S V x| ≤ r S.card) :
    |D.B ∅ 1 - ∑ j ∈ range (k+1), D.coeff K j 1 / (j ! : ℝ)| ≤
      b / (k ! : ℝ) + ∑ j ∈ range (k+1), r j / ((k-j)! : ℝ) / (j ! : ℝ) := by
  refine oneRow k (fun n hn => D.taylor_identity K n (by omega))
    (D.db.smooth (disjoint_empty_left _) (k+1) |>.of_le (by simp))
    (fun j _ => (D.coeff_smooth K j (k-j+1)).of_le (by simp)) ?_ ?_
  · intro x hx
    have h := D.db.jet (disjoint_empty_left (range (k+1))) hx
    rw [card_range] at h
    rw [derivOn,h]
    exact hb _ (card_range _) x hx
  · intro j hj x hx
    rw [D.coeff_jet K _ _ hx]
    apply abs_poolAverage_le K (by omega)
    intro S hS
    obtain ⟨hSK,hs⟩ := mem_powersetCard.mp hS
    have hcard : k-j+1 ≤ (K \ S).card := by rw [card_sdiff_of_subset hSK, hs]; omega
    obtain ⟨V,hv,hvc⟩ := exists_subset_card_eq hcard
    have hd : Disjoint S V := Disjoint.mono_right hv disjoint_sdiff
    have h := (D.dc S).jet hd hx
    rw [hvc] at h
    unfold derivOn
    rw [h, ← hs]
    exact hr S V hd (by omega) x hx

end PairFlow

end
end SKSharp.Cavity
