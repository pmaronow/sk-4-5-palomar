module
public import KScalarSymbolicSlot
public import KSitesImageClock
public import KSitesScalarMask

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical BigOperators

noncomputable section

namespace SKSharp.Cavity

def cumulantMoveCap : ℕ → ℝ
  | 0 => 1
  | n+1 => 1+(2:ℝ)^(n+1)*(cumulantMoveCap n+(2:ℝ)^((n+1)^2))

theorem cumulantMoveCap_nonneg (n : ℕ) : 0≤cumulantMoveCap n := by
  induction n with
  | zero => norm_num [cumulantMoveCap]
  | succ n ih => unfold cumulantMoveCap; positivity

theorem cumulantMoveCap_mono : Monotone cumulantMoveCap := by
  apply monotone_nat_of_le_succ
  intro n
  have h := cumulantMoveCap_nonneg n
  have h' : (1:ℝ)≤2^(n+1) := one_le_pow₀ (by norm_num)
  change cumulantMoveCap n≤1+(2:ℝ)^(n+1)*(cumulantMoveCap n+(2:ℝ)^((n+1)^2))
  exact (le_mul_of_one_le_left h h').trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0≤(2:ℝ)^((n+1)^2))) (by positivity)).trans
      (le_add_of_nonneg_left zero_le_one))

set_option maxHeartbeats 1800000 in
theorem cumulant_move_le (m m' : ScalarMoment) (A : Labels) {e : ℝ} (he : 0≤e)
    (hm : ∀ b S, S⊆A → |m b S|≤1) (hm' : ∀ b S, S⊆A → |m' b S|≤1)
    (hd : ∀ b S, S⊆A → |m' b S-m b S|≤e) :
    |cumulant m' A-cumulant m A|≤cumulantMoveCap A.card*e := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    cases hcard : A.card with
    | zero =>
      obtain rfl := Finset.card_eq_zero.mp hcard
      simpa only [cumulant_empty,cumulantMoveCap,Finset.card_empty,one_mul] using hd true ∅ le_rfl
    | succ n =>
      let S := A.powerset.erase A
      let H (U : Labels) := cumulant m' U*m' false (A \ U)-cumulant m U*m false (A \ U)
      let K := cumulantMoveCap n+(2:ℝ)^((n+1)^2)
      have hk : 0≤K := add_nonneg (cumulantMoveCap_nonneg _) (by positivity)
      have hS (U : Labels) (hU : U∈S) : U⊂A :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2,(Finset.mem_erase.mp hU).1⟩
      have hb (U : Labels) (hU : U∈S) : |H U|≤K*e := by
        have hsub := (hS U hU).1
        have hc : U.card≤n := by
          have ht := Finset.card_lt_card (hS U hU)
          rw [hcard] at ht
          exact Nat.le_of_lt_succ ht
        have hPrev := ih U (hS U hU) (fun b V hV => hm b V (hV.trans hsub))
          (fun b V hV => hm' b V (hV.trans hsub)) (fun b V hV => hd b V (hV.trans hsub))
        have hAbs := abs_cumulant_le (A := U) m zero_le_one
          (fun V hV => hm true V (hV.trans hsub)) (fun V hV => hm false V (hV.trans hsub))
        have hAbs' : |cumulant m U| ≤ (2:ℝ)^((n+1)^2) := by
          simp only [one_mul] at hAbs
          exact hAbs.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.succ_le_succ hc) 2))
        have hP : |cumulant m' U-cumulant m U|≤cumulantMoveCap n*e :=
          hPrev.trans (mul_le_mul_of_nonneg_right (cumulantMoveCap_mono hc) he)
        have hD : |m' false (A \ U)-m false (A \ U)|≤e := hd false _ Finset.sdiff_subset
        have hM : |m' false (A \ U)|≤1 := hm' false _ Finset.sdiff_subset
        unfold H
        rw [show cumulant m' U*m' false (A \ U)-cumulant m U*m false (A \ U) =
          (cumulant m' U-cumulant m U)*m' false (A \ U)+cumulant m U*(m' false (A \ U)-m false (A \ U)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        exact (add_le_add (mul_le_mul hP hM (abs_nonneg _) (mul_nonneg (cumulantMoveCap_nonneg n) he))
          (mul_le_mul hAbs' hD (abs_nonneg _) (by positivity))).trans_eq (by dsimp only [K]; ring)
      have hn : (S.card:ℝ)≤2^(n+1) := by
        rw [←Nat.cast_ofNat (n := 2) (R := ℝ),←Nat.cast_pow,←hcard,←Finset.card_powerset]
        exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
      have hR : cumulant m' A-cumulant m A=m' true A-m true A-∑ U∈S,H U := by
        rw [cumulant_eq m' A,cumulant_eq m A]
        unfold H S
        rw [Finset.sum_sub_distrib]
        ring
      have hs : |∑ U∈S,H U| ≤ (2:ℝ)^(n+1)*(K*e) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun U hU => hb U hU)).trans
          (by rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hn (mul_nonneg hk he)))
      rw [hR]
      exact ((abs_sub _ _).trans (add_le_add (hd true A le_rfl) hs)).trans_eq
        (by dsimp only [cumulantMoveCap,K]; ring)

end SKSharp.Cavity

namespace SKSharp.Heat

variable {X : Type}

mutual
  theorem CompactTree.ordered_weak_retime {φ : ClockLevel → ClockLevel} (hφ : Monotone φ)
      (a : ClockLevel) (T : CompactTree X) (h : Deletion.Ordered a T) :
      Deletion.Ordered (φ a) (T.retimeClocks φ) := by
    cases T with
    | leaf A => trivial
    | fork p cs => exact ⟨hφ h.1,CompactForest.ordered_weak_retime hφ p cs h.2⟩
  termination_by structural T

  theorem CompactForest.ordered_weak_retime {φ : ClockLevel → ClockLevel} (hφ : Monotone φ)
      (a : ClockLevel) (cs : CompactForest X) (h : Deletion.OrderedForest a cs) :
      Deletion.OrderedForest (φ a) (cs.retimeClocks φ) := by
    cases cs with
    | nil => trivial
    | cons T ts => exact ⟨CompactTree.ordered_weak_retime hφ a T h.1,CompactForest.ordered_weak_retime hφ a ts h.2⟩
  termination_by structural cs
end

theorem CompactTree.retime_update_comp (T : CompactTree X) (σ φ : ClockLevel → ClockLevel) (u p : ClockLevel) :
    (T.retimeClocks (Function.update σ u p)).retimeClocks φ =
      T.retimeClocks (Function.update (φ ∘ σ) u (φ p)) := by
  rw [CompactTree.retime_comp]
  congr 1
  funext q
  by_cases h : q=u
  · subst q; simp only [Function.comp_apply,Function.update_self]
  · simp only [Function.comp_apply,Function.update_of_ne h]

end SKSharp.Heat

end

namespace SKSharp.Heat.Sites

open MarkedNames Cavity SKSharp.Scalar

noncomputable section

variable {O : Type} [Fintype O] {n : ℕ}

set_option maxHeartbeats 1400000 in
theorem scalarFactor_symbolicSlot_lipschitz (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (a b : O) (hab : a≠b) (A : Labels) (T : CompactTree (Name O))
    (σ : ClockLevel → ClockLevel) (u q p : ClockLevel) (hU : T.windowForks {u}=u ::ₘ 0)
    (hL : T.labels=(active A).val)
    (hQ : Deletion.Ordered 0 (T.retimeClocks (Function.update σ u q)))
    (hP : Deletion.Ordered 0 (T.retimeClocks (Function.update σ u p))) :
    let Tq := T.retimeClocks (Function.update σ u q)
    let Tp := T.retimeClocks (Function.update σ u p)
    |scalarFactor Q μ (pair a b) A Tp-scalarFactor Q μ (pair a b) A Tq|≤
      cumulantMoveCap A.card*(scalarMovingSlopeCap (Real.sqrt Q.scalarRate) T.size T.size*
        |(Q.levelClock p:ℝ)-Q.levelClock q|) := by
  intro Tq Tp
  let φ := Q.levelClock
  let β := Real.sqrt Q.scalarRate
  have hβ : β≠0 := (Real.sqrt_pos.mpr Q.scalarRate_pos).ne'
  let e := scalarMovingSlopeCap β T.size T.size*|(φ p:ℝ)-φ q|
  have he : 0≤e := mul_nonneg (scalarMovingSlopeCap_nonneg β _ _) (abs_nonneg _)
  let m (flag : Bool) (U : Labels) := Q.m μ (pair a b) flag U Tq
  let m' (flag : Bool) (U : Labels) := Q.m μ (pair a b) flag U Tp
  have hMq (flag : Bool) (U : Labels) (h : U⊆A) :
      m flag U = scalarSelected β (μ.map φ) (siteMask a b flag U)
        (T.retimeClocks (Function.update (φ ∘ σ) u (φ q))) := by
    have hM := m_pair_selected Q μ a b hab flag h Tq (forward 0 Tq hQ)
      ((CompactTree.retime_labels _ _).trans hL)
    rw [show m flag U=Q.m μ (pair a b) flag U Tq from rfl,hM]
    rw [show Tq.retimeClocks φ=T.retimeClocks (Function.update (φ ∘ σ) u (φ q)) from T.retime_update_comp σ φ u q]
  have hMp (flag : Bool) (U : Labels) (h : U⊆A) :
      m' flag U = scalarSelected β (μ.map φ) (siteMask a b flag U)
        (T.retimeClocks (Function.update (φ ∘ σ) u (φ p))) := by
    have hM := m_pair_selected Q μ a b hab flag h Tp (forward 0 Tp hP)
      ((CompactTree.retime_labels _ _).trans hL)
    rw [show m' flag U=Q.m μ (pair a b) flag U Tp from rfl,hM]
    rw [show Tp.retimeClocks φ=T.retimeClocks (Function.update (φ ∘ σ) u (φ p)) from T.retime_update_comp σ φ u p]
  have hFq : Deletion.Ordered 0 (T.retimeClocks (Function.update (φ ∘ σ) u (φ q))) := by
    rw [←T.retime_update_comp σ φ u q,←Q.levelClock_zero]
    exact Tq.ordered_weak_retime Q.levelClock_mono 0 hQ
  have hFp : Deletion.Ordered 0 (T.retimeClocks (Function.update (φ ∘ σ) u (φ p))) := by
    rw [←T.retime_update_comp σ φ u p,←Q.levelClock_zero]
    exact Tp.ordered_weak_retime Q.levelClock_mono 0 hP
  change |cumulant m' A-cumulant m A|≤cumulantMoveCap A.card*e
  apply cumulant_move_le m m' A he
  · intro flag U h
    rw [hMq flag U h,←Real.norm_eq_abs]
    exact scalarSelected_bound β (μ.map φ) _ _
  · intro flag U h
    rw [hMp flag U h,←Real.norm_eq_abs]
    exact scalarSelected_bound β (μ.map φ) _ _
  · intro flag U h
    rw [hMq flag U h,hMp flag U h,←Real.norm_eq_abs]
    exact maskedScalarTree_symbolicSlot_lipschitz β hβ (μ.map φ) 0 (siteMask a b flag U) T (φ ∘ σ) u hU
      (φ q) (φ p) hFq hFp 0

end
end SKSharp.Heat.Sites
