module
public import KMovingRectangleAlgebra
public import RowCumulant

@[expose] public section

open Set MeasureTheory SKUpper
open scoped Classical BigOperators

namespace SKSharp.Moving
noncomputable section

open SKSharp.Cavity

def cumulantRectangleCap (B : ℝ) : ℕ→ℝ
  | 0 => B
  | n+1 => B+(2:ℝ)^(n+1)*(4*cumulantRectangleCap B n*B)

theorem cumulantRectangleCap_nonneg {B : ℝ} (hB : 0≤B) (n : ℕ) :
    0≤cumulantRectangleCap B n := by
  induction n with
  | zero => exact hB
  | succ n ih => unfold cumulantRectangleCap; positivity

theorem cumulantRectangleCap_mono {B : ℝ} (hB : 1≤B) : Monotone (cumulantRectangleCap B) := by
  apply monotone_nat_of_le_succ
  intro n
  have hb : 0≤B := zero_le_one.trans hB
  have hC := cumulantRectangleCap_nonneg hb n
  have h₀ : (1:ℝ)≤4*B := (by norm_num : (1:ℝ)≤4*1).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have h₁ : (1:ℝ)≤(2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
  change cumulantRectangleCap B n≤B+(2:ℝ)^(n+1)*(4*cumulantRectangleCap B n*B)
  calc
    cumulantRectangleCap B n ≤ cumulantRectangleCap B n*(4*B) := le_mul_of_one_le_right hC h₀
    _ = 4*cumulantRectangleCap B n*B := by ring
    _ ≤ (2:ℝ)^(n+1)*(4*cumulantRectangleCap B n*B) :=
      le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by norm_num) hC) hb) h₁
    _ ≤ _ := le_add_of_nonneg_left hb

set_option maxHeartbeats 1500000 in
theorem Rectangle.cumulant {L R : StieltjesFunction Level} {B : ℝ} (hB : 1≤B)
    (m : Level→Level→ScalarMoment) (A : Labels)
    (h : ∀ b U, U⊆A → Rectangle L R B (fun x y => m x y b U)) :
    Rectangle L R (cumulantRectangleCap B A.card) (fun x y => SKSharp.Cavity.cumulant (m x y) A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    cases hcard : A.card with
    | zero =>
      obtain rfl := Finset.card_eq_zero.mp hcard
      simpa only [cumulant_empty,cumulantRectangleCap,Finset.card_empty] using h true ∅ le_rfl
    | succ n =>
      let S := A.powerset.erase A
      let F (U : Labels) (x y : Level) := SKSharp.Cavity.cumulant (m x y) U*m x y false (A \ U)
      let C := 4*cumulantRectangleCap B n*B
      have hF (U : Labels) (hU : U∈S) : Rectangle L R C (F U) := by
        have hsub : U⊆A := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
        have hlt : U⊂A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,(Finset.mem_erase.mp hU).1⟩
        have hc : U.card≤n := by
          have he := Finset.card_lt_card hlt
          rw [hcard] at he
          exact Nat.le_of_lt_succ he
        have hu := (ih U hlt (fun b V hV => h b V (hV.trans hsub))).mono_bound
          (cumulantRectangleCap_mono hB hc)
        exact hu.mul (h false _ Finset.sdiff_subset)
      have hN : (S.card:ℝ)≤(2:ℝ)^(n+1) := by
        rw [←Nat.cast_ofNat (n := 2) (R := ℝ),←Nat.cast_pow,←hcard,←Finset.card_powerset]
        exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
      have hC : 0≤C := mul_nonneg (mul_nonneg (by norm_num) (cumulantRectangleCap_nonneg (zero_le_one.trans hB) n))
        (zero_le_one.trans hB)
      have hSum := (Rectangle.sum S F (fun _ => C) hF).mono_bound
        (show (∑ _∈S,C)≤(2:ℝ)^(n+1)*C from by rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hN hC)
      have hEq : (fun x y => SKSharp.Cavity.cumulant (m x y) A) = (fun x y => m x y true A-∑ U∈S,F U x y) := by
        funext x y
        exact cumulant_eq (m x y) A
      rw [hEq]
      exact (h true A le_rfl).sub hSum

end
end SKSharp.Moving
