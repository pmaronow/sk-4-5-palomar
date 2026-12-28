module
public import LowerWindowRough
public import LowerScale

@[expose] public section

open Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerTruncation
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 1000000

theorem divide_powers_le {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {a b c : ℕ}
    (h : b+c ≤ a) : t^a/t^b ≤ t^c := by
  apply (div_le_iff₀ (pow_pos ht _)).mpr
  rw [← pow_add,add_comm c b]
  exact pow_le_pow_of_le_one ht.le ht₁ h

theorem direction_at_scale {D : Trial} (hρ : 0 < D.ρ) {t d κ C B A : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hd : t^32 ≤ d) (hκ : 0 < κ)
    (_hC : 0 ≤ C) (hB : 0 ≤ B) (hM : clockMass D.N D.β D.ρ = D.β^2/t^192)
    (z e k : ℕ) (he : e+z ≤ 127) (hA : A ≤ (B*d/t^z)^(k+2)) :
    let p := k+2
    let m := 128*p
    let V := max (C*16*((k:ℝ)+2)) 8
    let W := 1728*V*B/(D.β^2*κ^2)
    directionalBudget D d (t^32) κ (C/t^32) A t⁻¹ m k ≤
      2^p*(W^p+16^p*(10*m.factorial))*t^(e*p) := by
  let p := k+2
  let m := 128*p
  let V := max (C*16*((k:ℝ)+2)) (8:ℝ)
  let W := 1728*V*B/(D.β^2*κ^2)
  let R := t⁻¹
  let G := 432/(clockMass D.N D.β D.ρ*(κ*(d/2))^2)
  have hd' := (pow_pos ht 32).trans_le hd
  have hV : 0 ≤ V := (by norm_num : (0:ℝ) ≤ 8).trans (le_max_right _ _)
  have hG : 0 < G := by
    have hhM := clockMass_pos D hρ
    dsimp [G]
    positivity
  have hU : max ((C/t^32)*16*((k:ℝ)+2)) (8/t^32) = V/t^32 := by
    have heq : (C/t^32)*16*((k:ℝ)+2) = (C*16*((k:ℝ)+2))/t^32 := by ring
    rw [heq]
    exact max_div_div_right (pow_nonneg ht.le 32) _ _
  have hMain : (R*G*(V/t^32))^p*A ≤ W^p*t^(e*p) := by
    have hX : 0 ≤ R*G*(V/t^32) := by dsimp [R]; positivity
    refine (mul_le_mul_of_nonneg_left hA (pow_nonneg hX _)).trans ?_
    rw [← mul_pow,pow_mul t e p,← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hX (by positivity : 0 ≤ B*d/t^z)) ?_ _
    dsimp [R,G,W]
    rw [hM]
    exact window_scale_factor D.positiveBeta hκ hV hB ht ht₁ hd he
  have hTail : 10*(m.factorial:ℝ)/R^m ≤ (10*m.factorial)*t^(e*p) := by
    rw [show R^m = (t^m)⁻¹ from inv_pow ..,div_inv_eq_mul]
    have hN : e*p ≤ m := Nat.mul_le_mul_right p (by omega)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht₁ hN) (by positivity)
  change 2^p*((R*G*max ((C/t^32)*16*((k:ℝ)+2)) (8/t^32))^p*A +
      16^p*(10*m.factorial/R^m)) ≤ _
  rw [hU]
  have hB' := mul_le_mul_of_nonneg_left hTail (by positivity : 0 ≤ (16:ℝ)^p)
  exact (mul_le_mul_of_nonneg_left (add_le_add hMain hB') (by positivity : 0 ≤ (2:ℝ)^p)).trans_eq (by ring)

theorem smallTail_at_scale {D : Trial} {t d : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hd : d ≤ 1) (hM : clockMass D.N D.β D.ρ = D.β^2/t^192)
    (e k : ℕ) (he : e ≤ 127) :
    smallTailBudget D d (meshDepth (k+2) t) k ≤ 16^(k+2)*D.β^2*t^(e*(k+2)) := by
  let p := k+2
  let j := meshDepth p t
  have hD : 2*dyadicLag d j = d/(2*(2:ℝ)^j) := by
    unfold dyadicLag
    ring
  have hc := meshDepth_decay ht p
  change t⁻¹^(512*p) ≤ (2:ℝ)^j at hc
  rw [inv_pow] at hc
  have hp : 1 ≤ (2:ℝ)^j*t^(512*p) :=
    (div_le_iff₀ (pow_pos ht _)).mp (by simpa only [one_div] using hc)
  have hv : 2*dyadicLag d j ≤ t^(512*p) := by
    rw [hD]
    apply (div_le_iff₀ (by positivity : 0 < 2*(2:ℝ)^j)).mpr
    nlinarith only [hd,hp]
  unfold smallTailBudget
  rw [hM]
  calc
    _ ≤ 16^p*(D.β^2/t^192*t^(512*p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
    _ = 16^p*D.β^2*(t^(512*p)/t^192) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply divide_powers_le ht ht₁
      have hp' : 2 ≤ p := by dsimp [p]; omega
      have hh : e*p ≤ 127*p := Nat.mul_le_mul_right p he
      change 192+e*p ≤ 512*p
      exact (Nat.add_le_add_left hh 192).trans (by omega)

theorem direction_sum_at_scale {D : Trial} {t d κ C A : ℝ} {e f k m : ℕ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hf : f+2 ≤ e)
    {W : ℝ} (hW : 0 ≤ W)
    (hB : directionalBudget D d (t^32) κ C A t⁻¹ m k ≤ W*t^(e*(k+2)))
    (hT : smallTailBudget D d (meshDepth (k+2) t) k ≤ W*t^(e*(k+2))) :
    roughDirectionBudget D d (t^32) κ C A t⁻¹ m k (meshDepth (k+2) t) ≤
      3^(k+3)*(1024*((k:ℝ)+2)+2)^(2*(k+2))*W*t^(f*(k+2)) := by
  let p := k+2
  let j := meshDepth p t
  let U := ((j:ℝ)+2)
  let G := W*t^(e*p)
  let J := 1024*((k:ℝ)+2)+2
  have hU₁ : 1 ≤ U := by
    dsimp [U]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hU₀ : 0 ≤ U := zero_le_one.trans hU₁
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hj : (j:ℝ) ≤ U := by dsimp [U]; linarith
  have hUG : 1 ≤ U^(p+1) := one_le_pow₀ hU₁
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hUj : U ≤ J/t := by
    simpa only [U,J,j,p,Nat.cast_add,Nat.cast_ofNat] using meshDepth_bound ht ht₁ p
  change U^(k+1)*(3^p*directionalBudget D d (t^32) κ C A t⁻¹ m k +
    (3*(j:ℝ))^p*(j:ℝ)*directionalBudget D d (t^32) κ C A t⁻¹ m k +
      3^p*smallTailBudget D d j k) ≤ _
  calc
    _ ≤ U^(k+1)*(3^p*G+(3*(j:ℝ))^p*(j:ℝ)*G+3^p*G) := by gcongr
    _ ≤ U^(k+1)*(3^p*U^(p+1)*G+3^p*U^(p+1)*G+3^p*U^(p+1)*G) := by
      have hfirst : 3^p*G ≤ 3^p*U^(p+1)*G := by
        have hf₁ := mul_le_mul_of_nonneg_left hUG (by positivity : 0 ≤ (3:ℝ)^p)
        rw [mul_one] at hf₁
        exact mul_le_mul_of_nonneg_right hf₁ hG
      have hsecond : (3*(j:ℝ))^p*(j:ℝ)*G ≤ 3^p*U^(p+1)*G := by
        rw [mul_pow,pow_succ]
        calc
          _ = 3^p*((j:ℝ)^p*(j:ℝ))*G := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul
              (pow_le_pow_left₀ (by positivity) hj _) hj (by positivity) (pow_nonneg hU₀ _)) (by positivity)) hG
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hfirst hsecond) hfirst) (by positivity)
    _ = 3^(k+3)*U^(2*p)*G := by
      have hp : (k+1)+(p+1) = 2*p := by dsimp [p]; omega
      rw [← hp,pow_add,show (k+3:ℕ) = p+1 from rfl,pow_succ]
      ring
    _ ≤ 3^(k+3)*(J/t)^(2*p)*G := by gcongr
    _ = 3^(k+3)*J^(2*p)*W*(t^(e*p)/t^(2*p)) := by rw [div_pow]; unfold G; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply divide_powers_le ht ht₁
      rw [← add_mul]
      exact Nat.mul_le_mul_right p (by omega)

theorem score_from_direction_at_scale {D : Trial} {t d κ C K A : ℝ} {e f k m j : ℕ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hf : f+32 ≤ e) (hK : 0 ≤ K) {W : ℝ} (hW : 0 ≤ W)
    (hB : roughDirectionBudget D d (t^32) κ C A t⁻¹ m k j ≤ W*t^(e*(k+2))) :
    let p := k+2
    let U := 4*K*(1+((k:ℝ)+2)^2)
    roughScoreBudget D d (t^32) κ C (K/t^32) A t⁻¹ m k j ≤
      2^(2*p)*(U^p+2^(2*p))*W*t^(f*p) := by
  let p := k+2
  let U := 4*K*(1+((k:ℝ)+2)^2)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hE : t^(32*p) ≤ 1 := pow_le_one₀ ht.le ht₁
  have hP : 0 < t^(32*p) := pow_pos ht _
  have h2 : (2:ℝ)^(2*p) ≤ 2^(2*p)/t^(32*p) := le_div_self (by positivity) hP hE
  change 2^(2*p)*((4*(K/t^32)*(1+((k:ℝ)+2)^2))^p+2^(2*p))*_ ≤ _
  have hu : 4*(K/t^32)*(1+((k:ℝ)+2)^2) = U/t^32 := by dsimp [U]; ring
  rw [hu,div_pow,← pow_mul]
  calc
    _ ≤ 2^(2*p)*(U^p/t^(32*p)+2^(2*p)/t^(32*p))*(W*t^(e*p)) := by
      calc
        _ ≤ 2^(2*p)*(U^p/t^(32*p)+2^(2*p))*(W*t^(e*p)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        _ ≤ _ := by gcongr
    _ = 2^(2*p)*(U^p+2^(2*p))*W*(t^(e*p)/t^(32*p)) := by rw [← add_div]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply divide_powers_le ht ht₁
      rw [← add_mul]
      exact Nat.mul_le_mul_right p (by omega)

end
end SKSharp.LowerTruncation
