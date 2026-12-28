module
public import LowerBudgetScale
public import PathBudget

@[expose] public section

open Set SKUpper

namespace SKSharp.BudgetScale
noncomputable section
open SKSharp.Path

def balanced (t W L B v K E R : ℝ) (m j l : ℕ) : Budget :=
  ⟨t^50,L,W,m,j,B,t^20,t^25,v,t^25,K,2*B,l,E,R⟩

theorem delay_bound {t L B : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (_hL : 0 ≤ L) (hB : 1 ≤ B) (m j : ℕ)
    (hJ : (j:ℝ)+1 ≤ t⁻¹) (_hD : ((2*m:ℕ):ℝ) + 1 ≥ 0)
    (hX : (((2*m:ℕ):ℝ)+1)^3*L ≤ t⁻¹)
    (hP : (2*B)^(2*j+2) ≤ t⁻¹) :
    DelayData.penalty (2*m) j (t^25) (t^50) L B (t^20) ≤ 9*t^18 := by
  let S := B+t^20
  have hB₀ := (zero_lt_one.trans_le hB).le
  have hS : 0 ≤ S := by unfold S; positivity
  have hs : S ≤ 2*B := by
    have hd : t^20 ≤ 1 := pow_le_one₀ ht.le ht₁
    unfold S
    linarith only [hB,hd]
  have hB₂ : 1 ≤ 2*B := by linarith only [hB]
  have hP₁ : S^(j+1) ≤ t⁻¹ :=
    ((pow_le_pow_left₀ hS hs _).trans
      (pow_le_pow_right₀ hB₂ (by omega : j+1 ≤ 2*j+2))).trans hP
  have hP₀ : S^j ≤ t⁻¹ :=
    ((pow_le_pow_left₀ hS hs _).trans
      (pow_le_pow_right₀ hB₂ (by omega : j ≤ 2*j+2))).trans hP
  have h₁ : 4*(((j:ℝ)+1)*t^20*S^j) ≤ 4*t^18 := by
    calc
      _ ≤ 4*(t⁻¹*t^20*t⁻¹) := by gcongr
      _ = _ := by
        have h : t^(20:ℕ) = t^18*t^2 := by rw [← pow_add]
        rw [h,pow_two]
        field_simp
  have h₂ : 3*t^25*S^(j+1) ≤ 3*t^18 := by
    calc
      _ ≤ 3*t^25*t⁻¹ := mul_le_mul_of_nonneg_left hP₁ (by positivity)
      _ = 3*t^24 := by
        rw [show (25:ℕ)=24+1 by decide,pow_add,pow_one,← mul_assoc,mul_assoc (3*t^24),mul_inv_cancel₀ ht.ne',mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht₁ (by decide : 18 ≤ 24)) (by norm_num)
  have h₃ : (((2*m:ℕ):ℝ)+1)^3*S^(j+1)/t^25*(L*(2*t^50)) ≤ 2*t^18 := by
    calc
      _ = ((((2*m:ℕ):ℝ)+1)^3*L)*S^(j+1)*(2*t^25) := by
        rw [show (50:ℕ)=25+25 by decide,pow_add]
        field_simp
        ring
      _ ≤ (t⁻¹*t⁻¹)*(2*t^25) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hX hP₁ (pow_nonneg hS _) (inv_nonneg.mpr ht.le)) (by positivity)
      _ = 2*t^23 := by
        rw [show (25:ℕ)=23+2 by decide,pow_add,pow_two]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht₁ (by decide : 18 ≤ 23)) (by norm_num)
  change 4*(((j:ℝ)+1)*t^20*S^j)+3*t^25*S^(j+1)+
    (((2*m:ℕ):ℝ)+1)^3*S^(j+1)/t^25*(L*(2*t^50)) ≤ _
  linarith only [h₁,h₂,h₃]

theorem truncation_bound {t K E B : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (_hK : 0 ≤ K) (hK' : K ≤ t⁻¹) (hE : 0 ≤ E) (hE' : E ≤ t^299)
    (hB : 1 ≤ B) (j l : ℕ) (hP : (2*B)^(2*j+2) ≤ t⁻¹)
    (hl : ((2:ℝ)^l)⁻¹ ≤ t^1000) :
    Path.truncation K (2*B) E B (2*j) l ≤ 5*t^297 := by
  have hB₀ := zero_lt_one.trans_le hB
  have hB₂ : 1 ≤ 2*B := by linarith only [hB]
  have hPow : (2*B)^(2*j) ≤ t⁻¹ :=
    (pow_le_pow_right₀ hB₂ (by omega : 2*j ≤ 2*j+2)).trans hP
  have hPow' : B^(2*j) ≤ t⁻¹ := (pow_le_pow_left₀ hB₀.le (by linarith only [hB]) _).trans hPow
  have ha : (2*B)^(2*j)*E ≤ t^298 := by
    have hh := mul_le_mul hPow hE' hE (inv_nonneg.mpr ht.le)
    refine hh.trans_eq ?_
    rw [show (299:ℕ)=298+1 by decide,pow_add,pow_one]
    field_simp
  have hb : (4/(2*B)^l)*B^(2*j+l) ≤ 4*t^298 := by
    have he : (4/(2*B)^l)*B^(2*j+l) = 4*B^(2*j)*((2:ℝ)^l)⁻¹ := by
      rw [pow_add,mul_pow]
      field_simp
    rw [he]
    calc
      _ ≤ 4*t⁻¹*t^1000 := by gcongr
      _ = 4*t^999 := by
        rw [show (1000:ℕ)=999+1 by decide,pow_add,pow_one]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht₁ (by decide : 298 ≤ 999)) (by norm_num)
  have hx : 0 ≤ (2*B)^(2*j)*E+(4/(2*B)^l)*B^(2*j+l) := by positivity
  unfold Path.truncation
  calc
    _ ≤ t⁻¹*(5*t^298) :=
      mul_le_mul hK' (by linarith only [ha,hb]) hx (inv_nonneg.mpr ht.le)
    _ = _ := by
      rw [show (298:ℕ)=297+1 by decide,pow_add,pow_one]
      field_simp

theorem deviation_bound {t W K E B : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hW : t^100 ≤ W) (hK : 0 ≤ K) (hK' : K ≤ t⁻¹)
    (hE : 0 ≤ E) (hE' : E ≤ t^299) (hB : 1 ≤ B)
    (m j l : ℕ) (hJ : (j:ℝ)+1 ≤ t⁻¹) (hM : 1+((m:ℝ)+1)^2 ≤ t⁻¹)
    (hP : (2*B)^(2*j+2) ≤ t⁻¹) (hl : ((2:ℝ)^l)⁻¹ ≤ t^1000) :
    deviation (energyPrice W K (2*B) E B j l) m ≤ 5*t^47 := by
  have hW₀ : 0 < W := (pow_pos ht _).trans_le hW
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hT := truncation_bound ht ht₁ hK hK' hE hE' hB j l hP hl
  have hT₀ : 0 ≤ Path.truncation K (2*B) E B (2*j) l := by unfold Path.truncation; positivity
  have h : 2*((j:ℝ)+1)/W ≤ (2:ℝ)/(t^101) := by
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos ht 100) hW).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by norm_num))
      (pow_nonneg ht.le 100)).trans_eq ?_
    rw [pow_succ]
    ring
  have h' : (2*((j:ℝ)+1)/W)^2 ≤ 4/t^202 := by
    refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
    rw [div_pow,← pow_mul]
    norm_num
  have he : energyPrice W K (2*B) E B j l ≤ 20*t^95 := by
    unfold energyPrice
    refine (mul_le_mul h' hT hT₀ (by positivity)).trans_eq ?_
    rw [show (297:ℕ)=95+202 by decide,pow_add]
    field_simp
    ring
  unfold deviation
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hE₀ : 0 ≤ energyPrice W K (2*B) E B j l := by unfold energyPrice; positivity
  calc
    _ ≤ t⁻¹*(20*t^95) := mul_le_mul hM he hE₀ (inv_nonneg.mpr ht.le)
    _ = 20*t^94 := by
      rw [show (95:ℕ)=94+1 by decide,pow_add,pow_one]
      field_simp
    _ ≤ 25*t^94 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht.le _)
    _ = _ := by rw [mul_pow,← pow_mul]; norm_num

theorem leafCorrection_bound {t W v E B : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hW : t^100 ≤ W) (hv : t ≤ v) (hE : 0 ≤ E) (hE' : E ≤ t^299)
    (hB : 1 ≤ B) (j : ℕ) (hJ : (j:ℝ)+1 ≤ t⁻¹) (hP : (2*B)^(2*j+2) ≤ t⁻¹) :
    ((j:ℝ)+1)*((v*W^2*t^25)⁻¹*E+t^25*B^(2*j)) ≤ 2*t^23 := by
  have hW₀ := (pow_pos ht 100).trans_le hW
  have hv₀ := ht.trans_le hv
  have hB₀ := zero_lt_one.trans_le hB
  have hV : t^226 ≤ v*W^2*t^25 := by
    rw [show (226:ℕ)=1+100*2+25 by decide,pow_add t (1+100*2) 25,pow_add t 1,
      pow_one, pow_mul t 100 2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hv (pow_le_pow_left₀ (pow_nonneg ht.le 100) hW 2)
        (sq_nonneg _) hv₀.le) (by positivity)
  have hV₀ : 0 < v*W^2*t^25 := by positivity
  have ha : (v*W^2*t^25)⁻¹*E ≤ t^24 := by
    rw [mul_comm,← div_eq_mul_inv]
    calc
      _ ≤ t^299/(t^226) := div_le_div₀ (pow_nonneg ht.le _) hE' (pow_pos ht 226) hV
      _ = t^73 := by rw [show (299:ℕ)=73+226 by decide,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]
      _ ≤ _ := pow_le_pow_of_le_one ht.le ht₁ (by decide)
  have hb : t^25*B^(2*j) ≤ t^24 := by
    have hp := (pow_le_pow_left₀ hB₀.le (show B ≤ 2*B by linarith only [hB]) (2*j)).trans
      ((pow_le_pow_right₀ (show (1:ℝ) ≤ 2*B by linarith only [hB]) (by omega)).trans hP)
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg ht.le _)).trans_eq (by
      rw [show (25:ℕ)=24+1 by decide,pow_add,pow_one,mul_assoc,mul_inv_cancel₀ ht.ne',mul_one])
  have hs : 0 ≤ (v*W^2*t^25)⁻¹*E+t^25*B^(2*j) := by positivity
  exact (mul_le_mul hJ (show (v*W^2*t^25)⁻¹*E+t^25*B^(2*j) ≤ 2*t^24 by linarith only [ha,hb]) hs (inv_nonneg.mpr ht.le)).trans_eq (by
    rw [show (24:ℕ)=23+1 by decide,pow_add,pow_one]
    field_simp)

theorem loss_bound {t W L B v K E R : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hW : t^100 ≤ W) (hL : 0 ≤ L) (hB : 1 ≤ B) (hv : t ≤ v)
    (hK : 0 ≤ K) (hK' : K ≤ t⁻¹) (hE : 0 ≤ E) (hE' : E ≤ t^299)
    (m j l : ℕ) (hJ : (j:ℝ)+1 ≤ t⁻¹) (hX : (((2*m:ℕ):ℝ)+1)^3*L ≤ t⁻¹)
    (hM : 1+((m:ℝ)+1)^2 ≤ t⁻¹)
    (hP : (2*B)^(2*j+2) ≤ t⁻¹) (hl : ((2:ℝ)^l)⁻¹ ≤ t^1000) :
    let b := balanced t W L B v K E R m j l
    4*b.error+b.delay ≤ 73*t^18 := by
  have hD := delay_bound ht ht₁ hL hB m j hJ (by positivity) hX hP
  have hE₀ := deviation_bound ht ht₁ hW hK hK' hE hE' hB m j l hJ hM hP hl
  have hE₁ := leafCorrection_bound ht ht₁ hW hv hE hE' hB j hJ hP
  have hpow (k : ℕ) (hk : 18 ≤ k) : t^k ≤ t^18 := pow_le_pow_of_le_one ht.le ht₁ hk
  unfold balanced Budget.error Budget.delay DelayData.leafLoss
  linarith only [hD,hE₀,hE₁,hpow 47 (by decide),hpow 23 (by decide)]

end
end SKSharp.BudgetScale
