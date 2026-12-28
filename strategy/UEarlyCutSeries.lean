module
public import UEarlyCutLedger
public import UEarlyCutTestInputs
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Filter SKUpper
open scoped BigOperators

namespace SKSharp.UpperFlank
noncomputable section

def earlyCutSeries (m j : ℕ) : ℝ :=
  (1+(j:ℝ))^m*((2:ℝ)^j)^(-(1/9:ℝ))

theorem earlyCutSeries_nonneg (m j : ℕ) : 0 ≤ earlyCutSeries m j := by
  unfold earlyCutSeries
  positivity

theorem earlyCutSeries_summable (m : ℕ) : Summable (earlyCutSeries m) := by
  let q := (2:ℝ)^(-(1/9:ℝ))
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqN : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.le]; exact hq₁
  have hS : Summable (fun j : ℕ => (j:ℝ)^m*q^j) :=
    summable_pow_mul_geometric_of_norm_lt_one m hqN
  have hShift := (summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^m*q^j) 1).2 hS
  apply (hShift.mul_right q⁻¹).congr
  intro j
  unfold earlyCutSeries q
  rw [← Real.rpow_pow_comm (by norm_num : (0:ℝ)≤2),pow_succ,Nat.cast_add,Nat.cast_one]
  have he : (2:ℝ)^(-(1/9:ℝ)) ≠ 0 := hq.ne'
  field_simp
  ring

set_option maxHeartbeats 1850000 in
theorem early_cut_stage_decay {B C k : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hk : 0 ≤ k) :
    ∃ R : ℝ, 0 < R ∧ ∃ m : ℕ, ∀ (D : Trial) (short : Bool) (j : ℕ),
      let A := D.ρ/hardStart D.N
      let Z := (2:ℝ)^j
      1 ≤ A → (short = false → logSize D.N^k ≤ A^(1/2000:ℝ)) →
      earlyCutCoefficient (B*earlyCutStationarityFactor D short j C k)*earlyCutDecay A Z+
        C*earlyMeanLog D short j k*(A^(-(1/500:ℝ))*Z^(-(1/9:ℝ))) ≤
        R*A^(-(1/2000:ℝ))*earlyCutSeries m j := by
  let M := 4*(1+earlyCutUniversal)*(B*(67*C))
  let R := M+M^(3/2:ℝ)+C
  let m := ⌈2*k⌉₊
  have hU : 0 ≤ earlyCutUniversal := by unfold earlyCutUniversal; positivity
  have hB₀ := zero_lt_one.trans_le hB
  have hC₀ := zero_lt_one.trans_le hC
  have hM : 0 < M := by unfold M; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,hR,m,?_⟩
  intro D short j A Z hA hLong
  let J := 1+(j:ℝ)
  let a := A^(1/2000:ℝ)
  let w := earlyMeanLog D short j k
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hJ : 1 ≤ J := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have hJ₀ := zero_lt_one.trans_le hJ
  have hJk := Real.one_le_rpow hJ hk
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ₀ := zero_lt_one.trans_le hZ
  have ha : 1 ≤ a := Real.one_le_rpow hA (by norm_num)
  have hm : 2*k ≤ (m:ℝ) := Nat.le_ceil _
  have hw := earlyMeanLog_ge_one D short j hk
  have hW : w ≤ a*J^k := by
    cases short
    · change logSize D.N^k ≤ _
      exact (hLong rfl).trans (le_mul_of_one_le_right (zero_le_one.trans ha) hJk)
    · change J^k ≤ a*J^k
      exact le_mul_of_one_le_left (by positivity) ha
  have hW₃₂ : w^(3/2:ℝ) ≤ A^(3/4000:ℝ)*J^(3*k/2) := by
    refine (Real.rpow_le_rpow (zero_le_one.trans hw) hW (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (zero_le_one.trans ha) (Real.rpow_nonneg hJ₀.le _)]
    unfold a
    rw [← Real.rpow_mul hA₀.le,← Real.rpow_mul hJ₀.le]
    congr 2 <;> ring
  have hJpow₁ : J^k ≤ J^m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hm,hk])
  have hJpow₂ : J^(3*k/2) ≤ J^m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hm,hk])
  have hF : 4*(1+earlyCutUniversal)*(B*earlyCutStationarityFactor D short j C k) = M*w := by
    unfold earlyCutStationarityFactor M w; ring
  have h₁ : (M*w)*earlyCutDecay A Z ≤ M*A^(-(1/2000:ℝ))*earlyCutSeries m j := by
    unfold earlyCutDecay
    have hV := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hM.le)
      (show 0 ≤ A^(-(1/750:ℝ))*Z^(-(1/9:ℝ)) by positivity)
    refine hV.trans ?_
    have hAexp : a*A^(-(1/750:ℝ)) ≤ A^(-(1/2000:ℝ)) := by
      unfold a
      rw [← Real.rpow_add hA₀]
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    calc _ = M*(a*A^(-(1/750:ℝ)))*(J^k*Z^(-(1/9:ℝ))) := by ring
      _ ≤ _ := by
        change _ ≤ M*A^(-(1/2000:ℝ))*(J^m*Z^(-(1/9:ℝ)))
        gcongr
  have h₂ : (M*w)^(3/2:ℝ)*earlyCutDecay A Z ≤ M^(3/2:ℝ)*A^(-(1/2000:ℝ))*earlyCutSeries m j := by
    rw [Real.mul_rpow hM.le (zero_le_one.trans hw)]
    unfold earlyCutDecay
    have hV := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW₃₂
      (Real.rpow_nonneg hM.le (3/2:ℝ))) (show 0 ≤ A^(-(1/750:ℝ))*Z^(-(1/9:ℝ)) by positivity)
    refine hV.trans ?_
    have hAexp : A^(3/4000:ℝ)*A^(-(1/750:ℝ)) ≤ A^(-(1/2000:ℝ)) := by
      rw [← Real.rpow_add hA₀]
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    calc _ = M^(3/2:ℝ)*(A^(3/4000:ℝ)*A^(-(1/750:ℝ)))*(J^(3*k/2)*Z^(-(1/9:ℝ))) := by ring
      _ ≤ _ := by
        change _ ≤ M^(3/2:ℝ)*A^(-(1/2000:ℝ))*(J^m*Z^(-(1/9:ℝ)))
        gcongr
  have h₃ : C*w*(A^(-(1/500:ℝ))*Z^(-(1/9:ℝ))) ≤ C*A^(-(1/2000:ℝ))*earlyCutSeries m j := by
    have hV := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hC₀.le)
      (show 0 ≤ A^(-(1/500:ℝ))*Z^(-(1/9:ℝ)) by positivity)
    refine hV.trans ?_
    have hAexp : a*A^(-(1/500:ℝ)) ≤ A^(-(1/2000:ℝ)) := by
      unfold a
      rw [← Real.rpow_add hA₀]
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    calc _ = C*(a*A^(-(1/500:ℝ)))*(J^k*Z^(-(1/9:ℝ))) := by ring
      _ ≤ _ := by
        change _ ≤ C*A^(-(1/2000:ℝ))*(J^m*Z^(-(1/9:ℝ)))
        gcongr
  unfold earlyCutCoefficient
  rw [hF,add_mul]
  change _+C*w*(A^(-(1/500:ℝ))*Z^(-(1/9:ℝ))) ≤ _
  unfold R
  linarith only [h₁,h₂,h₃]

end
end SKSharp.UpperFlank
