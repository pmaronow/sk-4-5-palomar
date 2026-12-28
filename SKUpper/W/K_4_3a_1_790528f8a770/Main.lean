module
public import SKUpper.Statements.I.HardTrialBudget

@[expose] public section
noncomputable section
open Set
namespace SKUpper

private lemma baseDefect_eq_scale (N : ℕ) (β ρ : ℝ)
    (hN : 0 < N) (hβ : 0 < β) (hρ : 0 < ρ) :
    baseDefect N β ρ =
      (4 / β ^ 2) ^ (2 / 3 : ℝ) * endpointWidth N ^ 2 *
        (bandScale N ρ) ^ (2 / 3 : ℝ) := by
  unfold baseDefect clockMass fieldSpeed endpointWidth bandScale hardStart
  simp only [endpointWidth]
  change ((N : ℝ) * (β ^ 2 * ρ)) ^ (-(2 / 3 : ℝ)) =
    (4 / β ^ 2) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 *
      (((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 / (4 * ρ)) ^ (2 / 3 : ℝ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hT : 0 < (N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hN' _
  have hM : 0 < (N : ℝ) * (β ^ 2 * ρ) := by positivity
  have hA : 0 < 4 / β ^ 2 := by positivity
  have hU : 0 < ((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 / (4 * ρ) := by positivity
  have hρ' : 0 < ρ := hρ
  have hTsq : ((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 =
      Real.exp (2 * Real.log ((N : ℝ) ^ (-(1 / 5 : ℝ)))) := by
    rw [← Real.exp_log hT, pow_two, ← Real.exp_add]
    congr 1
    simp [Real.log_exp]
    ring
  rw [hTsq] at hU
  rw [Real.rpow_def_of_pos hM (-(2 / 3 : ℝ)),
    Real.rpow_def_of_pos hA (2 / 3 : ℝ)]
  rw [hTsq]
  rw [Real.rpow_def_of_pos hU (2 / 3 : ℝ)]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_injective
  congr 1
  simp [Real.log_mul, Real.log_div, Real.log_pow, hN'.ne',
    hβ.ne', hρ'.ne']
  rw [Real.log_rpow hN' (-(5 : ℝ)⁻¹)]
  ring

private lemma beta_scale_coeff (β : ℝ) (hβ : 1 < β) :
    1 ≤ β ^ 2 * (4 / β ^ 2) ^ (2 / 3 : ℝ) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hβ1 : 1 ≤ β := hβ.le
  have hcomp : β ^ (-(3 : ℝ)) ≤ 4 / β ^ 2 := by
    rw [Real.rpow_neg hβ0.le (3 : ℝ)]
    have h3 : β ^ (3 : ℝ) = β ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast β 3
    rw [h3]
    have hβcube : β ^ 2 ≤ β ^ 3 := by
      calc
        β ^ 2 = β ^ 2 * 1 := by ring
        _ ≤ β ^ 2 * β := mul_le_mul_of_nonneg_left hβ1 (sq_nonneg β)
        _ = β ^ 3 := by ring
    have hbound : β ^ 2 ≤ 4 * β ^ 3 := by
      calc
        β ^ 2 ≤ β ^ 3 := hβcube
        _ ≤ 4 * β ^ 3 := by
          linarith [pow_nonneg hβ0.le 3]
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [hbound]
  have hpowcomp : (β ^ (-(3 : ℝ))) ^ (2 / 3 : ℝ) ≤
      (4 / β ^ 2) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hcomp (by norm_num)
  have hpowid : (β ^ (-(3 : ℝ))) ^ (2 / 3 : ℝ) = β ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_mul hβ0.le]
    congr 1
    norm_num
  have hcancel : β ^ 2 * β ^ (-(2 : ℝ)) = 1 := by
    rw [Real.rpow_neg hβ0.le (2 : ℝ)]
    field_simp
    exact (Real.rpow_natCast β 2).symm
  calc
    1 = β ^ 2 * β ^ (-(2 : ℝ)) := hcancel.symm
    _ ≤ β ^ 2 * (4 / β ^ 2) ^ (2 / 3 : ℝ) := by
      rw [← hpowid]
      exact mul_le_mul_of_nonneg_left hpowcomp (sq_nonneg β)

private lemma beta_defect_coeff (β : ℝ) (hβ : 1 < β) :
    1 ≤ β ^ 2 * (β ^ 2) ^ (-(2 / 3 : ℝ)) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hβsq : 1 ≤ β ^ 2 := by nlinarith
  have hpow : (β ^ 2) ^ (-(1 : ℝ)) ≤ (β ^ 2) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hβsq (by norm_num)
  have hcancel : β ^ 2 * (β ^ 2) ^ (-(1 : ℝ)) = 1 := by
    rw [Real.rpow_neg (sq_nonneg β) (1 : ℝ), Real.rpow_one]
    field_simp
  calc
    1 = β ^ 2 * (β ^ 2) ^ (-(1 : ℝ)) := hcancel.symm
    _ ≤ β ^ 2 * (β ^ 2) ^ (-(2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg β)

public theorem W.K_4_3a_1_790528f8a770.main : HardRadiusScaleStatement := by
  intro β hβ
  refine ⟨16 * β ^ 2, by positivity, ?_⟩
  intro D K heq hwindow
  let T : ℝ := endpointWidth D.N
  let u : ℝ := bandScale D.N D.ρ
  let x : ℝ := 4 * T * u
  let y : ℝ := rampWeight D.N
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hNone : 1 ≤ (D.N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt D.positiveSize))
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hρ1 : D.ρ ≤ 1 := D.timeRange.2
  have hρlow : hardStart D.N ≤ D.ρ := hwindow.2.2.1
  have hT0 : 0 < T := by
    dsimp [T, endpointWidth]
    exact Real.rpow_pos_of_pos hN _
  have hρ0 : 0 < D.ρ := by
    have hs : 0 < hardStart D.N := by
      unfold hardStart
      dsimp [endpointWidth]
      positivity
    exact hs.trans_le hρlow
  have hu0 : 0 < u := by
    dsimp [u, bandScale, hardStart]
    positivity
  have hTscale : endpointWidth D.N ^ 2 ≤ D.ρ := by
    simpa [hardStart] using hρlow
  have huquarter : u ≤ 1 / 4 := by
    dsimp [u, bandScale, hardStart]
    rw [div_le_iff₀ (by positivity : 0 < 4 * D.ρ)]
    nlinarith [hTscale]
  have hu13 : u ^ (1 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one hu0.le (by nlinarith [huquarter]) (by norm_num)
  have hu43 : u ^ (4 / 3 : ℝ) ≤ 1 / 4 := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hu0]
    calc
      u ^ (1 : ℝ) * u ^ (1 / 3 : ℝ) ≤ u * 1 :=
        by simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left hu13 hu0.le
      _ ≤ 1 / 4 := by simpa only [mul_one] using huquarter
  have huSquare : u ^ 2 = u ^ (2 / 3 : ℝ) * u ^ (4 / 3 : ℝ) := by
    calc
      u ^ 2 = u ^ (2 : ℝ) := (Real.rpow_natCast u 2).symm
      _ = u ^ ((2 / 3 : ℝ) + (4 / 3 : ℝ)) := by congr 1 <;> norm_num
      _ = u ^ (2 / 3 : ℝ) * u ^ (4 / 3 : ℝ) := Real.rpow_add hu0 _ _
  have hbase : baseDefect D.N β D.ρ =
      (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u ^ (2 / 3 : ℝ) := by
    simpa [T, u] using baseDefect_eq_scale D.N β D.ρ D.positiveSize hβ0 hρ0
  have hrad : hardRadius D.N D.ρ = x + y := by
    simp [x, y, T, u, hardRadius]
  have hxbound : x ^ 2 ≤ 4 * β ^ 2 * baseDefect D.N β D.ρ := by
    have hfactor : 1 ≤ β ^ 2 * (4 / β ^ 2) ^ (2 / 3 : ℝ) := beta_scale_coeff β hβ
    calc
      x ^ 2 = 16 * T ^ 2 * u ^ (2 / 3 : ℝ) * u ^ (4 / 3 : ℝ) := by
        calc
          x ^ 2 = 16 * T ^ 2 * u ^ 2 := by dsimp [x]; ring
          _ = 16 * T ^ 2 * u ^ (2 / 3 : ℝ) * u ^ (4 / 3 : ℝ) := by
            rw [huSquare]
            ring
      _ ≤ 4 * T ^ 2 * u ^ (2 / 3 : ℝ) := by
        calc
          16 * T ^ 2 * u ^ (2 / 3 : ℝ) * u ^ (4 / 3 : ℝ) ≤
              16 * T ^ 2 * u ^ (2 / 3 : ℝ) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hu43 (by positivity)
          _ = 4 * T ^ 2 * u ^ (2 / 3 : ℝ) := by ring
      _ ≤ 4 * β ^ 2 * baseDefect D.N β D.ρ := by
        rw [hbase]
        have hscaled := mul_le_mul_of_nonneg_left hfactor
          (show 0 ≤ 4 * T ^ 2 * u ^ (2 / 3 : ℝ) by positivity)
        nlinarith [hscaled]
  have hmassle : clockMass D.N β D.ρ ≤ (D.N : ℝ) * β ^ 2 := by
    unfold clockMass fieldSpeed
    calc
      (D.N : ℝ) * (β ^ 2 * D.ρ) = ((D.N : ℝ) * β ^ 2) * D.ρ := by ring
      _ ≤ ((D.N : ℝ) * β ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hρ1 (by positivity)
      _ = (D.N : ℝ) * β ^ 2 := by ring
  have hmasspos : 0 < clockMass D.N β D.ρ := by
    unfold clockMass fieldSpeed
    positivity
  have hbaseLower : ((D.N : ℝ) * β ^ 2) ^ (-(2 / 3 : ℝ)) ≤
      baseDefect D.N β D.ρ := by
    unfold baseDefect
    exact Real.rpow_le_rpow_of_nonpos hmasspos hmassle (by norm_num)
  have hNpow : (D.N : ℝ) ^ (-(6 : ℝ)) ≤ (D.N : ℝ) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hNone (by norm_num)
  have hcoef := beta_defect_coeff β hβ
  have hsplit : ((D.N : ℝ) * β ^ 2) ^ (-(2 / 3 : ℝ)) =
      (D.N : ℝ) ^ (-(2 / 3 : ℝ)) * (β ^ 2) ^ (-(2 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
  have hNcoef : (D.N : ℝ) ^ (-(2 / 3 : ℝ)) ≤
      β ^ 2 * ((D.N : ℝ) * β ^ 2) ^ (-(2 / 3 : ℝ)) := by
    rw [hsplit]
    calc
      (D.N : ℝ) ^ (-(2 / 3 : ℝ)) = (D.N : ℝ) ^ (-(2 / 3 : ℝ)) * 1 := by ring
      _ ≤ (D.N : ℝ) ^ (-(2 / 3 : ℝ)) *
          (β ^ 2 * (β ^ 2) ^ (-(2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = β ^ 2 * ((D.N : ℝ) ^ (-(2 / 3 : ℝ)) *
          (β ^ 2) ^ (-(2 / 3 : ℝ))) := by ring
  have hySquare : y ^ 2 = (D.N : ℝ) ^ (-(6 : ℝ)) := by
    dsimp [y, rampWeight]
    calc
      ((D.N : ℝ) ^ (-(3 : ℝ))) ^ 2 = ((D.N : ℝ) ^ (-(3 : ℝ))) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = (D.N : ℝ) ^ ((-(3 : ℝ)) * 2) := by rw [Real.rpow_mul hN.le]
      _ = (D.N : ℝ) ^ (-(6 : ℝ)) := by congr 1 <;> norm_num
  have hybound : y ^ 2 ≤ β ^ 2 * baseDefect D.N β D.ρ := by
    rw [hySquare]
    exact hNpow.trans (hNcoef.trans
      (mul_le_mul_of_nonneg_left hbaseLower (sq_nonneg β)))
  have hbaseNonneg : 0 ≤ baseDefect D.N β D.ρ := by
    rw [hbase]
    positivity
  have hsum : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  rw [hrad]
  nlinarith [hsum, hxbound, hybound, hbaseNonneg]

end SKUpper
