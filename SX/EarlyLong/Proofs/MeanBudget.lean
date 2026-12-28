module
public import SX.EarlyLong.Statements.Mean
public import UWindowScale

namespace SKSharp.EarlyLong.Proofs

private lemma logSize_one_le (N : ℕ) : 1 ≤ SKUpper.logSize N := by
  unfold SKUpper.logSize
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have h2 : (1:ℝ) ≤ 2 + (N:ℝ) := by linarith
  have := Real.log_nonneg h2
  linarith

private lemma hardStart_eq_radius_sq (N : ℕ) :
    SKUpper.hardStart N = (SKSharp.radius N)^2 := rfl

private lemma earlyMeanScale_false_eq (D : SKUpper.Trial) :
    SKSharp.UpperFlank.earlyMeanScale D false 0 =
      (SKSharp.radius D.N)^3 * (D.ρ / SKUpper.hardStart D.N)^(-(1/100:ℝ)) := rfl

private lemma inv_clock_le (D : SKUpper.Trial) (hN : 0 < D.N) (hβ : 1 ≤ D.β^2)
    (hs : SKUpper.hardStart D.N ≤ D.ρ) :
    0 < SKUpper.clockMass D.N D.β D.ρ ∧
    1 / SKUpper.clockMass D.N D.β D.ρ ≤ SKSharp.UpperFlank.earlyMeanScale D false 0 := by
  have hr : 0 < SKSharp.radius D.N := SKSharp.radius_pos hN
  have hh : 0 < SKUpper.hardStart D.N := by
    rw [hardStart_eq_radius_sq]; exact pow_pos hr 2
  have hA1 : 1 ≤ D.ρ / SKUpper.hardStart D.N := (one_le_div₀ hh).mpr hs
  have hM : SKUpper.clockMass D.N D.β D.ρ =
      D.β^2 * (D.ρ / SKUpper.hardStart D.N) / (SKSharp.radius D.N)^3 :=
    SKSharp.UpperFlank.physical_clockMass hN rfl
  have hA0 : 0 < D.ρ / SKUpper.hardStart D.N := by linarith
  have hb2 : 0 < D.β^2 := by linarith
  have hMpos : 0 < SKUpper.clockMass D.N D.β D.ρ := by
    rw [hM]; exact div_pos (mul_pos hb2 hA0) (pow_pos hr 3)
  refine ⟨hMpos, ?_⟩
  rw [earlyMeanScale_false_eq, hM, one_div_div]
  set A := D.ρ / SKUpper.hardStart D.N with hAdef
  have hr3 : 0 ≤ (SKSharp.radius D.N)^3 := pow_nonneg hr.le 3
  have hstep1 : (SKSharp.radius D.N)^3 / (D.β^2 * A) ≤ (SKSharp.radius D.N)^3 / A :=
    div_le_div_of_nonneg_left hr3 hA0 (le_mul_of_one_le_left hA0.le hβ)
  have hstep2 : (SKSharp.radius D.N)^3 / A ≤ (SKSharp.radius D.N)^3 * A^(-(1/100:ℝ)) := by
    have h1 : A^(-1:ℝ) ≤ A^(-(1/100:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 hr3
  exact hstep1.trans hstep2

private lemma term_le (L M T c k : ℝ) (hL : 1 ≤ L) (hc : 0 ≤ c) (hck : c ≤ k)
    (hMi : 0 ≤ 1 / M) (hMT : 1 / M ≤ T) :
    c * L^c / M ≤ c * L^k * T := by
  have h1 : L^c ≤ L^k := Real.rpow_le_rpow_of_exponent_le hL hck
  have hLk : 0 ≤ L^k := Real.rpow_nonneg (by linarith) k
  calc c * L^c / M = (c * L^c) * (1 / M) := by ring
    _ ≤ (c * L^k) * T :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) hMT hMi (mul_nonneg hc hLk)

public theorem MeanBudget : SKSharp.EL.MeanBudgetStatement := by
  unfold SKSharp.EL.MeanBudgetStatement
  intro β R _far u a b d hβ _hR hu ha hb hd
  have hu0 : 0 ≤ u := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hd0 : 0 ≤ d := by linarith
  set k : ℝ := max a (max b d) with hk
  set C : ℝ := max 1 (max (u*R) (a+b+d)) with hC
  have hk0 : 0 ≤ k := le_trans ha0 (le_max_left _ _)
  have hak : a ≤ k := le_max_left _ _
  have hbk : b ≤ k := le_max_of_le_right (le_max_left _ _)
  have hdk : d ≤ k := le_max_of_le_right (le_max_right _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := by linarith
  have hCuR : u*R ≤ C := le_max_of_le_right (le_max_left _ _)
  have hCsum : a + b + d ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, k, hC1, hk0, ?_⟩
  intro x
  have hN : 0 < x.s.D.N := by
    have h1 := x.s.size
    have h2 := x.s.hm
    omega
  have hβ2 : 1 ≤ x.s.D.β^2 := by
    rw [x.temp]; nlinarith
  obtain ⟨hMpos, hinv⟩ := inv_clock_le x.s.D hN hβ2 x.start
  have hL : 1 ≤ x.s.L := logSize_one_le x.s.D.N
  have hMi : 0 ≤ 1 / x.s.M := le_of_lt (one_div_pos.mpr hMpos)
  have hT : 0 ≤ SKSharp.UpperFlank.earlyMeanScale x.s.D false 0 := le_trans hMi hinv
  have hLk : 1 ≤ x.s.L^k := Real.one_le_rpow hL hk0
  have hLk0 : 0 ≤ x.s.L^k := by linarith
  constructor
  · have hdef : SKUpper.defect x.s.D ≤ SKUpper.paddedDefect x.s.D := by
      unfold SKUpper.paddedDefect
      have : 0 ≤ ((x.s.D.N:ℝ)⁻¹)^2 := by positivity
      linarith
    have hM2 : 0 ≤ x.s.M^(-(2/3:ℝ)) := Real.rpow_nonneg hMpos.le _
    calc u * SKUpper.defect x.s.D ≤ u * (R * x.s.M^(-(2/3:ℝ))) :=
          mul_le_mul_of_nonneg_left (hdef.trans x.defect_le) hu0
      _ = (u*R) * x.s.M^(-(2/3:ℝ)) := by ring
      _ ≤ C * x.s.M^(-(2/3:ℝ)) := mul_le_mul_of_nonneg_right hCuR hM2
      _ ≤ C * x.s.L^k * x.s.M^(-(2/3:ℝ)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0 hLk) hM2
  · have ta : SKSharp.EL.rate x.s a / x.s.M ≤
        a * x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0 :=
      term_le x.s.L x.s.M _ a k hL ha0 hak hMi hinv
    have tb : SKSharp.EL.rate x.s b / x.s.M ≤
        b * x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0 :=
      term_le x.s.L x.s.M _ b k hL hb0 hbk hMi hinv
    have td : SKSharp.EL.rate x.s d / x.s.M ≤
        d * x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0 :=
      term_le x.s.L x.s.M _ d k hL hd0 hdk hMi hinv
    calc SKSharp.EL.rate x.s a / x.s.M + SKSharp.EL.rate x.s b / x.s.M
        + SKSharp.EL.rate x.s d / x.s.M
        ≤ a * x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0
          + b * x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0
          + d * x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0 :=
          add_le_add (add_le_add ta tb) td
      _ = (a + b + d) * (x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0) := by ring
      _ ≤ C * (x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0) :=
          mul_le_mul_of_nonneg_right hCsum (mul_nonneg hLk0 hT)
      _ = C * x.s.L^k * SKSharp.UpperFlank.earlyMeanScale x.s.D false 0 := by ring

end SKSharp.EarlyLong.Proofs
