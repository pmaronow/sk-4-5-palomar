module
public import SX.Short.Statements.Local
public import ShortMixedDoublePath

namespace SKSharp.Short.Proofs

open MeasureTheory Filter
open scoped Classical

private theorem finite_norm_bound {α : Type} [Fintype α] (F : α → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖F a‖ ≤ C := by
  classical
  refine ⟨∑ a, ‖F a‖, Finset.sum_nonneg fun a _ => norm_nonneg _, ?_⟩
  intro a
  exact Finset.single_le_sum (fun b _ => norm_nonneg (F b)) (Finset.mem_univ a)

private theorem jointSideAverage_memLp_top (D : SKUpper.Trial) {j : ℕ}
    (t : SKSharp.JointTimes j) (G : SKSharp.JointTest j D.N) :
    MemLp (fun ω : SKSharp.Path.Point D => SKSharp.jointSideAverage D t G ω) ⊤
      (SKSharp.Path.law D) := by
  classical
  obtain ⟨C, -, hG⟩ := finite_norm_bound G
  exact SKSharp.Heat.Sites.rawPrefixRead_memLp_top D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast t.1)) G hG

private theorem thermal_integral_bound (D : SKUpper.Trial) (hN : 2 ≤ D.N)
    (hρ : 0 < D.ρ) (p : SKUpper.Level) (H : SKSharp.Path.Point D → ℝ)
    (hH : Integrable H (SKSharp.Path.law D)) (hH0 : ∀ ω, 0 ≤ H ω) :
    (∫ ω, H ω * (SKSharp.Energy.V D p ω +
        2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω) ∂SKSharp.Path.law D) ≤
        (∫ ω, |H ω| * SKSharp.Energy.V D p ω ∂SKSharp.Path.law D) +
          2 * ∫ ω, |H ω| * SKSharp.Path.covarianceForm D p
            (SKSharp.Path.x D p ω) ω ∂SKSharp.Path.law D := by
  have hV := SKSharp.Energy.V_memLp_top D hN hρ p
  have hJ := SKSharp.Energy.covarianceForm_mean_memLp_top D hN hρ p
  have hVInt : Integrable (fun ω => |H ω| * SKSharp.Energy.V D p ω)
      (SKSharp.Path.law D) := hH.abs.mul_of_top_left hV
  have hJInt : Integrable (fun ω => |H ω| *
      SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω)
      (SKSharp.Path.law D) := hH.abs.mul_of_top_left hJ
  have hEq : (fun ω => H ω * (SKSharp.Energy.V D p ω +
      2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω)) =
      fun ω => |H ω| * SKSharp.Energy.V D p ω + 2 *
        (|H ω| * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω) := by
    funext ω
    rw [abs_of_nonneg (hH0 ω)]
    ring
  rw [hEq, integral_add hVInt (hJInt.const_mul 2), integral_const_mul]

private theorem dom_cost {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {T Pr Q N gV gJ : Z → ℝ} {P C BQ BV BJ : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hT : AEStronglyMeasurable T μ) (hQ : Integrable Q μ) (hQc : ∫ z, |Q z| ∂μ ≤ BQ)
    (hgV : Integrable gV μ) (hgVc : ∫ z, gV z ∂μ ≤ BV)
    (hgJ : Integrable gJ μ) (hgJc : ∫ z, gJ z ∂μ ≤ BJ)
    (hlim : ∀ᵐ z ∂μ, |T z - Pr z| ≤ P * N z)
    (hpr : ∀ᵐ z ∂μ, |Pr z| ≤ C * |Q z|)
    (hN : ∀ᵐ z ∂μ, N z ≤ gV z + 2 * gJ z) :
    Integrable T μ ∧ ∫ z, |T z| ∂μ ≤ C * BQ + P * BV + 2 * P * BJ := by
  have hD1 : Integrable (fun z => C * |Q z| + P * gV z) μ :=
    (hQ.abs.const_mul C).add (hgV.const_mul P)
  have hD : Integrable (fun z => C * |Q z| + P * gV z + 2 * P * gJ z) μ :=
    hD1.add (hgJ.const_mul (2 * P))
  have hdom : ∀ᵐ z ∂μ, |T z| ≤ C * |Q z| + P * gV z + 2 * P * gJ z := by
    filter_upwards [hlim, hpr, hN] with z h1 h2 h3
    have h4 : |T z| ≤ |T z - Pr z| + |Pr z| := by
      have := abs_add_le (T z - Pr z) (Pr z)
      simpa using this
    have h5 : P * N z ≤ P * gV z + 2 * P * gJ z := by
      rw [show P * gV z + 2 * P * gJ z = P * (gV z + 2 * gJ z) by ring]
      exact mul_le_mul_of_nonneg_left h3 hP
    linarith
  have hTi : Integrable T μ :=
    hD.mono' hT (hdom.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  refine ⟨hTi, ?_⟩
  have hI : ∫ z, (C * |Q z| + P * gV z + 2 * P * gJ z) ∂μ =
      C * ∫ z, |Q z| ∂μ + P * ∫ z, gV z ∂μ + 2 * P * ∫ z, gJ z ∂μ := by
    rw [integral_add hD1 (hgJ.const_mul (2 * P)),
      integral_add (hQ.abs.const_mul C) (hgV.const_mul P), integral_const_mul,
      integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hQc hC
  have h2 := mul_le_mul_of_nonneg_left hgVc hP
  have h3 := mul_le_mul_of_nonneg_left hgJc (by linarith : (0:ℝ) ≤ 2 * P)
  have hm := integral_mono_ae hTi.abs hD hdom
  linarith

private theorem price_bound (a k m : ℕ) (hk : 2 * a + 8 ≤ k) :
    256 * (SKSharp.Sides.price m a)^2 ≤ SKSharp.Sides.price m k := by
  unfold SKSharp.Sides.price
  have he : 2 * (a * (m + 1)^2) + 8 ≤ k * (m + 1)^2 := by
    have hs : 1 ≤ (m + 1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmul := Nat.mul_le_mul_right ((m + 1)^2) hk
    nlinarith [hs]
  calc
    256 * ((2:ℝ) ^ (a * (m + 1)^2))^2 = (2:ℝ) ^ (2 * (a * (m + 1)^2) + 8) := by
      rw [pow_add, ← pow_mul, mul_comm 2]; norm_num; ring
    _ ≤ (2:ℝ) ^ (k * (m + 1)^2) := pow_le_pow_right₀ (by norm_num) he

private theorem arith {P Pk r A β W c B poly dy : ℝ}
    (hP : 1 ≤ P) (hPk : 256 * P^2 ≤ Pk) (hr : 0 < r) (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hW0 : 0 ≤ W) (hW : W ≤ r * A) (hc0 : 0 ≤ c) (hc : c ≤ 9/4 * r * A * dy)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hpoly : 1 ≤ poly) (hdy : 1 ≤ dy) :
    B^2/2*c*(P*W^2) + P*(P*A^13/(β^2*A/r^3)) + 2*P*(P*A^13/(β^2*A/r^3)) ≤
      Pk*(A^2000*poly)*(r^3*A*dy^2)/32 := by
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hP0 : 0 ≤ P := le_trans zero_le_one hP
  have hr3 : 0 < r^3 := pow_pos hr 3

  have hB2 : B^2 ≤ 1 := by nlinarith
  have hC : B^2/2*c ≤ 9/8 * r * A * dy := by nlinarith
  have hC0 : 0 ≤ B^2/2*c := by positivity
  have hWW : W^2 ≤ (r*A)^2 := pow_le_pow_left₀ hW0 hW 2
  have hPW : P*W^2 ≤ P*(r*A)^2 := mul_le_mul_of_nonneg_left hWW hP0
  have t1 : B^2/2*c*(P*W^2) ≤ 9/8 * P * (r^3 * A^3 * dy) := by
    calc B^2/2*c*(P*W^2) ≤ (9/8 * r * A * dy) * (P*(r*A)^2) :=
          mul_le_mul hC hPW (by positivity) (by positivity)
      _ = _ := by ring

  have hM : P*A^13/(β^2*A/r^3) = P * (A^12 * r^3) / β^2 := by
    field_simp
  have hβ2 : 1 ≤ β^2 := one_le_pow₀ hβ
  have t2 : P*A^13/(β^2*A/r^3) ≤ P * (A^12 * r^3) := by
    rw [hM]
    exact div_le_self (by positivity) hβ2

  set E := A^2000*poly*(r^3*A*dy^2) with hE
  have hA3 : A^3 ≤ A^2001 := pow_le_pow_right₀ hA (by norm_num)
  have hA12 : A^12 ≤ A^2001 := pow_le_pow_right₀ hA (by norm_num)
  have hdy2 : dy ≤ dy^2 := by nlinarith
  have hdy1 : 1 ≤ dy^2 := by nlinarith
  have hEeq : E = r^3 * (A^2001 * (poly * dy^2)) := by rw [hE]; ring
  have hpd : dy ≤ poly * dy^2 := by nlinarith
  have hpd1 : 1 ≤ poly * dy^2 := by nlinarith
  have e1 : r^3 * A^3 * dy ≤ E := by
    rw [hEeq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr3.le
    exact mul_le_mul hA3 hpd (by linarith) (by positivity)
  have e2 : A^12 * r^3 ≤ E := by
    rw [hEeq, mul_comm (A^12)]
    apply mul_le_mul_of_nonneg_left _ hr3.le
    calc A^12 = A^12 * 1 := by ring
      _ ≤ A^2001 * (poly * dy^2) := mul_le_mul hA12 hpd1 (by norm_num) (by positivity)
  have hE0 : 0 ≤ E := le_trans (by positivity) e2
  have hP2 : P ≤ P^2 := by nlinarith
  have s1 : 9/8 * P * (r^3 * A^3 * dy) ≤ 9/8 * P^2 * E := by
    have := mul_le_mul hP2 e1 (by positivity) (by positivity)
    linarith
  have s2 : P*A^13/(β^2*A/r^3) ≤ P * E := le_trans t2 (mul_le_mul_of_nonneg_left e2 hP0)
  have s3 : P * (P*A^13/(β^2*A/r^3)) ≤ P^2 * E := by
    have := mul_le_mul_of_nonneg_left s2 hP0
    calc P * (P*A^13/(β^2*A/r^3)) ≤ P * (P * E) := this
      _ = P^2 * E := by ring
  have hfin : Pk*(A^2000*poly)*(r^3*A*dy^2)/32 = Pk * E / 32 := by rw [hE]; ring
  rw [hfin]
  have hPkE := mul_le_mul_of_nonneg_right hPk hE0
  have hPE : 0 ≤ P^2 * E := by positivity
  linarith [t1, s1, s3, hPkE]

private theorem noise_le {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (b : Bool)
    (hN : 2 ≤ x.D.N) (hρ : 0 < x.D.ρ) (z : Z) :
    u.noise f w b z ≤
      (∫ ω, |u.avg f w b z ω| * SKSharp.Energy.V x.D (u.p w.length b z) ω
          ∂SKSharp.Path.law x.D) +
        2 * ∫ ω, |u.avg f w b z ω| *
          SKSharp.Path.covarianceForm x.D (u.p w.length b z)
            (SKSharp.Path.x x.D (u.p w.length b z) ω) ω ∂SKSharp.Path.law x.D := by
  have hAvg := jointSideAverage_memLp_top x.D (u.upper w b z)
    (fun y => |u.centered f w z y|)
  have hAvgInt : Integrable (u.avg f w b z) (SKSharp.Path.law x.D) :=
    hAvg.integrable le_top
  have hAvg0 : ∀ ω, 0 ≤ u.avg f w b z ω := by
    intro ω
    unfold SKSharp.ShortRun.avg SKSharp.jointSideAverage
    exact integral_nonneg fun _ => abs_nonneg _
  exact thermal_integral_bound x.D hN hρ (u.p w.length b z) (u.avg f w b z) hAvgInt hAvg0

public theorem ShortSecondPay : SKSharp.ShortSecondPayStatement := by
  unfold SKSharp.ShortSecondPayStatement SKSharp.ShortThen
  intro Z _ s a
  filter_upwards [eventually_ge_atTop (2 * a + 8)] with k hk
  refine Filter.Eventually.of_forall fun n => ?_
  intro x hkA u _ f w _ hP
  obtain ⟨⟨hLow, hMul⟩, ⟨hLim, hLift⟩⟩ := hP
  have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hρ : 0 < x.D.ρ := f.ht.1
  have hβeq : x.D.β = s.β := x.time.2.1
  have hβ : 1 ≤ x.D.β := by rw [hβeq]; exact s.beta.le
  have hr : 0 < x.r := SKSharp.radius_pos (by omega)
  have hA1 : 1 ≤ x.A := x.one
  have hM : x.M = x.D.β^2 * x.A / x.r^3 :=
    SKSharp.UpperFlank.physical_clockMass (D := x.D) (by omega) rfl
  have hPrice1 : 1 ≤ SKSharp.Sides.price w.length a := by
    unfold SKSharp.Sides.price
    exact one_le_pow₀ (by norm_num)
  have hBlend := SKSharp.blendRange x.D hρ
  have hW : x.W ≤ x.r * x.A := SKSharp.UpperFlank.width_le_radius_mul hr.le hA1
  have hW0 : 0 ≤ x.W := by
    show 0 ≤ x.r * x.A^(89/100:ℝ)
    positivity
  have hceil0 : 0 ≤ x.ceiling u.j := by
    show 0 ≤ (9/4:ℝ)*x.r*x.A^(49/50:ℝ)*(2:ℝ)^u.j
    positivity
  have hceil : x.ceiling u.j ≤ 9/4 * x.r * x.A * SKSharp.UpperFlank.shortDyadic u.j := by
    show (9/4:ℝ)*x.r*x.A^(49/50:ℝ)*(2:ℝ)^u.j ≤ 9/4 * x.r * x.A * (2:ℝ)^u.j
    have hRpow : x.A^(49/50:ℝ) ≤ x.A := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hA1 (show (49/50:ℝ) ≤ 1 by norm_num)
    gcongr
  have hpoly : 1 ≤ SKSharp.UpperFlank.shortPolynomial u.j := by
    unfold SKSharp.UpperFlank.shortPolynomial
    have hj : (0:ℝ) ≤ u.j := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  have hdy : 1 ≤ SKSharp.UpperFlank.shortDyadic u.j := by
    unfold SKSharp.UpperFlank.shortDyadic
    exact one_le_pow₀ (by norm_num)
  have hArith := arith hPrice1 (price_bound a k w.length hk) hr hA1 hβ hW0 hW hceil0 hceil
    hBlend.1 hBlend.2.le hpoly hdy
  rw [← hM] at hArith
  intro b
  obtain ⟨hPrefixInt, hPrefixCost⟩ := (hLow b).2
  obtain ⟨_, _, hCurvAE⟩ := hMul b
  obtain ⟨hTwoMeas, hLimitAE⟩ := hLim b
  obtain ⟨gV, hgV, hgVCost, hgVAE⟩ := (hLift b).transverse
  obtain ⟨gJ, hgJ, hgJCost, hgJAE⟩ := (hLift b).longitudinal
  have hBC0 : 0 ≤ (SKSharp.blend x.D)^2 / 2 * x.ceiling u.j := by positivity
  have hpr : ∀ᵐ z ∂u.χ, |u.principal f w b z| ≤
      (SKSharp.blend x.D)^2 / 2 * x.ceiling u.j * |u.prefixSq f w b z| := by
    filter_upwards [hCurvAE] with z hz
    have hz' := hz.2.2
    unfold SKSharp.ShortRun.principal
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (SKSharp.blend x.D)^2 / 2)]
    have := mul_le_mul_of_nonneg_left hz' (by positivity : (0:ℝ) ≤ (SKSharp.blend x.D)^2 / 2)
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hNoise : ∀ᵐ z ∂u.χ, u.noise f w b z ≤ gV z + 2 * gJ z := by
    filter_upwards [hgVAE, hgJAE] with z hzV hzJ
    have h0 := noise_le u f w b hN hρ z
    have h1 := hzV.2
    have h2 := hzJ.2
    linarith
  have hD := dom_cost (T := u.Two f w b) (Pr := u.principal f w b) (Q := u.prefixSq f w b)
    (N := u.noise f w b) (le_trans zero_le_one hPrice1) hBC0 hTwoMeas hPrefixInt
    hPrefixCost hgV hgVCost hgJ hgJCost hLimitAE hpr hNoise
  refine ⟨hD.1, ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  refine le_trans hD.2 ?_
  exact hArith

end SKSharp.Short.Proofs
