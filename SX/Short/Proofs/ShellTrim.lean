module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set

private theorem key_rpow_four (X W : ℝ) (hW : 0 < W) :
    |X| ^ (4:ℝ) = W ^ 4 * |X / W| ^ 4 := by
  have hW4 : W ^ 4 ≠ 0 := pow_ne_zero _ hW.ne'
  rw [abs_div, abs_of_pos hW, div_pow, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp

private theorem key_rpow_three (X : ℝ) : |X| ^ (3:ℝ) = |X / 1| ^ 3 := by
  rw [div_one, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]

private theorem key_rpow_four_sq (X : ℝ) : |X| ^ (4:ℝ) = X ^ 4 := by
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_abs,
    abs_of_nonneg (by positivity)]

private noncomputable def fixedOf (s : SKSharp.ShortScope) : SKSharp.Twig.Fixed where
  β := s.β
  β₁ := s.beta
  K := s.K
  B := s.B
  top := s.top
  C := s.C
  Cw := s.Cw
  Q := s.Q
  Cv := s.Cv
  htop := s.interior
  hC := s.c
  hCw := s.cw
  hQ := s.q
  hCv := s.cv

private theorem rho_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.ρ := by
  have hT : x.D.ρ = x.ρ := x.time.2.2.1
  have hnn : 0 ≤ SKUpper.hardStart n := by
    unfold SKUpper.hardStart
    positivity
  have hx0 : 0 ≤ x.ρ := hnn.trans x.hρ
  rcases hx0.eq_or_lt with h | h
  · exfalso
    have h1 : 1 ≤ x.D.ρ / SKUpper.hardStart x.D.N := x.one
    rw [hT, ← h, zero_div] at h1
    norm_num at h1
  · exact h

private theorem weak_clock {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    SKSharp.WeakClock x.D := by
  have hN : x.O.N = n := x.time.1
  have hT : x.O.ρ = x.ρ := x.time.2.2.1
  have hDN : x.D.N = n := hN
  have hρO : SKUpper.hardStart x.O.N ≤ x.O.ρ := by
    rw [hN, hT]
    exact x.hρ
  have hn2 : 2 ≤ x.D.N := by
    rw [hDN]
    exact x.size
  have hρ' : x.D.ρ ≤ 1 / 2 := by
    have hDρ : x.D.ρ = x.ρ := hT
    rw [hDρ]
    exact x.ht
  obtain ⟨clock, -⟩ := SKSharp.trialCenterClock x.O x.D hρO hn2 hρ' x.penalty
  exact SKSharp.WeakClock.of_upper clock

private noncomputable def bandOf {s : SKSharp.ShortScope} {n : ℕ}
    (x : SKSharp.ShortCase s n) : SKSharp.Twig.Band (fixedOf s) where
  n := n
  ρ := x.ρ
  hρ := x.hρ
  half := x.ht
  O := x.O
  node := x.time
  ordinary := x.ordinary
  μ := x.μ
  pen := x.penalty
  cdfCtrl := x.controls
  widthCtrl := x.delta
  upper := by
    have hN : x.O.N = n := x.time.1
    have hT : x.O.ρ = x.ρ := x.time.2.2.1
    have hDN : x.D.N = n := hN
    have hDρ : x.D.ρ = x.ρ := hT
    show x.D.ρ / SKUpper.hardStart x.D.N ≤ SKSharp.radius x.D.N ^ (-(7/20:ℝ))
    rw [hDN, hDρ]
    have h := x.cap
    rw [hN, hT] at h
    exact h
  poly := x.poly
  h := x.i
  floor := x.high
  cap := x.band
  near := x.near
  U := x.U
  coarse := x.coarse
  geometry := x.geometry
  row := n - 1
  hr := by
    have := x.size
    omega
  hN := by
    have hDN : x.D.N = n := x.time.1
    have := x.size
    show x.D.N = n - 1 + 1
    omega
  ht := by
    have hDρ : x.D.ρ = x.ρ := x.time.2.2.1
    show x.D.ρ ∈ Set.Ioo (0:ℝ) 1
    rw [hDρ]
    exact ⟨rho_pos x, by linarith [x.ht]⟩
  hc := weak_clock x

public theorem ShellTrim : SKSharp.Shell.ShellTrimStatement := by
  intro hmom
  unfold SKSharp.TwigMomentsStatement at hmom
  unfold SKSharp.Shell.Step
  intro s j
  obtain ⟨C, K, -, hK1, hOften⟩ := hmom (fixedOf s)
  unfold SKSharp.Twig.Often at hOften
  obtain ⟨c4, hc4⟩ : ∃ c : ℝ, c = (SKSharp.UpperFlank.momentConstant s.top s.C * ((4:ℕ):ℝ) ^ 7) ^ 4 :=
    ⟨_, rfl⟩
  have hc4nn : 0 ≤ c4 := by
    rw [hc4]
    have hm := SKSharp.UpperFlank.momentConstant_pos s.top s.C
    exact pow_nonneg (mul_nonneg hm.le (by positivity)) 4
  have hkev : ∀ᶠ k : ℕ in atTop, K + 2 * c4 ≤ (k:ℝ) := by
    rw [eventually_atTop]
    exact ⟨⌈K + 2 * c4⌉₊, fun k hk => (Nat.le_ceil _).trans (by exact_mod_cast hk)⟩
  filter_upwards [hkev] with k hk
  filter_upwards [hOften] with n hn
  intro x _ _ hbase
  have hb : SKSharp.Shell.Base x := hbase
  obtain ⟨htrim, -, hcube⟩ := hn (bandOf x) rfl
  unfold SKSharp.Twig.Trim at htrim
  unfold SKSharp.Twig.Cube at hcube
  obtain ⟨hcI, hcL⟩ := hcube x.η₀ le_rfl

  have hN : x.D.N = n := x.time.1
  have hD : x.D.ρ = x.ρ := x.time.2.2.1
  have hDpos : 0 < x.D.ρ := by
    rw [hD]
    exact rho_pos x
  have hr : 0 < x.r := by
    have hNpos : (0:ℝ) < (x.D.N : ℝ) := by
      have : 0 < x.D.N := by
        have := x.size
        omega
      exact_mod_cast this
    exact Real.rpow_pos_of_pos hNpos _
  have hA1 : 1 ≤ x.A := x.one
  have hApos : 0 < x.A := by linarith
  have hW : 0 < x.W := by
    show 0 < x.r * x.A ^ (89/100:ℝ)
    exact mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hMv : 0 < x.M * x.v := by
    have h1 : x.M * x.v = s.β ^ 2 / x.radiusV ^ 3 := hb.scale
    rw [h1]
    have hβ : 0 < s.β := by linarith [s.beta]
    exact div_pos (pow_pos hβ 2) (pow_pos hb.rad.1 3)
  have hM : 0 < x.M := by
    by_contra hcon
    have hle : x.M ≤ 0 := not_lt.mp hcon
    nlinarith [hb.pos]

  have hfun3 : x.rMoment 3 = fun q => SKSharp.Path.replicaMoment x.D q 1 3 := by
    funext q
    unfold SKSharp.ShortCase.rMoment SKSharp.Path.replicaMoment
    congr 1
    funext z
    exact key_rpow_three _
  have hfun4 : x.rMoment 4 = fun q => x.W ^ 4 * SKSharp.Path.replicaMoment x.D q x.W 4 := by
    funext q
    unfold SKSharp.ShortCase.rMoment SKSharp.Path.replicaMoment
    rw [← integral_const_mul]
    congr 1
    funext z
    exact key_rpow_four _ _ hW

  have hmeas4 : Measurable (fun q => x.rMoment 4 q) := by
    have hm := SKSharp.centered_replicaMoment_measurable x.D hDpos 4
    convert hm using 1
    funext q
    unfold SKSharp.ShortCase.rMoment
    congr 1
    funext z
    exact key_rpow_four_sq _
  have hnn4 : ∀ q, 0 ≤ x.rMoment 4 q := by
    intro q
    unfold SKSharp.ShortCase.rMoment
    exact integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have : IsFiniteMeasure x.η₀ := x.finiteBase

  have hT4 : ∀ᵐ q ∂x.η₀, SKSharp.Path.replicaMoment x.D q x.W 4 ≤ c4 := by
    filter_upwards [htrim] with q hq
    rw [hc4]
    exact hq 4 (by norm_num) (by omega)
  have hbound4 : ∀ᵐ q ∂x.η₀, x.rMoment 4 q ≤ x.W ^ 4 * c4 := by
    filter_upwards [hT4] with q hq
    have e : x.rMoment 4 q = x.W ^ 4 * SKSharp.Path.replicaMoment x.D q x.W 4 :=
      congrFun hfun4 q
    rw [e]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hI4 : Integrable (x.rMoment 4) x.η₀ := by
    refine Integrable.of_bound hmeas4.aestronglyMeasurable (x.W ^ 4 * c4) ?_
    filter_upwards [hbound4] with q hq
    rw [Real.norm_of_nonneg (hnn4 q)]
    exact hq

  have hmass : x.η₀.real Set.univ ≤ 2 * x.v := by
    have := SKUpper.freeMeasure_finite_reserve x.D
    have : IsFiniteMeasure (SKSharp.Shell.ν x) := by
      unfold SKSharp.Shell.ν
      infer_instance
    have hmono : x.η₀.real Set.univ ≤ (SKSharp.Shell.ν x).real Set.univ := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 hb.cover _)
    exact hmono.trans hb.mass
  have hKk : K ≤ (k:ℝ) := by linarith [hc4nn, hk]
  have h2c : 2 * c4 ≤ (k:ℝ) := by linarith [hK1, hk]

  have hI3 : Integrable (x.rMoment 3) x.η₀ := by
    rw [hfun3]
    exact hcI
  have hL3 : ∫ z, |x.rMoment 3 z| ∂x.η₀ ≤ (k:ℝ) * (1 + Real.log x.A) ^ 2 / x.M := by
    simp only [hfun3]
    have hcL3 : ∫ z, |SKSharp.Path.replicaMoment x.D z 1 3| ∂x.η₀
        ≤ K * (1 + Real.log x.A) ^ 2 / x.M := hcL
    refine hcL3.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKk (sq_nonneg _)) hM.le
  have hL4 : ∫ z, |x.rMoment 4 z| ∂x.η₀ ≤ (k:ℝ) * x.v * x.W ^ 4 := by
    have hWv : 0 ≤ x.W ^ 4 := by positivity
    have hcw : 0 ≤ x.W ^ 4 * c4 := mul_nonneg hWv hc4nn
    have h4 := mul_nonneg (mul_nonneg hb.pos.le hWv) (sub_nonneg.2 h2c)
    have e : (k:ℝ) * x.v * x.W ^ 4 - 2 * x.v * (x.W ^ 4 * c4)
        = (x.v * x.W ^ 4) * ((k:ℝ) - 2 * c4) := by ring
    calc ∫ z, |x.rMoment 4 z| ∂x.η₀ ≤ ∫ _z, x.W ^ 4 * c4 ∂x.η₀ := by
          apply integral_mono_ae hI4.abs (integrable_const _)
          filter_upwards [hbound4] with q hq
          rw [abs_of_nonneg (hnn4 q)]
          exact hq
      _ = x.η₀.real Set.univ * (x.W ^ 4 * c4) := by
          rw [integral_const, smul_eq_mul]
      _ ≤ 2 * x.v * (x.W ^ 4 * c4) := mul_le_mul_of_nonneg_right hmass hcw
      _ ≤ (k:ℝ) * x.v * x.W ^ 4 := by linarith [e, h4]
  show SKSharp.ShortBill x.η₀ (x.rMoment 3) ((k:ℝ) * (1 + Real.log x.A) ^ 2 / x.M) ∧
    SKSharp.ShortBill x.η₀ (x.rMoment 4) ((k:ℝ) * x.v * x.W ^ 4)
  unfold SKSharp.ShortBill
  exact ⟨⟨hI3, hL3⟩, ⟨hI4, hL4⟩⟩

end SKSharp.Short.Proofs
