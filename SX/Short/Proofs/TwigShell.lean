module
public import SX.Short.Statements.TwigCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace

private theorem hardStart_eq (N : ℕ) : SKUpper.hardStart N = SKSharp.radius N ^ 2 := rfl

private theorem tw_memBand {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j := by
  constructor
  · rintro ⟨_, hlow, hhi | ⟨h, heq⟩⟩
    · exact ⟨hlow, hhi⟩
    · exact ⟨hlow, by rw [heq]; exact h⟩
  · exact fun h => ⟨h.1.trans (Paper.parisiCDF_le_one ..), h.1, Or.inl h.2⟩

private theorem tw_bandBorel (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  rw [show cdfBand D j =
    {q : Level | bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j} from
    Set.ext fun _ => tw_memBand]
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

private theorem tw_bandMass (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hv : 0 < v := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, freeMeasure,
    ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq (tw_bandBorel D j), Measure.restrict_apply (hq (tw_bandBorel D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv.le)
  rw [← sub_zero (2 * bandValue D.s j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hBand, hFree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hFree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hb : freeQuantile D w ∈ cdfBand D j := hBand
  exact ⟨hFree.1, by linarith only [(tw_memBand.mp hb).2, D.floorRange.1, hc]⟩

private noncomputable def shellK (f : SKSharp.Twig.Fixed) : ℝ := 1 + 3 * |f.K.far|

private noncomputable def shellC0 (β K : ℝ) : ℝ :=
  256 * (1 + 4 * K) * (Real.log (1 + β ^ 2 / (16 * K)) + 667 / 100)

private noncomputable def shellC (f : SKSharp.Twig.Fixed) : ℝ :=
  max 1 (shellC0 f.β (shellK f))

private theorem shellK_ge_one (f : SKSharp.Twig.Fixed) : 1 ≤ shellK f := by
  unfold shellK
  have := abs_nonneg f.K.far
  linarith

private theorem window_bound (r A v ℓ : ℝ) (B : ℕ) (hr : 0 ≤ r) (hA : 1 ≤ A)
    (hfl : A ^ (-(501 / 500 : ℝ)) ≤ v) (hpoly : A ≤ ℓ ^ B)
    (hsmall : r * ℓ ^ (3 * B) ≤ 1 / 4) :
    2 * (r * A ^ (89 / 100 : ℝ) * A) ≤ v := by
  have hA0 : 0 < A := by linarith
  have hc0 : 0 < A ^ (501 / 500 : ℝ) := Real.rpow_pos_of_pos hA0 _
  have hneg : A ^ (-(501 / 500 : ℝ)) = (A ^ (501 / 500 : ℝ))⁻¹ := Real.rpow_neg hA0.le _
  have hvc : (A ^ (501 / 500 : ℝ))⁻¹ ≤ v := by rw [← hneg]; exact hfl
  have hWA : A ^ (89 / 100 : ℝ) * A = A ^ (189 / 100 : ℝ) := by
    rw [show (189 / 100 : ℝ) = 89 / 100 + 1 by norm_num, Real.rpow_add hA0, Real.rpow_one]
  have hexp : A ^ (189 / 100 : ℝ) * A ^ (501 / 500 : ℝ) = A ^ (1446 / 500 : ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  have hA3 : A ^ (1446 / 500 : ℝ) ≤ A ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hA3' : A ^ (3 : ℝ) = A ^ 3 := by
    rw [← Real.rpow_natCast]; norm_num
  have hcube : A ^ 3 ≤ ℓ ^ (3 * B) := by
    calc A ^ 3 ≤ (ℓ ^ B) ^ 3 := pow_le_pow_left₀ hA0.le hpoly 3
      _ = ℓ ^ (3 * B) := by rw [← pow_mul, mul_comm]
  have key : 2 * r * A ^ (189 / 100 : ℝ) * A ^ (501 / 500 : ℝ) ≤ 1 := by
    calc 2 * r * A ^ (189 / 100 : ℝ) * A ^ (501 / 500 : ℝ)
        = 2 * r * (A ^ (189 / 100 : ℝ) * A ^ (501 / 500 : ℝ)) := by ring
      _ = 2 * r * A ^ (1446 / 500 : ℝ) := by rw [hexp]
      _ ≤ 2 * r * A ^ (3 : ℝ) := mul_le_mul_of_nonneg_left hA3 (mul_nonneg (by norm_num) hr)
      _ = 2 * r * A ^ 3 := by rw [hA3']
      _ ≤ 2 * r * ℓ ^ (3 * B) := mul_le_mul_of_nonneg_left hcube (mul_nonneg (by norm_num) hr)
      _ ≤ 1 := by linarith
  have hX : 2 * r * A ^ (189 / 100 : ℝ) ≤ (A ^ (501 / 500 : ℝ))⁻¹ := by
    calc 2 * r * A ^ (189 / 100 : ℝ)
        = 2 * r * A ^ (189 / 100 : ℝ) * A ^ (501 / 500 : ℝ) * (A ^ (501 / 500 : ℝ))⁻¹ :=
          (mul_inv_cancel_right₀ hc0.ne' _).symm
      _ ≤ 1 * (A ^ (501 / 500 : ℝ))⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hc0.le)
      _ = (A ^ (501 / 500 : ℝ))⁻¹ := one_mul _
  calc 2 * (r * A ^ (89 / 100 : ℝ) * A) = 2 * r * (A ^ (89 / 100 : ℝ) * A) := by ring
    _ = 2 * r * A ^ (189 / 100 : ℝ) := by rw [hWA]
    _ ≤ (A ^ (501 / 500 : ℝ))⁻¹ := hX
    _ ≤ v := hvc

private theorem geom_bound (N : ℕ) (β ρ A y : ℝ) (hN : 2 ≤ N) (hA : 0 < A)
    (hρ : ρ = A * SKSharp.radius N ^ 2) (hy0 : 0 ≤ y)
    (hy : y ≤ SKSharp.radius N * A ^ (89 / 100 : ℝ) * A) :
    SKUpper.clockMass N β ρ * y ^ 3 ≤ β ^ 2 * A ^ (667 / 100 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h5 : SKSharp.radius N ^ 5 = (N : ℝ)⁻¹ := by
    unfold SKSharp.radius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num [Real.rpow_neg_one]
  have hNr : (N : ℝ) * SKSharp.radius N ^ 5 = 1 := by
    rw [h5]; exact mul_inv_cancel₀ hNpos.ne'
  have hWA : A ^ (89 / 100 : ℝ) * A = A ^ (189 / 100 : ℝ) := by
    rw [show (189 / 100 : ℝ) = 89 / 100 + 1 by norm_num, Real.rpow_add hA, Real.rpow_one]
  have hy' : y ≤ SKSharp.radius N * A ^ (189 / 100 : ℝ) := by
    calc y ≤ SKSharp.radius N * A ^ (89 / 100 : ℝ) * A := hy
      _ = SKSharp.radius N * (A ^ (89 / 100 : ℝ) * A) := by ring
      _ = SKSharp.radius N * A ^ (189 / 100 : ℝ) := by rw [hWA]
  have hy3 : y ^ 3 ≤ SKSharp.radius N ^ 3 * A ^ (567 / 100 : ℝ) := by
    calc y ^ 3 ≤ (SKSharp.radius N * A ^ (189 / 100 : ℝ)) ^ 3 := pow_le_pow_left₀ hy0 hy' 3
      _ = SKSharp.radius N ^ 3 * A ^ (567 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (A ^ (189 / 100 : ℝ)) 3, ← Real.rpow_mul hA.le]
        norm_num
  have hA567 : A ^ (567 / 100 : ℝ) * A = A ^ (667 / 100 : ℝ) := by
    rw [show (667 / 100 : ℝ) = 567 / 100 + 1 by norm_num, Real.rpow_add hA, Real.rpow_one]
  have hpre : 0 ≤ (N : ℝ) * (β ^ 2 * (A * SKSharp.radius N ^ 2)) :=
    mul_nonneg hNpos.le (mul_nonneg (sq_nonneg β) (mul_nonneg hA.le (sq_nonneg _)))
  unfold SKUpper.clockMass SKUpper.fieldSpeed
  rw [hρ]
  calc (N : ℝ) * (β ^ 2 * (A * SKSharp.radius N ^ 2)) * y ^ 3
      ≤ (N : ℝ) * (β ^ 2 * (A * SKSharp.radius N ^ 2)) *
          (SKSharp.radius N ^ 3 * A ^ (567 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hy3 hpre
    _ = β ^ 2 * (A ^ (567 / 100 : ℝ) * A) * ((N : ℝ) * SKSharp.radius N ^ 5) := by ring
    _ = β ^ 2 * A ^ (667 / 100 : ℝ) := by rw [hA567, hNr, mul_one]

private theorem core_bound (β K v y m A M M0 : ℝ) (hM : M = M0 * v)
    (hK : 1 ≤ K) (hM0 : 0 < M0) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hy : 0 < y) (h2y : 2 * y ≤ v) (hm0 : 0 ≤ m) (hm2 : m ≤ 2 * v) (hA : 1 ≤ A)
    (hyA : M0 * y ^ 3 ≤ β ^ 2 * A ^ (667 / 100 : ℝ)) :
    2 * y * (256 * (1 + 2 * (K * v) / y) / M *
        Real.log (1 + m * y ^ 2 * M / (16 * (1 + 2 * (K * v) / y)))) ≤
      shellC0 β K * (1 + Real.log A) / M0 := by
  subst hM
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A := by linarith
  have hy0 : y ≠ 0 := hy.ne'
  have hKv : 0 ≤ K * v := mul_nonneg hK0.le hv0.le
  have hcpos0 : 0 < 1 + 2 * (K * v) / y := by
    have := div_nonneg (mul_nonneg zero_le_two hKv) hy.le
    linarith
  set count := 1 + 2 * (K * v) / y with hcount
  have e : count * y = y + 2 * (K * v) := by
    rw [hcount, add_mul, one_mul, div_mul_cancel₀ _ hy0]
  have hcy : 2 * (K * v) ≤ count * y := by linarith
  have hQ : 0 ≤ M0 * y ^ 2 := mul_nonneg hM0.le (sq_nonneg y)

  have hP : 2 * y * (256 * count / (M0 * v)) ≤ 256 * (1 + 4 * K) / M0 := by
    have h1 : 2 * y * count = 2 * y + 4 * (K * v) := by
      have h2 : 2 * y * count = 2 * (count * y) := by ring
      rw [h2, e]; ring
    have h2 : 2 * y * count ≤ (1 + 4 * K) * v := by nlinarith
    calc 2 * y * (256 * count / (M0 * v)) = 256 * (2 * y * count) / (M0 * v) := by ring
      _ ≤ 256 * ((1 + 4 * K) * v) / (M0 * v) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hM0 hv0).le
      _ = 256 * (1 + 4 * K) / M0 := by
          rw [div_eq_div_iff (mul_pos hM0 hv0).ne' hM0.ne']; ring

  have hm1 : 0 ≤ m * y ^ 2 * (M0 * v) / (16 * count) := by
    apply div_nonneg _ (by linarith)
    exact mul_nonneg (mul_nonneg hm0 (sq_nonneg y)) (mul_pos hM0 hv0).le
  set X := 1 + m * y ^ 2 * (M0 * v) / (16 * count) with hXdef
  have hX1 : 1 ≤ X := by linarith
  have hT : m * y ^ 2 * (M0 * v) / (16 * count) ≤ M0 * y ^ 3 / (16 * K) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hpos1 : 0 ≤ y ^ 2 * (M0 * v) * (16 * K) :=
      mul_nonneg (mul_nonneg (sq_nonneg y) (mul_pos hM0 hv0).le) (by linarith)
    have s1 : m * y ^ 2 * (M0 * v) * (16 * K) ≤ 2 * v * (y ^ 2 * (M0 * v) * (16 * K)) := by
      calc m * y ^ 2 * (M0 * v) * (16 * K) = m * (y ^ 2 * (M0 * v) * (16 * K)) := by ring
        _ ≤ 2 * v * (y ^ 2 * (M0 * v) * (16 * K)) := mul_le_mul_of_nonneg_right hm2 hpos1
    have s2 : 2 * v * (y ^ 2 * (M0 * v) * (16 * K)) = 32 * K * (M0 * y ^ 2) * (v * v) := by ring
    have hvv : v * v ≤ v := by nlinarith
    have s3 : 32 * K * (M0 * y ^ 2) * (v * v) ≤ 32 * K * (M0 * y ^ 2) * v :=
      mul_le_mul_of_nonneg_left hvv (mul_nonneg (mul_nonneg (by norm_num) hK0.le) hQ)
    have s4 : 32 * K * (M0 * y ^ 2) * v ≤ M0 * y ^ 3 * (16 * count) := by
      calc 32 * K * (M0 * y ^ 2) * v = 16 * (M0 * y ^ 2) * (2 * (K * v)) := by ring
        _ ≤ 16 * (M0 * y ^ 2) * (count * y) :=
            mul_le_mul_of_nonneg_left hcy (mul_nonneg (by norm_num) hQ)
        _ = M0 * y ^ 3 * (16 * count) := by ring
    linarith [s1, s2, s3, s4]
  have hyA' : M0 * y ^ 3 / (16 * K) ≤ β ^ 2 * A ^ (667 / 100 : ℝ) / (16 * K) :=
    div_le_div_of_nonneg_right hyA (by linarith)
  have hAk1 : 1 ≤ A ^ (667 / 100 : ℝ) := Real.one_le_rpow hA (by norm_num)
  have hβK : 0 ≤ β ^ 2 / (16 * K) := div_nonneg (sq_nonneg β) (by linarith)
  have hc1 : 1 ≤ 1 + β ^ 2 / (16 * K) := by linarith
  have hc0 : 0 < 1 + β ^ 2 / (16 * K) := by linarith
  have hXc : X ≤ (1 + β ^ 2 / (16 * K)) * A ^ (667 / 100 : ℝ) := by
    have e1 : β ^ 2 * A ^ (667 / 100 : ℝ) / (16 * K) = β ^ 2 / (16 * K) * A ^ (667 / 100 : ℝ) := by
      ring
    have e2 : (1 + β ^ 2 / (16 * K)) * A ^ (667 / 100 : ℝ)
        = A ^ (667 / 100 : ℝ) + β ^ 2 / (16 * K) * A ^ (667 / 100 : ℝ) := by ring
    linarith [hT, hyA', e1, e2, hAk1, hXdef]
  have hXpos : 0 < X := by linarith
  have hlogX1 : Real.log X ≤ Real.log ((1 + β ^ 2 / (16 * K)) * A ^ (667 / 100 : ℝ)) :=
    Real.log_le_log hXpos hXc
  have hlogmul : Real.log ((1 + β ^ 2 / (16 * K)) * A ^ (667 / 100 : ℝ))
      = Real.log (1 + β ^ 2 / (16 * K)) + 667 / 100 * Real.log A := by
    rw [Real.log_mul hc0.ne' (Real.rpow_pos_of_pos hA0 _).ne', Real.log_rpow hA0]
  have hLc : 0 ≤ Real.log (1 + β ^ 2 / (16 * K)) := Real.log_nonneg hc1
  have hLA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : Real.log X ≤ (Real.log (1 + β ^ 2 / (16 * K)) + 667 / 100) * (1 + Real.log A) := by
    nlinarith [mul_nonneg hLc hLA]
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hP0 : 0 ≤ 256 * (1 + 4 * K) / M0 := div_nonneg (by linarith) hM0.le
  unfold shellC0
  calc 2 * y * (256 * count / (M0 * v) * Real.log X)
      = (2 * y * (256 * count / (M0 * v))) * Real.log X := by ring
    _ ≤ (256 * (1 + 4 * K) / M0) * Real.log X := mul_le_mul_of_nonneg_right hP hlogX0
    _ ≤ (256 * (1 + 4 * K) / M0) * ((Real.log (1 + β ^ 2 / (16 * K)) + 667 / 100) *
          (1 + Real.log A)) := mul_le_mul_of_nonneg_left hlog2 hP0
    _ = 256 * (1 + 4 * K) * (Real.log (1 + β ^ 2 / (16 * K)) + 667 / 100) *
          (1 + Real.log A) / M0 := by ring

private theorem eventual_wins (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ SKSharp.radius n * SKSharp.BudgetScale.ell n ^ (3 * B) ≤ 1 / 4 := by
  filter_upwards [SKSharp.BudgetScale.polylog_to_root (A := 4) (by norm_num) (3 * B),
    eventually_ge_atTop 2] with n hn hn2
  have hn0 : 0 < n := by omega
  have hr0 : 0 < SKSharp.radius n := SKSharp.radius_pos hn0
  have ht0 : 0 < SKSharp.BudgetScale.root n := SKSharp.BudgetScale.root_pos hn0
  have hrt : SKSharp.radius n ≤ SKSharp.BudgetScale.root n := by
    unfold SKSharp.BudgetScale.root
    calc SKSharp.radius n = SKSharp.radius n ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ SKSharp.radius n ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr0 (SKSharp.radius_le hn0) (by norm_num)
  have h1 : SKSharp.radius n * (4 * SKSharp.BudgetScale.ell n ^ (3 * B))
      ≤ SKSharp.radius n * (SKSharp.BudgetScale.root n)⁻¹ :=
    mul_le_mul_of_nonneg_left hn hr0.le
  have h2 : SKSharp.radius n * (SKSharp.BudgetScale.root n)⁻¹ ≤ 1 := by
    calc SKSharp.radius n * (SKSharp.BudgetScale.root n)⁻¹
        ≤ SKSharp.BudgetScale.root n * (SKSharp.BudgetScale.root n)⁻¹ :=
          mul_le_mul_of_nonneg_right hrt (inv_nonneg.2 ht0.le)
      _ = 1 := mul_inv_cancel₀ ht0.ne'
  exact ⟨hn2, by linarith⟩

private theorem band_shell (f : SKSharp.Twig.Fixed) (b : SKSharp.Twig.Band f)
    (hn : 2 ≤ b.n) (hwin : SKSharp.radius b.n * SKSharp.BudgetScale.ell b.n ^ (3 * f.B) ≤ 1 / 4) :
    SKSharp.Twig.Shell b (shellC f) := by
  unfold SKSharp.Twig.Shell
  obtain ⟨hNO, hβO, hρO, -⟩ := b.node
  have hDN : b.D.N = b.n := hNO
  have hDβ : b.D.β = f.β := hβO
  have hDρ : b.D.ρ = b.ρ := hρO
  have hDN2 : 2 ≤ b.D.N := by rw [hDN]; exact hn
  have hρle : b.D.ρ ≤ 1 / 2 := by rw [hDρ]; exact b.half
  have hHS : 0 < SKUpper.hardStart b.n := by
    rw [hardStart_eq]; exact pow_pos (SKSharp.radius_pos (by omega)) 2
  have hA1 : 1 ≤ b.A := by
    show 1 ≤ b.D.ρ / SKUpper.hardStart b.D.N
    rw [hDN, hDρ]; exact (one_le_div hHS).2 b.hρ
  have hA0 : 0 < b.A := by linarith
  have hr' : 0 < SKSharp.radius b.D.N := SKSharp.radius_pos (by omega)
  have hr0 : 0 ≤ b.r := hr'.le
  have hv0 : 0 < b.v := Geometry.bandValue_pos b.D b.h
  have hβpos : 0 < b.D.β := by have := f.β₁; rw [hDβ]; linarith
  have hρpos : 0 < b.D.ρ := by rw [hDρ]; exact lt_of_lt_of_le hHS b.hρ
  have hM0 : 0 < SKUpper.clockMass b.D.N b.D.β b.D.ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_pos (by exact_mod_cast (by omega : 0 < b.D.N)) (mul_pos (pow_pos hβpos 2) hρpos)
  have hwin' : SKSharp.radius b.D.N * SKSharp.BudgetScale.ell b.n ^ (3 * f.B) ≤ 1 / 4 := by
    rw [hDN]; exact hwin
  have hWA2 : 2 * (b.W * b.A) ≤ b.v :=
    window_bound (SKSharp.radius b.D.N) b.A b.v (SKSharp.BudgetScale.ell b.n) f.B hr0 hA1
      b.floor b.poly hwin'
  have hρdef : b.D.ρ = b.A * SKSharp.radius b.D.N ^ 2 := by
    show b.D.ρ = b.D.ρ / SKUpper.hardStart b.D.N * SKSharp.radius b.D.N ^ 2
    rw [hardStart_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hr'.ne')]
  have hMT : SKUpper.MomentTrial b.D :=
    ⟨hDN2, by rw [hDβ]; exact f.β₁, hρpos, (native.slope.1 _ _ b.pen).2⟩
  have hOρ : SKUpper.hardStart b.O.N ≤ b.O.ρ := by rw [hNO, hρO]; exact b.hρ
  have hClock : SKUpper.VarianceClockGeometry b.D :=
    (trialCenterClock b.O b.D hOρ hDN2 hρle b.pen).1
  have hb : b.η ≤ (freeMeasure b.D).restrict (cdfBand b.D b.h) :=
    Measure.restrict_le_self.trans (SKSharp.UpperFlank.coarseRetainedBand_le.trans
      (Measure.restrict_le_self.trans (SKSharp.UpperFlank.baseBand_le b.O b.D f.top b.A b.h).2))
  have hS : MeasurableSet (hardNear b.D b.h f.K.far) :=
    SKSharp.UpperFlank.hardNear_measurable hClock b.h f.K.far
  have hAhard : ∀ᵐ q ∂b.η, q ∈ hardNear b.D b.h f.K.far := by
    unfold SKSharp.Twig.Band.η SKSharp.UpperFlank.earlyLongOriginal
    exact ae_restrict_mem hS
  intro η hη y hy
  have hηF : η ≤ (freeMeasure b.D).restrict (cdfBand b.D b.h) := hη.trans hb
  have := freeMeasure_finite_reserve b.D
  have hsupp : ∀ᵐ q ∂(freeMeasure b.D), q ∈ freeSupport b.D :=
    ae_iff.2 (Measure.measure_compl_support_of_regular)
  have : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure b.D)
    (hηF.trans Measure.restrict_le_self)
  have hy0 : 0 ≤ y :=
    le_trans (mul_nonneg hr0 (Real.rpow_nonneg (mul_nonneg hA0.le hv0.le) _)) hy.1
  have h2y : 2 * y ≤ b.v := (mul_le_mul_of_nonneg_left hy.2 (by norm_num)).trans hWA2
  have hbd : ∀ q, 0 ≤ SKSharp.physicalSquareShellAt b.D y q ∧
      SKSharp.physicalSquareShellAt b.D y q ≤ 8 * y ^ 2 :=
    fun q => ⟨(SKSharp.physicalSquareShellAt_bounds b.D y hy0 q).1,
      (SKSharp.physicalSquareShellAt_bounds b.D y hy0 q).2⟩
  have hI : Integrable (fun q => SKSharp.physicalSquareShellAt b.D y q) η :=
    Integrable.of_bound (SKSharp.physicalSquareShellAt_measurable b.D y).aestronglyMeasurable
      (8 * y ^ 2) (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (hbd q).1]; exact (hbd q).2)
  have hA' : ∀ᵐ q ∂η, q ∈ hardNear b.D b.h f.K.far :=
    Filter.Eventually.filter_mono (ae_mono hη) hAhard
  have hSupp : ∀ᵐ q ∂η, q ∈ freeSupport b.D :=
    Filter.Eventually.filter_mono (ae_mono (hηF.trans Measure.restrict_le_self)) hsupp
  have hRange : ∀ᵐ q ∂η, expectedSelfOverlap b.D q ≤ shellK f * b.v := by
    filter_upwards [hA', hSupp] with q hq1 hq2
    have hm3 := SKSharp.mean_le_three_varianceMap b.D hDN2 hρle hq2
    have hv' : (varianceMap b.D q : ℝ) ≤ f.K.far * b.v := hq1.2
    have habs : f.K.far * b.v ≤ |f.K.far| * b.v :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hv0.le
    have e : shellK f * b.v = b.v + 3 * (|f.K.far| * b.v) := by unfold shellK; ring
    rw [e]
    linarith
  have hK1 : 0 ≤ shellK f * b.v := mul_nonneg (by linarith [shellK_ge_one f]) hv0.le
  have hL0 : 0 ≤ 1 + Real.log b.A := by linarith [Real.log_nonneg hA1]
  have hC0 : 0 ≤ shellC f := le_trans zero_le_one (by unfold shellC; exact le_max_left _ _)
  refine ⟨hI.const_mul (2 * y), ?_⟩
  rcases hy0.eq_or_lt with h0 | hpos
  · subst h0
    have hz : SKSharp.UpperFlank.listAbs η
        (fun q => 2 * 0 * SKSharp.physicalSquareShellAt b.D 0 q) = 0 := by
      simp [SKSharp.UpperFlank.listAbs]
    rw [hz]
    exact div_nonneg (mul_nonneg hC0 hL0) hM0.le
  · have hp := SKSharp.physicalSquareShell_on_range b.D hMT b.h η hηF hpos hK1 hRange
    dsimp only at hp
    have hm2 : η.real univ ≤ 2 * b.v :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (hηF univ)).trans (tw_bandMass b.D b.h)
    have hyA : SKUpper.clockMass b.D.N b.D.β b.D.ρ * y ^ 3 ≤ b.D.β ^ 2 * b.A ^ (667 / 100 : ℝ) :=
      geom_bound b.D.N b.D.β b.D.ρ b.A y hDN2 hA0 hρdef hy0 hy.2
    have hcore := core_bound b.D.β (shellK f) b.v y (η.real univ) b.A
      (SKUpper.clockMass b.D.N b.D.β b.D.ρ * bandValue b.D.s b.h)
      (SKUpper.clockMass b.D.N b.D.β b.D.ρ) rfl (shellK_ge_one f) hM0 hv0 b.cap hpos h2y
      measureReal_nonneg hm2 hA1 hyA
    have hint : SKSharp.UpperFlank.listAbs η (fun q => 2 * y * SKSharp.physicalSquareShellAt b.D y q) =
        2 * y * ∫ q, SKSharp.physicalSquareShellAt b.D y q ∂η := by
      unfold SKSharp.UpperFlank.listAbs
      have habs : ∀ q, |2 * y * SKSharp.physicalSquareShellAt b.D y q| =
          2 * y * SKSharp.physicalSquareShellAt b.D y q := fun q =>
        abs_of_nonneg (mul_nonneg (by linarith) (hbd q).1)
      simp only [habs]
      exact integral_const_mul _ _
    have hC0' : shellC0 b.D.β (shellK f) ≤ shellC f := by
      unfold shellC; rw [hDβ]; exact le_max_right _ _
    rw [hint]
    calc 2 * y * ∫ q, SKSharp.physicalSquareShellAt b.D y q ∂η
        ≤ 2 * y * (256 * (1 + 2 * (shellK f * b.v) / y) /
            (SKUpper.clockMass b.D.N b.D.β b.D.ρ * bandValue b.D.s b.h) *
              Real.log (1 + η.real univ * y ^ 2 *
                (SKUpper.clockMass b.D.N b.D.β b.D.ρ * bandValue b.D.s b.h) /
                  (16 * (1 + 2 * (shellK f * b.v) / y)))) :=
          mul_le_mul_of_nonneg_left hp (by linarith)
      _ ≤ shellC0 b.D.β (shellK f) * (1 + Real.log b.A) /
            SKUpper.clockMass b.D.N b.D.β b.D.ρ := hcore
      _ ≤ shellC f * (1 + Real.log b.A) / SKUpper.clockMass b.D.N b.D.β b.D.ρ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC0' hL0) hM0.le

public theorem TwigShell : SKSharp.Twig.ShellStatement := by
  intro f
  refine ⟨shellC f, by unfold shellC; exact le_max_left _ _, ?_⟩
  unfold SKSharp.Twig.Often
  filter_upwards [eventual_wins f.B] with n hn
  intro b hb
  exact band_shell f b (by rw [hb]; exact hn.1) (by rw [hb]; exact hn.2)

end SKSharp.Short.Proofs
