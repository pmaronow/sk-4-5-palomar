module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Topology
open scoped ENNReal
open SKUpper

private theorem sbMemBand {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2*bandValue D.s j := by
  constructor
  · rintro ⟨_, hlow, hhi | ⟨h, heq⟩⟩
    · exact ⟨hlow, hhi⟩
    · exact ⟨hlow, by rw [heq]; exact h⟩
  · exact fun h => ⟨h.1.trans (Paper.parisiCDF_le_one ..), h.1, Or.inl h.2⟩

private theorem sbBandBorel (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  rw [show cdfBand D j =
    {q : Level | bandValue D.s j ≤ cdf D q ∧ cdf D q < 2*bandValue D.s j} from
    Set.ext fun _ => sbMemBand]
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

private theorem sbBandMass (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hv : 0 < v := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, freeMeasure,
    ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq (sbBandBorel D j), Measure.restrict_apply (hq (sbBandBorel D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv.le)
  rw [← sub_zero (2 * bandValue D.s j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hBand, hFree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hFree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hb : freeQuantile D w ∈ cdfBand D j := hBand
  exact ⟨hFree.1, by linarith only [(sbMemBand.mp hb).2, D.floorRange.1, hc]⟩

private theorem sbCubeNegThird (y : ℝ) (hy : 0 < y) :
    (y ^ (-(1/3:ℝ))) ^ 3 = y⁻¹ := by
  have h : -(1/3:ℝ) * ((3:ℕ):ℝ) = -1 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, h, Real.rpow_neg_one]

private theorem sbScaleArith (β r A v : ℝ) (hr : 0 < r) (hA : 0 < A) (hv : 0 < v) :
    β^2 * A / r^3 * v = β^2 / (r * (A*v) ^ (-(1/3:ℝ)))^3 := by
  have hr3 : r^3 ≠ 0 := pow_ne_zero 3 hr.ne'
  rw [mul_pow, sbCubeNegThird (A*v) (mul_pos hA hv)]
  have hAv : A * v ≠ 0 := (mul_pos hA hv).ne'
  field_simp

private theorem sbRadiusV (r A v : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 < A)
    (hv : A ^ (-(501/500:ℝ)) ≤ v) (hcap : A ≤ r ^ (-(7/20:ℝ))) :
    0 < r * (A*v) ^ (-(1/3:ℝ)) ∧ r * (A*v) ^ (-(1/3:ℝ)) ≤ 1 := by
  have hpA : 0 < A ^ (501/500:ℝ) := Real.rpow_pos_of_pos hA _
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) hv
  have hAv : 0 < A * v := mul_pos hA hvpos
  have hu : 0 < (A*v) ^ (-(1/3:ℝ)) := Real.rpow_pos_of_pos hAv _
  have hw : 0 < A ^ (1/1500:ℝ) := Real.rpow_pos_of_pos hA _
  have hw3 : (A ^ (1/1500:ℝ)) ^ 3 = A ^ (1/500:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  have hA1 : A ^ (1/500:ℝ) * A = A ^ (501/500:ℝ) := by
    rw [← Real.rpow_add_one hA.ne']
    norm_num
  have hinvp : 1 ≤ A ^ (501/500:ℝ) * v := by
    have h1 : (A ^ (501/500:ℝ))⁻¹ ≤ v := by
      rw [← Real.rpow_neg hA.le]
      exact hv
    have h2 := mul_le_mul_of_nonneg_left h1 hpA.le
    rw [mul_inv_cancel₀ hpA.ne'] at h2
    exact h2
  have key : 1 ≤ A ^ (1/500:ℝ) * (A*v) := by
    calc (1:ℝ) ≤ A ^ (501/500:ℝ) * v := hinvp
      _ = A ^ (1/500:ℝ) * (A*v) := by rw [← hA1]; ring
  have hinv : (A*v)⁻¹ ≤ A ^ (1/500:ℝ) := by
    calc (A*v)⁻¹ ≤ (A*v)⁻¹ * (A ^ (1/500:ℝ) * (A*v)) :=
          le_mul_of_one_le_right (inv_nonneg.2 hAv.le) key
      _ = A ^ (1/500:ℝ) := by field_simp
  have hu_le : (A*v) ^ (-(1/3:ℝ)) ≤ A ^ (1/1500:ℝ) := by
    by_contra hcon
    rw [not_le] at hcon
    have hpos2 : 0 < ((A*v) ^ (-(1/3:ℝ)))^2 + (A*v) ^ (-(1/3:ℝ)) * A ^ (1/1500:ℝ)
        + (A ^ (1/1500:ℝ))^2 :=
      add_pos (add_pos (pow_pos hu 2) (mul_pos hu hw)) (pow_pos hw 2)
    have h3 : (A ^ (1/1500:ℝ))^3 < ((A*v) ^ (-(1/3:ℝ)))^3 := by
      nlinarith [mul_pos (sub_pos.2 hcon) hpos2]
    rw [hw3, sbCubeNegThird (A*v) hAv] at h3
    linarith [hinv]
  have hu_le' : A ^ (1/1500:ℝ) ≤ (r ^ (-(7/20:ℝ))) ^ (1/1500:ℝ) :=
    Real.rpow_le_rpow hA.le hcap (by norm_num)
  rw [← Real.rpow_mul hr.le] at hu_le'
  have hexp : -(7/20:ℝ) * (1/1500:ℝ) = -(7/30000:ℝ) := by norm_num
  rw [hexp] at hu_le'
  have hfull : (A*v) ^ (-(1/3:ℝ)) ≤ r ^ (-(7/30000:ℝ)) := hu_le.trans hu_le'
  have hpow1 := Real.rpow_add hr 1 (-(7/30000:ℝ))
  rw [Real.rpow_one] at hpow1
  have hle1 : r ^ (1 + -(7/30000:ℝ)) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  have hrw : r * (A*v) ^ (-(1/3:ℝ)) ≤ r * r ^ (-(7/30000:ℝ)) :=
    mul_le_mul_of_nonneg_left hfull hr.le
  exact ⟨mul_pos hr hu, by linarith⟩

private theorem sbDeltaBound (r A v Q : ℝ) (hr : 0 < r) (hA : 0 < A)
    (hcap : A ≤ r ^ (-(7/20:ℝ))) (hv : A ^ (-(501/500:ℝ)) ≤ v)
    (hQ : Q * r ^ (493/10000:ℝ) ≤ 1) : Q * (r ^ (1/100:ℝ)) ^ 40 ≤ v := by
  have hlow : r ^ (3507/10000:ℝ) ≤ A ^ (-(501/500:ℝ)) := by
    have h1 : A ^ (501/500:ℝ) ≤ (r ^ (-(7/20:ℝ))) ^ (501/500:ℝ) :=
      Real.rpow_le_rpow hA.le hcap (by norm_num)
    rw [← Real.rpow_mul hr.le] at h1
    have hexp : -(7/20:ℝ) * (501/500:ℝ) = -(3507/10000:ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hr.le] at h1
    rw [Real.rpow_neg hA.le]
    calc r ^ (3507/10000:ℝ) = ((r ^ (3507/10000:ℝ)))⁻¹⁻¹ := (inv_inv _).symm
      _ ≤ (A ^ (501/500:ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hA _) h1
  have hv' : r ^ (3507/10000:ℝ) ≤ v := hlow.trans hv
  have hsplit : (r ^ (1/100:ℝ)) ^ 40 = r ^ (3507/10000:ℝ) * r ^ (493/10000:ℝ) := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  rw [hsplit]
  calc Q * (r ^ (3507/10000:ℝ) * r ^ (493/10000:ℝ))
      = (Q * r ^ (493/10000:ℝ)) * r ^ (3507/10000:ℝ) := by ring
    _ ≤ 1 * r ^ (3507/10000:ℝ) :=
        mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hr.le _)
    _ = r ^ (3507/10000:ℝ) := one_mul _
    _ ≤ v := hv'

private theorem sbDepth (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    1 ≤ a * (2:ℝ) ^ (⌈Real.logb 2 (1/a)⌉₊) ∧
      ∀ i < ⌈Real.logb 2 (1/a)⌉₊, a * (2:ℝ) ^ i ≤ 1 := by
  have h1a : 1 ≤ 1/a := one_le_one_div ha ha1
  have hL0 : 0 ≤ Real.logb 2 (1/a) := Real.logb_nonneg (by norm_num) h1a
  have hkey : (2:ℝ) ^ Real.logb 2 (1/a) = 1/a :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hceil1 : Real.logb 2 (1/a) ≤ (⌈Real.logb 2 (1/a)⌉₊ : ℝ) := Nat.le_ceil _
  have hceil2 : (⌈Real.logb 2 (1/a)⌉₊ : ℝ) < Real.logb 2 (1/a) + 1 :=
    Nat.ceil_lt_add_one hL0
  have hpowm : ∀ m : ℕ, (2:ℝ) ^ m = (2:ℝ) ^ ((m:ℝ)) := fun m => (Real.rpow_natCast 2 m).symm
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hceil1
    rw [hkey, ← hpowm] at h
    have h' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_one_div_cancel ha.ne'] at h'
    exact h'
  · intro i hi
    have hi2 : i + 1 ≤ ⌈Real.logb 2 (1/a)⌉₊ := hi
    have hi' : (i:ℝ) + 1 ≤ (⌈Real.logb 2 (1/a)⌉₊ : ℝ) := by exact_mod_cast hi2
    have hiL : (i:ℝ) ≤ Real.logb 2 (1/a) := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hiL
    rw [hkey, ← hpowm] at h
    have h' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_one_div_cancel ha.ne'] at h'
    exact h'

private theorem sbEventuallyLe (Q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Q * (radius n) ^ (493/10000:ℝ) ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(493/50000:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => ((n:ℝ)) ^ (-(493/50000:ℝ))) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => Q * (radius n) ^ (493/10000:ℝ)) atTop (𝓝 0) := by
    have h4 : (fun n : ℕ => Q * (radius n) ^ (493/10000:ℝ)) =
        fun n : ℕ => Q * ((n:ℝ)) ^ (-(493/50000:ℝ)) := by
      funext n
      rw [radius, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rw [h4]
    have h5 := h2.const_mul Q
    rw [mul_zero] at h5
    exact h5
  exact (h3.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).mono fun n hn => hn.le

private theorem sbBase {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    (hTrial : MomentTrial x.D) (hQ : s.Q * (radius n) ^ (493/10000:ℝ) ≤ 1) :
    SKSharp.Shell.Base x := by
  have hn2 : 2 ≤ n := x.size
  have hn1 : 0 < n := by omega
  have hNn : x.D.N = n := x.time.1
  have hβ : x.D.β = s.β := x.time.2.1
  have hDρ : x.D.ρ = x.ρ := x.time.2.2.1
  have hHpos : 0 < hardStart n := pow_pos (radius_pos hn1) 2
  have hr0 : 0 < radius n := radius_pos hn1
  have hr1 : radius n ≤ 1 := by
    unfold radius
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1' (by norm_num)
  have hrN : radius x.D.N = radius n := by rw [hNn]
  have hA : 0 < x.A := by
    show 0 < x.D.ρ / hardStart x.D.N
    rw [hNn, hDρ]
    exact div_pos (lt_of_lt_of_le hHpos x.hρ) hHpos
  have hv : x.A ^ (-(501/500:ℝ)) ≤ x.v := x.high
  have hcap : x.A ≤ (radius x.D.N) ^ (-(7/20:ℝ)) := by
    rw [hrN]
    exact x.cap
  have hv0 : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) hv
  have hrx : 0 < x.r := by
    show 0 < radius x.D.N
    rw [hrN]; exact hr0
  have hr1x : x.r ≤ 1 := by
    show radius x.D.N ≤ 1
    rw [hrN]; exact hr1
  have hrad : x.radiusV ∈ Ioc (0:ℝ) 1 := by
    have h := sbRadiusV x.r x.A x.v hrx hr1x hA hv hcap
    exact ⟨h.1, h.2⟩
  have htime : x.M = s.β^2 * x.A / x.r^3 := by
    simp only [ShortCase.M, ShortCase.A, ShortCase.r]
    rw [SKSharp.UpperFlank.physical_clockMass hn1 hNn, hβ, hNn]
  have hscale : x.M * x.v = s.β^2 / x.radiusV^3 := by
    rw [htime]
    exact sbScaleArith s.β x.r x.A x.v hrx hA hv0
  have hcover : x.η₀ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    x.geometry.2.2.2.2.2.1.trans (Measure.restrict_mono (fun q hq => hq.1.1) le_rfl)
  have hmass : ((freeMeasure x.D).restrict (cdfBand x.D x.i)).real univ ≤ 2 * x.v :=
    sbBandMass x.D x.i
  have hΔ : s.Cw * pressureWidth x.D ≤ x.v := by
    have h1 : s.Cw * pressureWidth x.D ≤ s.Q * (radius n ^ (1/100:ℝ)) ^ 40 := x.delta
    have h2 := sbDeltaBound (radius n) x.A x.v s.Q hr0 hA x.cap hv hQ
    exact h1.trans h2
  have hrange : ∀ᵐ q ∂((freeMeasure x.D).restrict (cdfBand x.D x.i)),
      expectedSelfOverlap x.D q ≤ 12 * s.C * x.v := by
    have hD2 : 2 ≤ x.D.N := by rw [hNn]; exact hn2
    have hDρ2 : x.D.ρ ≤ 1/2 := by rw [hDρ]; exact x.ht
    have hVCS := penalizedClockSupport x.D (trialCenter x.O) hD2 hDρ2 x.penalty
    have hfree : ∀ᵐ q ∂(freeMeasure x.D), q ∈ freeSupport x.D :=
      Measure.support_mem_ae
    filter_upwards [ae_restrict_of_ae hfree, ae_restrict_mem (sbBandBorel x.D x.i)]
      with q hq2 hq1
    have hov : expectedSelfOverlap x.D q ≤ 4 * (q:ℝ) := (hVCS.2.2.2.2.1 q hq2).2.2.1
    have hcdf : cdf x.D q < 2 * x.v := by
      obtain ⟨_, _, hc⟩ := hq1
      rcases hc with h | ⟨h1, h2⟩
      · exact h
      · rw [h2]; exact h1
    have hgrow : (q:ℝ) ≤ s.C * (cdf x.D q + s.Cw * pressureWidth x.D) :=
      x.controls.growth (q:ℝ) q.2
    have h3 : cdf x.D q + s.Cw * pressureWidth x.D ≤ 3 * x.v := by linarith
    have h4 : s.C * (cdf x.D q + s.Cw * pressureWidth x.D) ≤ s.C * (3 * x.v) :=
      mul_le_mul_of_nonneg_left h3 (by linarith [s.c])
    have h5 : s.C * (3 * x.v) = 3 * (s.C * x.v) := by ring
    have h6 : 12 * s.C * x.v = 4 * (3 * (s.C * x.v)) := by ring
    rw [h6]
    linarith
  have hdep := sbDepth x.radiusV hrad.1 hrad.2
  exact
    { trial := hTrial
      temp := hβ
      beta := by rw [hβ]; exact le_of_lt s.beta
      pos := hv0
      rad := hrad
      scale := hscale
      time := htime
      cover := hcover
      mass := hmass
      range := hrange
      endpt := hdep.1
      small := hdep.2 }

public theorem ShellBase : SKSharp.Shell.ShellBaseStatement := by
  unfold SKSharp.Shell.ShellBaseStatement SKSharp.Shell.Uniform
  intro s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEv⟩ := trialCenterMoments s.beta
  refine Filter.Eventually.of_forall (fun _ => ?_)
  filter_upwards [hEv, sbEventuallyLe s.Q] with n h1 h2
  intro x _ _
  exact sbBase x (h1 x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty).1.1 h2

end SKSharp.Short.Proofs
