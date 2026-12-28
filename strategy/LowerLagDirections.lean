module
public import LowerDyadicPath
public import LowerDirectionalSquare

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

theorem x_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level} (hab : a ≤ b) :
    Measurable[past D b] (x D a) := by
  obtain ⟨F,hF,hM⟩ := martingale hN hρ
  rw [← hF b]
  exact ((hM.stronglyMeasurable a).mono (F.mono hab)).measurable

theorem realPath_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a : ℝ} {b : Level}
    (hab : a ≤ b) : Measurable[past D b] (realPath D a) :=
  x_past D hN hρ ((monotone_projIcc zero_le_one hab).trans_eq (projIcc_val zero_le_one b))

theorem lagStep_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q : Level}
    {u z : ℝ} (hu : 0 ≤ u) (hz : z-u ≤ (q:ℝ)) :
    Measurable[past D q] (lagStep D u z) := by
  exact (realPath_past D hN hρ hz).sub (realPath_past D hN hρ (by linarith only [hu,hz]))

theorem lagStep_measurable (D : Trial) (u : ℝ) :
    Measurable (Function.uncurry (lagStep D u)) := by
  have h (c : ℝ) : Measurable (fun z : ℝ × Point D => realPath D (z.1-c) z.2) := by
    have hm : Measurable (fun z : ℝ × Point D => (z.1-c,z.2)) :=
      (measurable_fst.sub_const c).prodMk measurable_snd
    simpa only [Function.comp_def,Function.uncurry] using (realPath_measurable D).comp hm
  change Measurable (fun z : ℝ × Point D =>
    realPath D (z.1-u) z.2-realPath D (z.1-2*u) z.2)
  exact (h u).sub (h (2*u))

theorem residual_uncurry (D : Trial) :
    Measurable (fun z : Level × Point D => residual D z.1 z.2) := by
  have hcast : Measurable (fun ω : Point D => (show Sample D from ω)) :=
    fun _ h => h.nullMeasurableSet
  have hs : Measurable (spin D) :=
    (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ)).comp
      (measurable_snd.comp hcast)
  have hc : Measurable (fun z : Level × Point D => ((z.1:ℝ),z.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h : Measurable (fun z : Level × Point D => realPath D (z.1:ℝ) z.2) := by
    simpa only [Function.comp_def,Function.uncurry] using (realPath_measurable D).comp hc
  have hx : Measurable (fun z : Level × Point D => x D z.1 z.2) := by
    simpa only [realPath,projIcc_val] using h
  exact (hs.comp measurable_snd).sub hx

theorem projectedSquares_clock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q z : Level} (hqz : q < z)
    {V : Point D → Field D.N} (hV : Measurable[past D q] V)
    {κ d u : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hu : 0 < u)
    (hCDF : ∀ t ∈ Icc (0:ℝ) 1, κ*t ≤ cdf D t)
    (hlo : d ≤ (q:ℝ)) (hgap : u ≤ (z:ℝ)-(q:ℝ)) (k : ℕ) (hk : 0 < k) :
    let R := 10*k.factorial*(432/(clockMass D.N D.β D.ρ*(κ*d)^2*u))^k
    (∫ ω, Exit.proj (V ω) (residual D z ω)^k ∂law D) ≤ R ∧
      (∫ ω, normalizedCovariance D z (V ω) ω^k ∂law D) ≤ R := by
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  have hM : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    have hβ := D.positiveBeta
    have hsize : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
    positivity
  have hC := elapsedClock_linear_lower D hρ.le hκ.le hCDF hqz.le
  have hC' : clockMass D.N D.β D.ρ * (κ*d)^2*u ≤ elapsedClock D q z :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hlo hκ.le) 2) hM.le) hgap hu.le
       (mul_nonneg hM.le (sq_nonneg _))).trans hC
  have hR := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 432 by norm_num)
    (mul_pos (mul_pos hM (by positivity)) hu) hC'
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (by norm_num) (positive hρ hqz).le) hR k)
    (show (0:ℝ) ≤ 10*k.factorial by positivity)
  have h1 : (∫ ω, Exit.proj (V ω) (residual D z ω)^k ∂law D) ≤
      10*k.factorial*(432/elapsedClock D q z)^k := by
    simpa only [Measure.restrict_univ,probReal_univ,mul_one]
      using projectedMoment hN hρ hqz hV (MeasurableSet.univ (m := past D q)) k
  exact ⟨h1.trans h,(normalizedCovariance_moment hN hρ hqz hV k hk).trans h⟩

end
end SKSharp.Path
