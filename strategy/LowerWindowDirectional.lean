module
public import LowerDyadicConditional
public import LowerTruncateAverage

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1100000

theorem average_directionalSquare (D : Trial) (hρ : 0 < D.ρ) (π : ProbabilityMeasure Level)
    (V : Level → Point D → Field D.N) (hm : Measurable (Function.uncurry V))
    {B T C : ℝ} (hV : ∀ q ω, ‖V q ω‖ ≤ B) (hT : 0 < T)
    (j k : ℕ)
    (hPro : ∀ᵐ q ∂(π : Measure Level),
      (∫ ω, Exit.proj (V q ω) (residual D q ω)^j ∂law D) ≤ C ∧
      (∫ ω, normalizedCovariance D q (V q ω) ω^j ∂law D) ≤ C) :
    let bound := 2^(k+1)*(T^(k+1)*(∫ ω, (∫ q, ‖V q ω‖^2 ∂(π : Measure Level))^(k+1) ∂law D)
          + (B^2*4)^(k+1)*(C/T^j))
    (∫ ω, (∫ q, directionalSquare D q (V q ω) ω ∂(π : Measure Level))^(k+1) ∂law D) ≤ bound ∧
    (∫ ω, (∫ q, conditionalDirectionalSquare D q (V q ω) ω ∂(π : Measure Level))^(k+1) ∂law D) ≤ bound := by
  let Q : Measure Level := π
  let P := law D
  let W (q : Level) (ω : Point D) := ‖V q ω‖^2
  let G (q : Level) (ω : Point D) := Exit.proj (V q ω) (residual D q ω)
  let J (q : Level) (ω : Point D) := normalizedCovariance D q (V q ω) ω
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  have hW : Measurable (Function.uncurry W) := hm.norm.pow_const 2
  have hG : Measurable (Function.uncurry G) := by
    unfold G Function.uncurry Exit.proj
    exact (((hm.inner (𝕜 := ℝ) (residual_uncurry D)).abs.div hm.norm).pow_const 2)
  have hCJ : Measurable (fun z : Level × Point D => (z.1,(V z.1 z.2,z.2))) :=
    measurable_fst.prodMk (hm.prodMk measurable_snd)
  have hJ : Measurable (Function.uncurry J) := by
    change Measurable (fun z : Level × Point D => normalizedCovariance D z.1 (V z.1 z.2) z.2)
    simpa only [Function.comp_def] using (normalizedCovariance_uncurry D hρ).comp hCJ
  have hWb (q : Level) (ω : Point D) : W q ω ∈ Icc 0 (B^2) :=
    ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (hV q ω) _⟩
  have hGPro : ∀ᵐ q ∂Q, (∫ ω, G q ω^j ∂P) ≤ C := hPro.mono fun _ hp => hp.1
  have hJPro : ∀ᵐ q ∂Q, (∫ ω, J q ω^j ∂P) ≤ C := hPro.mono fun _ hp => hp.2
  constructor
  · simp_rw [directionalSquare_eq_mul]
    exact LowerTruncation.average_mul_moment Q P W G hW hG (sq_nonneg B)
      (by norm_num) hT hWb (fun q ω => exit_proj_bounds D q (V q ω) ω) j k hGPro
  · exact LowerTruncation.average_mul_moment Q P W J hW hJ (sq_nonneg B)
      (by norm_num) hT hWb (fun q ω => normalizedCovariance_bounds D q (V q ω) ω) j k hJPro

theorem average_directionalSquare_clock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {d h u κ B R W : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hud : u ≤ d/2) (hκ : 0 < κ) (hR : 0 < R)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h))
    (hCDF : ∀ t ∈ Icc (0:ℝ) 1, κ*t ≤ cdf D t)
    (V : Level → Point D → Field D.N) (hm : Measurable (Function.uncurry V))
    (hV : ∀ q : Level, Measurable[past D (projIcc 0 1 zero_le_one ((q:ℝ)-u))] (V q))
    (hVb : ∀ q ω, ‖V q ω‖ ≤ B) (j k : ℕ) (hj : 0 < j)
    (hW : (∫ ω, (∫ q, ‖V q ω‖^2 ∂(π : Measure Level))^(k+1) ∂law D) ≤ W) :
    let D₁ := 432/(clockMass D.N D.β D.ρ*(κ*(d/2))^2*u)
    let bound := 2^(k+1)*((R*D₁)^(k+1)*W + (B^2*4)^(k+1)*(10*j.factorial/R^j))
    (∫ ω, (∫ q, directionalSquare D q (V q ω) ω ∂(π : Measure Level))^(k+1) ∂law D) ≤ bound ∧
    (∫ ω, (∫ q, conditionalDirectionalSquare D q (V q ω) ω ∂(π : Measure Level))^(k+1) ∂law D) ≤ bound := by
  let D₁ := 432/(clockMass D.N D.β D.ρ*(κ*(d/2))^2*u)
  have hM : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    have hb := D.positiveBeta
    have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
    positivity
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hPro : ∀ᵐ q ∂(π : Measure Level),
      (∫ ω, Exit.proj (V q ω) (residual D q ω)^j ∂law D) ≤ 10*j.factorial*D₁^j ∧
        (∫ ω, normalizedCovariance D q (V q ω) ω^j ∂law D) ≤ 10*j.factorial*D₁^j := by
    filter_upwards [hπ] with q hq
    let p : Level := projIcc 0 1 zero_le_one ((q:ℝ)-u)
    have hx : (q:ℝ)-u ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hd,hud,hq.1],
      by linarith only [q.property.2,hu]⟩
    have hp : (p:ℝ) = (q:ℝ)-u := congrArg Subtype.val (projIcc_of_mem zero_le_one hx)
    have hpq : p < q := by
      change (p:ℝ) < q
      rw [hp]
      exact sub_lt_self _ hu
    exact projectedSquares_clock D hN hρ hpq (hV q) hκ (half_pos hd) hu hCDF
      (by rw [hp]; linarith only [hud,hq.1]) (by rw [hp]; linarith) j hj
  have hPk := average_directionalSquare D hρ π V hm hVb (mul_pos hR hD₁) j k hPro
  have hmul : 10*(j.factorial:ℝ)*D₁^j/(R*D₁)^j = 10*j.factorial/R^j := by
    rw [mul_pow]
    field_simp
  have hb : 2^(k+1)*((R*D₁)^(k+1)*(∫ ω, (∫ q, ‖V q ω‖^2 ∂(π : Measure Level))^(k+1) ∂law D)
          + (B^2*4)^(k+1)*(10*j.factorial*D₁^j/(R*D₁)^j)) ≤
      2^(k+1)*((R*D₁)^(k+1)*W + (B^2*4)^(k+1)*(10*j.factorial/R^j)) := by
    rw [hmul]
    gcongr
  exact ⟨hPk.1.trans hb,hPk.2.trans hb⟩

end
end SKSharp.Path
