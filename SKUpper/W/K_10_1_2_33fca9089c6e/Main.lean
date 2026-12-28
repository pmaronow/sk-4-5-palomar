module
public import SKUpper.Statements.II.ElapsedPredictionParts

open MeasureTheory Filter

namespace SKUpper

private theorem elapsedClock_pos_of_lt {D : Trial} {a b : Level}
    (hρ : 0 < D.ρ) (hab : a < b) : 0 < elapsedClock D a b := by
  have hab' : (a : ℝ) < (b : ℝ) := hab
  have hs : 0 < D.s := D.floorRange.1
  have hfloor : D.s ≤ cdf D 0 := by
    have h := (QuantitativePaper.mem_scalarFloor_iff D.s D.profile.val).mp D.profile.property
    rw [QuantitativePaper.zeroMass_eq_parisiCDF_zero] at h
    exact h
  have hmono : Monotone (cdf D) := Paper.parisiCDF_monotone _
  have hsq : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun x y hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (hmono hxy) 2
  have hbound : (∫ _ in (a : ℝ)..(b : ℝ), D.s ^ 2) ≤
      ∫ r in (a : ℝ)..(b : ℝ), cdf D r ^ 2 := by
    apply intervalIntegral.integral_mono_on hab'.le intervalIntegrable_const hsq.intervalIntegrable
    intro r hr
    exact pow_le_pow_left₀ hs.le (hfloor.trans (hmono (a.property.1.trans hr.1))) 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hintegral := (mul_pos (sub_pos.mpr hab') (sq_pos_of_pos hs)).trans_le hbound
  unfold elapsedClock clockMass fieldSpeed
  exact mul_pos (mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)) hintegral

private theorem elapsed_project_zero_ae {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) {f : Ω → ℝ}
    (hf : f =ᵐ[(X.law : Measure Ω)] 0) :
    ∀ᵐ ω ∂(X.law : Measure Ω), X.project a q f ω = 0 := by
  let P : Measure Ω := X.law
  let μ := P.completion
  change μ[f | X.past a q] =ᵐ[μ] (0 : NullMeasurableSpace Ω P → ℝ)
  have h :
      μ[f | X.past a q] =ᵐ[μ] μ[(0 : NullMeasurableSpace Ω P → ℝ) | X.past a q] :=
    condExp_congr_ae hf
  exact h.trans (EventuallyEq.of_eq condExp_zero)

private theorem elapsed_hellinger_zero_ae {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) {f : Ω → ℝ}
    (hf : f =ᵐ[(X.law : Measure Ω)] 0) {lo hi : ℝ} (hlo : lo < hi) :
    ∀ᵐ ω ∂(X.law : Measure Ω), X.hellinger a q f lo hi ω = 0 := by
  have tail_zero (E : Set Ω) (hE : ∀ᵐ ω ∂(X.law : Measure Ω), ω ∉ E) :
      ∀ᵐ ω ∂(X.law : Measure Ω), X.project a q (elapsedIndicator E) ω = 0 := by
    apply elapsed_project_zero_ae
    filter_upwards [hE] with ω hω
    simp [elapsedIndicator, hω]
  by_cases hhi : 0 < hi
  · have htail := tail_zero {u | hi ≤ f u} (by
      filter_upwards [hf] with ω hω
      change f ω = 0 at hω
      simpa only [Set.mem_ofPred_eq, hω] using hhi.not_ge)
    filter_upwards [htail] with ω hω
    simp [ElapsedExperiment.hellinger, hω]
  · have hlo' : lo < 0 := hlo.trans_le (le_of_not_gt hhi)
    have htail := tail_zero {u | f u ≤ lo} (by
      filter_upwards [hf] with ω hω
      change f ω = 0 at hω
      simpa only [Set.mem_ofPred_eq, hω] using hlo'.not_ge)
    filter_upwards [htail] with ω hω
    simp [ElapsedExperiment.hellinger, hω]

public theorem elapsedPredictionRawProjectedSquares_of_deps :
    ElapsedPredictionRawProjectedSquaresStatement := by
  intro D _hN hρ Ω _ X a b hab _hX V _hV hdegenerate f
  have hVzero := hdegenerate.resolve_left (elapsedClock_pos_of_lt hρ hab).ne'
  have hf : f =ᵐ[(X.law : Measure Ω)] 0 := by
    filter_upwards [hVzero] with ω hω
    change V ω = 0 at hω
    simp [f, ElapsedExperiment.spinDot, hω]
  constructor
  · intro lo hi hlo
    have hb := elapsed_hellinger_zero_ae X a b hf hlo
    have ha := elapsed_hellinger_zero_ae X a a hf hlo
    filter_upwards [elapsed_project_zero_ae X a a hb, ha] with ω hp hω
    simp [hp, hω]
  · have hp := elapsed_project_zero_ae X a b hf
    have hres : (fun u => (f u - X.project a b f u)^2) =ᵐ[(X.law : Measure Ω)] 0 := by
      filter_upwards [hf, hp] with ω hω hproj
      change f ω = 0 at hω
      simp [hω, hproj]
    filter_upwards [hres, elapsed_project_zero_ae X a b hres] with ω hω hproj
    change (f ω - X.project a b f ω)^2 = 0 at hω
    simp [ElapsedExperiment.rawSquare, ElapsedExperiment.projectedSquare, hω, hproj]

end SKUpper
