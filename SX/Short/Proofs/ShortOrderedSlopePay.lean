module
public import SX.Short.Statements.OrderedSlope

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKUpper SKSharp.Heat SKSharp.UpperFlank

private theorem moving_fraction_cost {s : ShortScope} {n : ℕ}
    (d : ShortOrderedData s n) (k : ℕ) (finite : IsFiniteMeasure d.χ)
    (fractions : d.Fractions k) :
    d.Cost d.moving (d.H * ((k : ℝ)^10 * d.err k 1)) := by
  let _ : IsFiniteMeasure d.χ := finite
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let F : ShortOrderedZ → ℝ → ℝ := fun z θ => d.slopeDiff (d.fraction θ) z
  let B : ShortOrderedZ → ℝ := fun z => ∫ θ, F z θ ∂μ
  let J : ShortOrderedZ → ℝ := fun z => -((varianceMap d.D z.1 : ℝ) - varianceMap d.D z.2)
  change Integrable (Function.uncurry F) (d.χ.prod μ) ∧
    (∀ᵐ θ ∂μ, d.Cost (fun z => F z θ) ((k : ℝ)^10 * d.err k 1)) ∧
    (∀ᵐ z ∂d.χ, Integrable (F z) μ ∧ d.moving z = J z * B z) at fractions
  obtain ⟨hF, hCuts, hMoving⟩ := fractions
  have hB : Integrable B d.χ := hF.integral_prod_left
  have hPrice : listAbs d.χ B ≤ (k : ℝ)^10 * d.err k 1 :=
    integrated_fraction_price d.χ μ (F := F) hF (hCuts.mono fun _ h => h.2)
  have hJ : Measurable J := by
    have hClock : Measurable (fun q : Level => (varianceMap d.D q : ℝ)) := by
      rw [← trialClockEquiv_eq d.D d.f.hc]
      exact (continuous_subtype_val.comp (trialClockEquiv d.D d.f.hc).continuous).measurable
    exact ((hClock.comp measurable_fst).sub (hClock.comp measurable_snd)).neg
  have hGap : ∀ᵐ z ∂d.χ, |J z| ≤ d.H := by
    filter_upwards [d.pair.actual.pair.filter_mono (ae_mono d.pair.history.dominated)] with z hz
    have hMono : StrictMono (varianceMap d.D) := d.f.hc.2.2.2.2.1
    have hOrder : (varianceMap d.D z.2 : ℝ) ≤ varianceMap d.D z.1 := (hMono hz.1).le
    dsimp only [J]
    rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hOrder)]
    exact hz.2.2.2.2.2.2.1
  have hProduct : Integrable (fun z => J z * B z) d.χ :=
    hB.bdd_mul hJ.aestronglyMeasurable (hGap.mono fun _ hz => by
      simpa only [Real.norm_eq_abs] using hz)
  have hIntegrable : Integrable d.moving d.χ :=
    hProduct.congr (hMoving.mono fun _ hz => hz.2.symm)
  have hPointwise : ∀ᵐ z ∂d.χ, |d.moving z| ≤ d.H * |B z| := by
    filter_upwards [hMoving, hGap] with z hz hg
    rw [hz.2, abs_mul]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  have hH : 0 ≤ d.H :=
    mul_nonneg (radius_pos d.D.positiveSize).le (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)
  refine ⟨hIntegrable, ?_⟩
  calc
    listAbs d.χ d.moving ≤ ∫ z, d.H * |B z| ∂d.χ :=
      integral_mono_ae hIntegrable.abs (hB.abs.const_mul d.H) hPointwise
    _ = d.H * listAbs d.χ B := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hPrice hH

private theorem replica_price {r A K D₂ : ℝ} (hr : 0 ≤ r) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hReplica : D₂ ≤ K * r^2 * A^(-(2 / 3 : ℝ))) :
    rankWidth r A ^ 3 * Real.sqrt D₂ ≤ K * (r^4 * A^(-(3 / 100 : ℝ))) := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hKnonneg : 0 ≤ K := zero_le_one.trans hK
  have hWidth : 0 ≤ rankWidth r A := mul_nonneg hr (Real.rpow_nonneg hApos.le _)
  have hSqrt : Real.sqrt D₂ ≤ K * r * A^(-(1 / 3 : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hReplica.trans ?_⟩
    have hKsq : K ≤ K^2 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hK hKnonneg
    calc
      _ ≤ K^2 * r^2 * A^(-(2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKsq (sq_nonneg r)) (Real.rpow_nonneg hApos.le _)
      _ = (K * r * A^(-(1 / 3 : ℝ)))^2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hApos.le]
        norm_num
  calc
    _ ≤ rankWidth r A ^ 3 * (K * r * A^(-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hSqrt (pow_nonneg hWidth _)
    _ = K * r^4 * A^(-(241 / 750 : ℝ)) := by
      rw [rankWidth, mul_pow, ← Real.rpow_mul_natCast hApos.le]
      calc
        _ = K * r ^ 4 * (A^((1 / 250 : ℝ) * (3 : ℕ)) * A^(-(1 / 3 : ℝ))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hApos]
          norm_num
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
        (mul_nonneg hKnonneg (pow_nonneg hr _))

private theorem exceptional_price {r A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hA : 1 ≤ A)
    (hCap : A ≤ r^(-(7 / 20 : ℝ))) :
    rankWidth r A ^ 2 * r^10 ≤ r^4 * A^(-(3 / 100 : ℝ)) := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hPower : r^8 * A^(19 / 500 : ℝ) ≤ 1 := by
    have hExponent : A^(19 / 500 : ℝ) ≤ A := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hA (show (19 / 500 : ℝ) ≤ 1 by norm_num)
    calc
      _ ≤ r^8 * r^(-(7 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hExponent.trans hCap) (pow_nonneg hr.le _)
      _ = r^(153 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr]
        norm_num
      _ ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  calc
    _ = (r^4 * A^(-(3 / 100 : ℝ))) * (r^8 * A^(19 / 500 : ℝ)) := by
      rw [rankWidth, mul_pow, ← Real.rpow_mul_natCast hApos.le]
      calc
        _ = r^12 * A^((1 / 250 : ℝ) * (2 : ℕ)) := by ring
        _ = r^12 * (A^(-(3 / 100 : ℝ)) * A^(19 / 500 : ℝ)) := by
          rw [← Real.rpow_add hApos]
          norm_num
        _ = _ := by ring
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hPower
          (mul_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg hApos.le _))

private theorem singleton_budget {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (good : d.Good k) : d.H * ((k : ℝ)^10 * d.err k 1) ≤ d.budget k := by
  let r := d.x.r
  let A := d.x.A
  let W := d.W k
  let T := r^4 * A^(-(3 / 100 : ℝ))
  have hr : 0 < r := radius_pos d.D.positiveSize
  have hr1 : r ≤ 1 := radius_le d.D.positiveSize
  have hA : 1 ≤ A := d.x.one
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hCap : A ≤ r^(-(7 / 20 : ℝ)) := by
    change d.x.O.ρ / hardStart d.x.O.N ≤ (radius d.x.O.N)^(-(7 / 20 : ℝ))
    simpa only [← d.x.time.1] using d.x.cap
  have hk2 : (2 : ℝ) ≤ k := by
    exact_mod_cast (show 2 ≤ k from (by decide : 2 ≤ 100000).trans good.geom.large)
  have hk1 : (1 : ℝ) ≤ k := (by norm_num : (1 : ℝ) ≤ 2).trans hk2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkW : (k : ℝ) ≤ W := by
    change (k : ℝ) ≤ (k : ℝ) * (1 + Real.log A)
    calc
      (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.log_nonneg hA)) hk0
  have hW1 : 1 ≤ W := hk1.trans hkW
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hReplica : d.H^3 * Real.sqrt d.D₂ ≤ (k : ℝ) * T :=
    replica_price hr.le hA hk1 good.bounds.replica.2
  have hExceptional : d.H^2 * r^10 ≤ T := exceptional_price hr hr1 hA hCap
  have hT0 : 0 ≤ T := mul_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg hA0 _)
  have hH0 : 0 ≤ d.H := mul_nonneg hr.le (Real.rpow_nonneg hA0 _)
  have hTgoal : T ≤ d.goal := by
    have hVar : 0 ≤ integratedVariance d.D d.x.η := by
      unfold integratedVariance
      exact integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    have hCurv : 0 ≤ d.x.b₀ := mul_nonneg hr.le (Real.rpow_nonneg hA0 _)
    have hMass : 0 ≤ d.x.M :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) d.D.timeRange.1)
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hCurv hH0) hVar)).trans
      (le_add_of_nonneg_right (div_nonneg hH0 hMass))
  have hKsum : (k : ℝ) + 1 ≤ (k : ℝ)^2 := by
    calc
      (k : ℝ) + 1 ≤ (k : ℝ) + k := add_le_add le_rfl hk1
      _ = (k : ℝ) * 2 := by ring
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hk2 hk0
  have hCoeff : (k : ℝ)^10 * W^5 * ((k : ℝ) + 1) ≤ W^40 := by
    calc
      _ ≤ W^10 * W^5 * W^2 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hkW 10) (pow_nonneg hW0 _))
          (hKsum.trans (pow_le_pow_left₀ hk0 hkW 2))
          (add_nonneg hk0 zero_le_one) (mul_nonneg (pow_nonneg hW0 _) (pow_nonneg hW0 _))
      _ = W^17 := by ring
      _ ≤ _ := pow_le_pow_right₀ hW1 (by decide)
  calc
    _ = (k : ℝ)^10 * W^5 * (d.H^3 * Real.sqrt d.D₂ + d.H^2 * r^10) := by
      change d.H * ((k : ℝ)^10 * (W^5 * d.H^2 * Real.sqrt d.D₂ + W^5 * d.H * r^10)) = _
      ring
    _ ≤ (k : ℝ)^10 * W^5 * (((k : ℝ) + 1) * T) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hk0 _) (pow_nonneg hW0 _))
      rw [add_mul, one_mul]
      exact add_le_add hReplica hExceptional
    _ = ((k : ℝ)^10 * W^5 * ((k : ℝ) + 1)) * T := by ring
    _ ≤ W^40 * T := mul_le_mul_of_nonneg_right hCoeff hT0
    _ ≤ d.budget k := mul_le_mul_of_nonneg_left hTgoal (pow_nonneg hW0 _)

public theorem ShortOrderedSlopePay : SKSharp.ShortOrderedSlopePayStatement := by
  intro s n d k good fractions
  have hCost := moving_fraction_cost d k good.geom.finite fractions
  exact ⟨hCost.1, hCost.2.trans (singleton_budget d k good)⟩

end SKSharp.Short.Proofs
