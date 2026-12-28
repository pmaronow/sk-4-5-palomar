module
public import SX.Short.Statements.Mean

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open UpperFlank BudgetScale

private theorem cap_iv_eq (D : Trial) (ν : Measure Level) :
    integratedVariance D ν = ∫ q, varianceIntegrand D q ∂ν := rfl

private theorem cap_rho_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.D.ρ := by
  have hA : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
  have hh : 0 ≤ hardStart x.D.N := by
    unfold hardStart
    positivity
  have hpos : 0 < hardStart x.D.N := by
    rcases hh.lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hA
      linarith
  have h1 := (le_div_iff₀ hpos).mp hA
  linarith

private theorem cap_var_nonneg (D : Trial) (q : Level) : 0 ≤ varianceIntegrand D q :=
  integral_nonneg fun _ => sq_nonneg _

private theorem cap_thermal_nonneg (D : Trial) (q : Level) : 0 ≤ physicalThermalSquare D q :=
  integral_nonneg fun _ => sq_nonneg _

private theorem cap_v_nonneg {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 ≤ x.v :=
  (Geometry.bandValue_pos x.D x.i).le

private theorem cap_var_int {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    Integrable (varianceIntegrand x.D) x.η₀ := by
  have hle : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  exact (physicalTraceDecompositionV3 x.D (cap_rho_pos x)).varianceIntegrable.mono_measure hle

public theorem MeanCap : SKSharp.Mean.CapStatement := by
  unfold SKSharp.Mean.CapStatement
  intro s n x f y a l hmeas hpar hshock

  have hζ : y.μ ≤ y.ζ := SKSharp.UpperFlank.shortMeanSelected_dom y.ζ x.r x.A x.d y.j
  have hsub : y.μ ≤ x.η₀ := hζ.trans y.caps.sub

  unfold SKSharp.Mean.parity at hpar
  have hpar' := hpar.filter_mono (ae_mono hsub)
  have hcurv : ∀ᵐ p ∂y.μ, |rightCurvature x.D (varianceMap x.D p)| ≤ y.b :=
    y.caps.curv.filter_mono (ae_mono hζ)

  have hbound : ∀ᵐ p ∂y.μ, |f.meanU p| ≤
      y.b * varianceIntegrand x.D p + ((a:ℝ)*x.v) * physicalThermalSquare x.D p := by
    filter_upwards [hpar', hcurv] with p h1 h2
    have hv : 0 ≤ varianceIntegrand x.D p := cap_var_nonneg x.D p
    have h3 : |rightCurvature x.D (varianceMap x.D p)| * varianceIntegrand x.D p ≤
        y.b * varianceIntegrand x.D p := mul_le_mul_of_nonneg_right h2 hv
    linarith

  have hvI : Integrable (varianceIntegrand x.D) y.μ := (cap_var_int x).mono_measure hsub
  have hsh : Integrable (physicalThermalSquare x.D) x.η₀ ∧
      SKSharp.UpperFlank.listAbs x.η₀ (physicalThermalSquare x.D) ≤ x.shock l := hshock
  have hT : Integrable (physicalThermalSquare x.D) y.μ := hsh.1.mono_measure hsub
  have hg : Integrable (fun p => y.b * varianceIntegrand x.D p +
      ((a:ℝ)*x.v) * physicalThermalSquare x.D p) y.μ :=
    (hvI.const_mul y.b).add (hT.const_mul ((a:ℝ)*x.v))
  have hmeasU : AEStronglyMeasurable f.meanU y.μ := hmeas.mono_measure hsub
  have hbound' : ∀ᵐ p ∂y.μ, ‖f.meanU p‖ ≤
      y.b * varianceIntegrand x.D p + ((a:ℝ)*x.v) * physicalThermalSquare x.D p :=
    hbound.mono fun p hp => by rw [Real.norm_eq_abs]; exact hp
  have hIntU : Integrable f.meanU y.μ := Integrable.mono' hg hmeasU hbound'

  have habs : SKSharp.UpperFlank.listAbs y.μ f.meanU ≤
      ∫ p, (y.b * varianceIntegrand x.D p + ((a:ℝ)*x.v) * physicalThermalSquare x.D p) ∂y.μ := by
    unfold SKSharp.UpperFlank.listAbs
    exact integral_mono_ae hIntU.abs hg hbound
  have hsplit : ∫ p, (y.b * varianceIntegrand x.D p + ((a:ℝ)*x.v) * physicalThermalSquare x.D p) ∂y.μ
      = y.b * integratedVariance x.D y.μ + ((a:ℝ)*x.v) * ∫ p, physicalThermalSquare x.D p ∂y.μ := by
    rw [integral_add (hvI.const_mul y.b) (hT.const_mul ((a:ℝ)*x.v)),
      integral_const_mul, integral_const_mul, cap_iv_eq]

  have hTle : ∫ p, physicalThermalSquare x.D p ∂y.μ ≤ x.shock l := by
    have h1 : ∫ p, physicalThermalSquare x.D p ∂y.μ ≤ ∫ p, physicalThermalSquare x.D p ∂x.η₀ :=
      integral_mono_measure hsub (Eventually.of_forall fun p => cap_thermal_nonneg x.D p) hsh.1
    have h2 : SKSharp.UpperFlank.listAbs x.η₀ (physicalThermalSquare x.D) =
        ∫ p, physicalThermalSquare x.D p ∂x.η₀ := by
      unfold SKSharp.UpperFlank.listAbs
      exact integral_congr_ae (Eventually.of_forall fun p =>
        abs_of_nonneg (cap_thermal_nonneg x.D p))
    exact h1.trans (h2 ▸ hsh.2)
  have hva : 0 ≤ (a:ℝ)*x.v := mul_nonneg (Nat.cast_nonneg a) (cap_v_nonneg x)
  have hfin := mul_le_mul_of_nonneg_left hTle hva
  unfold SKSharp.ShortBill
  refine ⟨hIntU, ?_⟩
  linarith [habs, hsplit, hfin]

end SKSharp.Short.Proofs
