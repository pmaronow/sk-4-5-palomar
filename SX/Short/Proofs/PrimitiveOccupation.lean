module
public import SX.Short.Statements.PrimitivePanels
public import HeatShiftOccupation
public import HeatTrialExpansion

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

noncomputable section

private theorem piece_bound {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (lo hi u v : Z → SKUpper.Level) (hu : Measurable u) (hv : Measurable v)
    (hDom : ∀ᵐ z ∂χ, lo z ≤ u z ∧ u z ≤ v z ∧ v z ≤ hi z)
    {e : ℝ} (hOcc : ∀ q : SKUpper.Level, χ.real {z | q ∈ Icc (lo z) (hi z)} ≤ e)
    (F : SKUpper.Level → ℝ) (hF : Monotone F) (hF₀ : ∀ q, 0 ≤ F q) (hF₁ : ∀ q, F q ≤ 1) :
    Integrable (fun z => F (v z) - F (u z)) χ ∧ (∫ z, (F (v z) - F (u z)) ∂χ) ≤ e := by
  have hFm : Measurable F := hF.measurable
  have hbound : ∀ᵐ z ∂χ, ‖F (v z) - F (u z)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun z => by
      show ‖F (v z) - F (u z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hF₀ (v z), hF₀ (u z), hF₁ (v z), hF₁ (u z)]
  refine ⟨Integrable.of_bound ((hFm.comp hv).sub (hFm.comp hu)).aestronglyMeasurable 1 hbound, ?_⟩
  have h := SKSharp.Heat.Placement.occupied_monotone_increment χ lo hi u v hu hv hDom hOcc F hF hF₀ hF₁
  exact h.trans_eq (mul_one e)

private theorem cdf_monotone (D : SKUpper.Trial) :
    Monotone (fun q : SKUpper.Level => SKUpper.cdf D (q : ℝ)) :=
  fun _ _ hab => Paper.parisiCDF_monotone D.profile.val (show _ ≤ _ from hab)

public theorem PrimitiveOccupation : SKSharp.Primitive.OccupationStatement := by
  intro β r o Z _ d
  have : IsFiniteMeasure d.χ := d.fin

  have hDom : ∀ᵐ z ∂d.χ, d.lo z ≤ (d.x z).2 ∧ (d.x z).2 ≤ d.t z ∧ d.t z ≤ d.hi z := by
    filter_upwards [d.good] with z hz
    obtain ⟨hw, _, _⟩ := hz
    obtain ⟨_, hmem, hxt, _, hth⟩ := hw
    exact ⟨(hmem (d.x z).2 (by simp)).2, hxt, hth⟩
  have hu : Measurable (fun z => (d.x z).2) := measurable_snd.comp d.mx
  have hv : Measurable d.t := d.mt

  have hcdf₀ : ∀ q : SKUpper.Level, 0 ≤ SKUpper.cdf r.D (q : ℝ) :=
    fun q => Paper.parisiCDF_nonneg _ _
  have hcdf₁ : ∀ q : SKUpper.Level, SKUpper.cdf r.D (q : ℝ) ≤ 1 :=
    fun q => Paper.parisiCDF_le_one _ _
  have hφ : Monotone (SKUpper.varianceMap r.D) :=
    (SKSharp.Heat.CompactRow.trialVarianceClock_properties r.D r.hc).2.1.monotone
  have hvm : Monotone (fun q : SKUpper.Level => (SKUpper.varianceMap r.D q : ℝ)) :=
    fun a b hab => show ((SKUpper.varianceMap r.D a : SKUpper.Level) : ℝ) ≤
      ((SKUpper.varianceMap r.D b : SKUpper.Level) : ℝ) from hφ hab
  have hvm₀ : ∀ q : SKUpper.Level, 0 ≤ (SKUpper.varianceMap r.D q : ℝ) :=
    fun q => (SKUpper.varianceMap r.D q).property.1
  have hvm₁ : ∀ q : SKUpper.Level, (SKUpper.varianceMap r.D q : ℝ) ≤ 1 :=
    fun q => (SKUpper.varianceMap r.D q).property.2
  have h1 := piece_bound d.χ d.lo d.hi (fun z => (d.x z).2) d.t hu hv hDom d.occ
    (fun q => SKUpper.cdf r.D (q : ℝ)) (cdf_monotone r.D) hcdf₀ hcdf₁
  have h2 := piece_bound d.χ d.lo d.hi (fun z => (d.x z).2) d.t hu hv hDom d.occ
    (fun q => (SKUpper.varianceMap r.D q : ℝ)) hvm hvm₀ hvm₁
  have hI1 : Integrable (fun z => SKUpper.cdf r.D (d.t z) - SKUpper.cdf r.D (d.x z).2) d.χ := h1.1
  have hM1 : (∫ z, (SKUpper.cdf r.D (d.t z) - SKUpper.cdf r.D (d.x z).2) ∂d.χ) ≤ d.e := h1.2
  have hI2 : Integrable (fun z => (SKUpper.varianceMap r.D (d.t z) : ℝ) -
      (SKUpper.varianceMap r.D (d.x z).2 : ℝ)) d.χ := h2.1
  have hM2 : (∫ z, ((SKUpper.varianceMap r.D (d.t z) : ℝ) -
      (SKUpper.varianceMap r.D (d.x z).2 : ℝ)) ∂d.χ) ≤ d.e := h2.2
  unfold SKSharp.Primitive.Occupation
  show Integrable (fun z => (SKUpper.cdf r.D (d.t z) - SKUpper.cdf r.D (d.x z).2) +
      ((SKUpper.varianceMap r.D (d.t z) : ℝ) - (SKUpper.varianceMap r.D (d.x z).2 : ℝ))) d.χ ∧
    (∫ z, ((SKUpper.cdf r.D (d.t z) - SKUpper.cdf r.D (d.x z).2) +
      ((SKUpper.varianceMap r.D (d.t z) : ℝ) - (SKUpper.varianceMap r.D (d.x z).2 : ℝ))) ∂d.χ) ≤
      2 * d.e
  have key : (∫ z, ((SKUpper.cdf r.D (d.t z) - SKUpper.cdf r.D (d.x z).2) +
      ((SKUpper.varianceMap r.D (d.t z) : ℝ) - (SKUpper.varianceMap r.D (d.x z).2 : ℝ))) ∂d.χ) =
      (∫ z, (SKUpper.cdf r.D (d.t z) - SKUpper.cdf r.D (d.x z).2) ∂d.χ) +
      (∫ z, ((SKUpper.varianceMap r.D (d.t z) : ℝ) - (SKUpper.varianceMap r.D (d.x z).2 : ℝ)) ∂d.χ) :=
    integral_add hI1 hI2
  refine ⟨hI1.add hI2, ?_⟩
  rw [key]
  linarith [hM1, hM2]

end

end SKSharp.Short.Proofs
