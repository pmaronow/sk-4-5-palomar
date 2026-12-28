module
public import SX.Long.Statements.SpineThermal
public import ULongCone
public import UClippedPhysical

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper SKSharp.UpperFlank
open scoped ENNReal

private theorem physT_nonneg (D : Trial) (q : Level) : 0 ≤ physicalThermalSquare D q :=
  integral_nonneg fun _ => sq_nonneg _

private theorem tau_sq (D : Trial) (q : Level) :
    Real.sqrt (physicalThermalSquare D q) ^ 2 = physicalThermalSquare D q :=
  Real.sq_sqrt (physT_nonneg D q)

set_option maxHeartbeats 400000 in
private theorem cone_meas (D : Trial) (b : ℝ) : Measurable (actualConeAt D b) := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hj : Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) :=
    actualCenteredSelf_joint D
  have h1 := hj.comp (show Measurable (fun x : (Level × Level) × Sample D => (x.1.1, x.2)) by fun_prop)
  have h2 := hj.comp (show Measurable (fun x : (Level × Level) × Sample D => (x.1.2, x.2)) by fun_prop)
  have hF : Measurable (fun x : (Level × Level) × Sample D =>
      (max (|centeredSelf D x.1.1 x.2| - 2 * |centeredSelf D x.1.2 x.2| - b) 0) ^ 2) :=
    (((h1.abs.sub (h2.abs.const_mul 2)).sub_const b).max measurable_const).pow_const 2
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := physicalLaw D)).measurable

private theorem cone_diag (D : Trial) {b : ℝ} (hb : 0 < b) (q : Level) :
    actualConeAt D b (q, q) = 0 := by
  show ∫ x, (max (|centeredSelf D q x| - 2 * |centeredSelf D q x| - b) 0) ^ 2 ∂physicalLaw D = 0
  have hz : ∀ x : Sample D,
      (max (|centeredSelf D q x| - 2 * |centeredSelf D q x| - b) 0) ^ 2 = 0 := by
    intro x
    have h1 : |centeredSelf D q x| - 2 * |centeredSelf D q x| - b ≤ 0 := by
      linarith [abs_nonneg (centeredSelf D q x)]
    rw [max_eq_right h1]
    norm_num
  simp only [hz, integral_zero]

private theorem cone_integrable (d : SKSharp.Long.Row) (hd : SKSharp.Long.Spine.Data d)
    [IsFiniteMeasure d.η] (s : Bool) :
    Integrable (actualConeAt d.D d.B) (SKSharp.Long.Spine.law d s) := by
  have hB : 0 ≤ d.B := (lt_of_lt_of_le hd.pos.1 hd.pos.2.1).le
  have hmap : (SKSharp.Long.Spine.law d s).map Prod.fst ≤ (2:ℝ≥0∞) • d.η :=
    (hd.bounds s).2.2.2.1
  have hcl : Integrable (clipTailAt d.D (2 * d.B)) ((2:ℝ≥0∞) • d.η) :=
    (clipTailAt_integrable d.D (2 * d.B) d.η).smul_measure (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  have hcomp : Integrable (fun z : LongList => clipTailAt d.D (2 * d.B) z.1)
      (SKSharp.Long.Spine.law d s) :=
    (integrable_map_measure (clipTailAt_measurable d.D (2 * d.B)).aestronglyMeasurable
      measurable_fst.aemeasurable).1 (hcl.mono_measure hmap)
  refine hcomp.mono' (cone_meas d.D d.B).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (actualConeAt_nonneg _ _ _)]
  exact actualConeAt_le_clipTailAt d.D hB z

private theorem cone_mean (d : SKSharp.Long.Row) (hB : 0 < d.B) (s : Bool) :
    ∫ z, actualConeAt d.D d.B z ∂(SKSharp.Long.Spine.law d s) ≤ actualCone d.D d.B d.π := by
  cases s with
  | false => exact le_of_eq rfl
  | true =>
    show ∫ z, actualConeAt d.D d.B z ∂(d.π.map SKSharp.Long.diag) ≤ _
    have hdiag : Measurable SKSharp.Long.diag := measurable_snd.prodMk measurable_snd
    rw [integral_map hdiag.aemeasurable (cone_meas d.D d.B).aestronglyMeasurable]
    have h0 : ∀ z : LongList, actualConeAt d.D d.B (SKSharp.Long.diag z) = 0 :=
      fun z => cone_diag d.D hB z.2
    simp only [h0, integral_zero]
    exact integral_nonneg fun z => actualConeAt_nonneg _ _ _

private theorem thermal_marginal (D : Trial) (hρ : 0 < D.ρ) {η : Measure Level}
    (hη : η ≤ freeMeasure D) {μ : Measure LongList} {g : LongList → Level} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hg : Measurable g) (hμ : μ.map g ≤ c • η) :
    Integrable (fun z => physicalThermalSquare D (g z)) μ ∧
      ∫ z, physicalThermalSquare D (g z) ∂μ ≤ c.toReal * ∫ q, physicalThermalSquare D q ∂η := by
  have hI : Integrable (physicalThermalSquare D) (freeMeasure D) :=
    (physicalTraceDecompositionV3 D hρ).thermalIntegrable
  have hIc : Integrable (physicalThermalSquare D) (c • η) :=
    (hI.mono_measure hη).smul_measure hc
  have hmapI : Integrable (physicalThermalSquare D) (μ.map g) := hIc.mono_measure hμ
  refine ⟨(integrable_map_measure hmapI.aestronglyMeasurable hg.aemeasurable).1 hmapI, ?_⟩
  calc ∫ z, physicalThermalSquare D (g z) ∂μ
      = ∫ q, physicalThermalSquare D q ∂(μ.map g) :=
        (integral_map hg.aemeasurable hmapI.aestronglyMeasurable).symm
    _ ≤ ∫ q, physicalThermalSquare D q ∂(c • η) :=
        integral_mono_measure hμ (Filter.Eventually.of_forall fun q => physT_nonneg D q) hIc
    _ = c.toReal * ∫ q, physicalThermalSquare D q ∂η := by
        rw [integral_smul_measure, smul_eq_mul]

private theorem band_of_data {β T R : ℝ} (hT : 0 < T) (hR : 1 ≤ R)
    (therm : ∀ D : Trial, D.β = β → MomentTrial D → ∀ (i : ℕ) (η : Measure Level),
      η ≤ (freeMeasure D).restrict (cdfBand D i) →
      (∫ q, physicalThermalSquare D q ∂η) ≤
        T * logSize D.N ^ T / (clockMass D.N D.β D.ρ * bandValue D.s i))
    (d : SKSharp.Long.Row) (hdβ : d.β = β) (hdR : d.R = R) (t : ℝ)
    (ht : (16 + (SKSharp.Long.Spine.panels.length : ℝ) + R + 2 * T) *
      logSize d.D.N ^ max R T ≤ t)
    (hd : SKSharp.Long.Spine.Data d) : SKSharp.Long.Spine.Band d t := by
  obtain ⟨hH, hHB, -, hM, hv, -⟩ := hd.pos
  have hB : 0 < d.B := lt_of_lt_of_le hH hHB
  have hηfree : d.η ≤ freeMeasure d.D := d.geo.band.trans Measure.restrict_le_self
  have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure d.η := isFiniteMeasure_of_le _ hηfree
  have hMT : MomentTrial d.D := by
    obtain ⟨-, Δ, hMC, -⟩ := d.geo.comparison
    exact hMC.1
  have hTh : ∫ q, physicalThermalSquare d.D q ∂d.η ≤ T * logSize d.D.N ^ T / (d.M * d.v) :=
    therm d.D (d.hDB.trans hdβ) hMT d.i d.η d.geo.band
  have hρ : 0 < d.D.ρ := d.ht.1
  have hL : 1 ≤ logSize d.D.N := upperLogSize_ge_one _
  have hL0 : 0 ≤ logSize d.D.N := zero_le_one.trans hL
  have hX : 1 ≤ logSize d.D.N ^ max R T := Real.one_le_rpow hL (le_max_of_le_left (by linarith))
  have hYX : logSize d.D.N ^ T ≤ logSize d.D.N ^ max R T :=
    Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)
  have hRX : logSize d.D.N ^ R ≤ logSize d.D.N ^ max R T :=
    Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
  have hY0 : 0 ≤ logSize d.D.N ^ T := Real.rpow_nonneg hL0 _
  have hR0 : 0 ≤ logSize d.D.N ^ R := Real.rpow_nonneg hL0 _
  have hP0 : (0:ℝ) ≤ (SKSharp.Long.Spine.panels.length : ℝ) := Nat.cast_nonneg _
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 16 + (SKSharp.Long.Spine.panels.length : ℝ) + R + 2 * T :=
    ⟨_, rfl⟩
  rw [← hCdef] at ht
  have hC0 : 0 ≤ C := by linarith
  have hC1 : 1 ≤ C := by linarith
  have hCX : C ≤ C * logSize d.D.N ^ max R T := le_mul_of_one_le_right hC0 hX
  have hCX1 : 1 ≤ C * logSize d.D.N ^ max R T := one_le_mul_of_one_le_of_one_le hC1 hX
  have hCXt : C * logSize d.D.N ^ max R T ≤ t ^ 2 := by
    calc C * logSize d.D.N ^ max R T ≤ (C * logSize d.D.N ^ max R T) * (C * logSize d.D.N ^ max R T) :=
          le_mul_of_one_le_right (zero_le_one.trans hCX1) hCX1
      _ ≤ t * t := mul_self_le_mul_self (zero_le_one.trans hCX1) ht
      _ = t ^ 2 := (sq t).symm
  have hkey : 2 * (T * logSize d.D.N ^ T) ≤ t ^ 2 := by
    have h1 : T * logSize d.D.N ^ T ≤ T * logSize d.D.N ^ max R T :=
      mul_le_mul_of_nonneg_left hYX hT.le
    have h2 : 2 * T * logSize d.D.N ^ max R T ≤ C * logSize d.D.N ^ max R T :=
      mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hX)
    linarith
  have hM' : 0 < d.M * d.v := mul_pos hM hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · show d.R * logSize d.D.N ^ d.R ≤ t
    rw [hdR]
    calc R * logSize d.D.N ^ R ≤ C * logSize d.D.N ^ R :=
          mul_le_mul_of_nonneg_right (by linarith) hR0
      _ ≤ C * logSize d.D.N ^ max R T := mul_le_mul_of_nonneg_left hRX hC0
      _ ≤ t := ht
  · intro s
    refine ⟨cone_integrable d hd s, cone_mean d hB s, ?_⟩
    have hb := hd.bounds s
    have hτ : ∀ q : Level, SKSharp.Long.Spine.tau d q ^ 2 = physicalThermalSquare d.D q :=
      fun q => tau_sq d.D q
    intro g hg
    rcases hg with rfl | rfl
    · have hmarg := thermal_marginal d.D hρ hηfree (by norm_num : (2:ℝ≥0∞) ≠ ⊤) measurable_fst
        hb.2.2.2.1
      simp only [hτ]
      refine ⟨hmarg.1, ?_⟩
      have h2 : (2:ℝ≥0∞).toReal = 2 := by norm_num
      calc ∫ z, physicalThermalSquare d.D (Prod.fst z) ∂(SKSharp.Long.Spine.law d s)
          ≤ (2:ℝ≥0∞).toReal * ∫ q, physicalThermalSquare d.D q ∂d.η := hmarg.2
        _ ≤ 2 * (T * logSize d.D.N ^ T / (d.M * d.v)) := by
            rw [h2]; exact mul_le_mul_of_nonneg_left hTh (by norm_num)
        _ = 2 * (T * logSize d.D.N ^ T) / (d.M * d.v) := by ring
        _ ≤ t ^ 2 / (d.M * d.v) := div_le_div_of_nonneg_right hkey hM'.le
    · have hmarg := thermal_marginal d.D hρ hηfree (by norm_num : (1:ℝ≥0∞) ≠ ⊤) measurable_snd
        (by rw [one_smul]; exact hb.2.2.2.2.1)
      simp only [hτ]
      refine ⟨hmarg.1, ?_⟩
      have h1 : (1:ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
      have hTn : 0 ≤ T * logSize d.D.N ^ T := mul_nonneg hT.le hY0
      calc ∫ z, physicalThermalSquare d.D (Prod.snd z) ∂(SKSharp.Long.Spine.law d s)
          ≤ (1:ℝ≥0∞).toReal * ∫ q, physicalThermalSquare d.D q ∂d.η := hmarg.2
        _ ≤ T * logSize d.D.N ^ T / (d.M * d.v) := by
            rw [h1, one_mul]; exact hTh
        _ ≤ t ^ 2 / (d.M * d.v) := div_le_div_of_nonneg_right (by linarith) hM'.le

public theorem SpineBand : SKSharp.Long.Spine.BandStatement := by
  intro _hNorm β hβ K R hR
  obtain ⟨T, hT, therm⟩ := SKSharp.UpperFlank.long_thermal_restricted (β := β) (zero_lt_one.trans hβ)
  have hP0 : (0:ℝ) ≤ (SKSharp.Long.Spine.panels.length : ℝ) := Nat.cast_nonneg _
  refine ⟨16 + (SKSharp.Long.Spine.panels.length : ℝ) + R + 2 * T, max R T, ?_,
    le_max_of_le_left (by linarith), ?_⟩
  · linarith
  · refine Filter.Eventually.of_forall fun n d hdβ _ hdR hdN t ht hd => ?_
    subst hdN
    exact band_of_data hT hR therm d hdβ hdR t ht hd

end SKSharp.Long.Proofs
