module

public import SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixUnaryV4
import all SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixUnaryV4
import all SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
namespace SKUpper

def ReservedRawPrefixRankOperatorOnV4 (D : Trial) (A k : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (sample : Ω → Sample D),
    Measurable sample → (Q : Measure Ω).map sample = physicalLaw D →
    ∀ (band : ℕ) (Z : Ω → ℝ) (f : ℝ → ℝ) (B : ℝ),
      MemLp Z 2 (Q : Measure Ω) → Measurable Z → Measurable f → 0 ≤ B →
      (∀ w, |f w| ≤ B) → ∀ (N : ℝ), reservedObservationL2V4 (Q : Measure Ω) Z ≤ N →
      let ν := (freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)
      |∫ w, f w * (∫ x, Z x * centeredSelf D (freeQuantile D w) (sample x) ∂(Q : Measure Ω)) ∂ν| ≤
        Real.sqrt 2 * A * logSize D.N ^ k * B / Real.sqrt (signedMass D) * N

theorem reservedRawPrefixUniformRankOperatorV4_of_pin (pin : UnaryPinStatement) :
    ∀ β : ℝ, 1 < β →
      ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
        ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β → SectionFive D K tag →
          ReservedRawPrefixRankOperatorOnV4 D A k := by
  intro β hβ
  obtain ⟨A,k,hA,hk,hpin⟩ := pin β hβ
  refine ⟨A,k,hA,hk,?_⟩
  intro D K tag hβD hD Ω _ Q sample hs hmap i Z f B hLp hZ hf hB hbound N hN ranks
  obtain ⟨g,hg,hgb,hweight⟩ :=
    reservedPrefixRankFiber_pairingV4 (D := D) (Q := (Q : Measure Ω)) hs hZ
      (hLp.integrable (by norm_num)) i hf hbound hB
  let ν := (freeMeasure D).restrict (cdfBand D i)
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hb := (abs_nonneg (g 0)).trans (hgb 0)
  have hgLp : MemLp g 2 ν := MemLp.of_bound hg.aestronglyMeasurable B
    (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hgb q)
  have hp := ((hpin D K tag hβD hD.2.1 hD).2.2.2 i g hgLp).2.2 B hb
    (Eventually.of_forall hgb)
  let Pay : Level × Sample D → ℝ := fun z => g z.1 * centeredSelf D z.1 z.2
  have hPay : Measurable Pay := (hg.comp measurable_fst).mul (centeredSelf_joint_measurable D)
  let H : Sample D → ℝ := fun x => ∫ q, Pay (q,x) ∂ν
  have hH : Measurable H := hPay.stronglyMeasurable.integral_prod_left'.measurable
  have hHbound (x : Sample D) : ‖H x‖ ≤ B * ν.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun q => by
      simp only [Pay, Real.norm_eq_abs, abs_mul]
      simpa only [mul_one] using mul_le_mul (hgb q) (centeredSelf_abs_le_one D q x)
        (abs_nonneg _) hb)
  have hcomp : MemLp (fun x => H (sample x)) 2 (Q : Measure Ω) :=
    MemLp.of_bound (hH.comp hs).aestronglyMeasurable (B * ν.real univ)
      (Eventually.of_forall fun x => hHbound (sample x))
  have hsq : (∫ x, H (sample x) ^ 2 ∂(Q : Measure Ω)) = ∫ x, H x ^ 2 ∂physicalLaw D := by
    rw [← hmap, integral_map hs.aemeasurable (hH.pow_const 2).aestronglyMeasurable]
  have hc : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hh' : MemLp (fun x => |H (sample x)|) (ENNReal.ofReal 2) (Q : Measure Ω) := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hcomp.norm
  have hz' : MemLp (fun x => |Z x|) (ENNReal.ofReal 2) (Q : Measure Ω) := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hLp.norm
  have hCauchy := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _) hh' hz'
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, hsq] at hCauchy
  rw [hweight]
  change |∫ x, H (sample x) * Z x ∂(Q : Measure Ω)| ≤ _
  calc
    _ ≤ ∫ x, |H (sample x) * Z x| ∂(Q : Measure Ω) := abs_integral_le_integral_abs
    _ ≤ Real.sqrt (∫ x, H x ^ 2 ∂physicalLaw D) * Real.sqrt (∫ x, Z x ^ 2 ∂(Q : Measure Ω)) := by
      simpa only [abs_mul] using hCauchy
    _ ≤ _ := by
      have hlog : 0 ≤ logSize D.N := by
        unfold logSize
        have hn := Nat.cast_nonneg (α := ℝ) D.N
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith)]
      exact (mul_le_mul_of_nonneg_right hp.1 (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hN (by positivity))

end SKUpper
