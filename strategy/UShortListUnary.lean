module
public import UShortUnaryPin

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def signedPositivePush {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (χ : Measure T) (q : T → X) (w : T → ℝ) : Measure X :=
  (χ.withDensity fun z => ENNReal.ofReal (w z)).map q

theorem signedPositivePush_le {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (χ : Measure T) {q : T → X} (hq : Measurable q) {w : T → ℝ} (hW : ∀ z, w z ≤ 1) :
    signedPositivePush χ q w ≤ χ.map q := by
  apply Measure.map_mono _ hq
  have hDensity : (fun z => ENNReal.ofReal (w z)) ≤ᵐ[χ] (1:T→ℝ≥0∞) :=
    .of_forall fun z => by simpa only [Pi.one_apply,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hW z)
  exact (withDensity_mono hDensity).trans_eq withDensity_one

theorem signedPositivePush_integral {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (χ : Measure T) {q : T → X} (hq : Measurable q) {w : T → ℝ} (hw : Measurable w)
    {f : X → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂signedPositivePush χ q w) = ∫ z,max 0 (w z)*f (q z) ∂χ := by
  unfold signedPositivePush
  rw [integral_map hq.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul,max_comm]

theorem signedPush_read {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (χ : Measure T) [IsFiniteMeasure χ] {q : T → X} (hq : Measurable q)
    {w : T → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ z,w z*f (q z) ∂χ) =
      (∫ x,f x ∂signedPositivePush χ q w)-(∫ x,f x ∂signedPositivePush χ q (-w)) := by
  rw [signedPositivePush_integral χ hq hw hf,signedPositivePush_integral χ hq hw.neg hf]
  have hI (g : T → ℝ) (hg : Measurable g) (hG : ∀ z, |g z| ≤ 1) :
      Integrable (fun z => max 0 (g z)*f (q z)) χ := by
    have hm : Measurable (fun z => max 0 (g z)) := measurable_const.max hg
    apply Integrable.of_bound (hm.mul (hf.comp hq)).aestronglyMeasurable B
    exact .of_forall fun z => by
      change |max 0 (g z)*f (q z)| ≤ B
      rw [abs_mul,abs_of_nonneg (le_max_left _ _)]
      exact (mul_le_mul_of_nonneg_right (max_le zero_le_one ((le_abs_self _).trans (hG z))) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hB (q z))
  have hwneg z : |(-w) z| ≤ 1 := by simpa only [Pi.neg_apply,abs_neg] using hW z
  rw [← integral_sub (hI w hw hW) (hI (-w) hw.neg hwneg)]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change w z * f (q z) = max 0 (w z)*f (q z)-max 0 (-w z)*f (q z)
    rw [← sub_mul]
    congr 1
    by_cases hz : 0 ≤ w z
    · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz),sub_zero]
    · rw [max_eq_left (le_of_not_ge hz),max_eq_right (neg_nonneg.mpr (le_of_not_ge hz)),zero_sub,neg_neg]

theorem signedPush_mass {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (χ : Measure T) [IsFiniteMeasure χ] {q : T → X} (hq : Measurable q)
    {w : T → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1) :
    (signedPositivePush χ q w).real univ+(signedPositivePush χ q (-w)).real univ ≤ χ.real univ := by
  have hpos := signedPositivePush_integral χ hq hw (measurable_const (a:=(1:ℝ)))
  have hneg := signedPositivePush_integral χ hq hw.neg (measurable_const (a:=(1:ℝ)))
  simp only [integral_const,smul_eq_mul,mul_one] at hpos hneg
  rw [hpos,hneg]
  have hI (g : T → ℝ) (hg : Measurable g) (hG : ∀ z, |g z| ≤ 1) :
      Integrable (fun z => max 0 (g z)) χ :=
    Integrable.of_bound (measurable_const.max hg).aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one ((le_abs_self _).trans (hG z)))
  have hwneg z : |(-w) z| ≤ 1 := by simpa only [Pi.neg_apply,abs_neg] using hW z
  rw [← integral_add (hI w hw hW) (hI (-w) hw.neg hwneg)]
  have h := integral_mono ((hI w hw hW).add (hI (-w) hw.neg hwneg)) (integrable_const (1:ℝ)) (by
    intro z
    change max 0 (w z)+max 0 (-w z) ≤ 1
    by_cases hz : 0 ≤ w z
    · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz),add_zero,← abs_of_nonneg hz]
      exact hW z
    · rw [max_eq_left (le_of_not_ge hz),max_eq_right (neg_nonneg.mpr (le_of_not_ge hz)),zero_add,
        ← abs_of_nonpos (le_of_not_ge hz)]
      exact hW z)
  simpa only [integral_const,smul_eq_mul,mul_one,Pi.add_apply] using h

theorem variance_sub_le_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P) [IsFiniteMeasure P] :
    variance (fun z => F z-G z) P ≤ 2*(variance F P+variance G P) := by
  have hI := hF.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hJ := hG.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hI' : Integrable (fun z => (F z-∫ p,F p ∂P)^2) P :=
    (hF.sub (memLp_const _)).integrable_sq
  have hJ' : Integrable (fun z => (G z-∫ p,G p ∂P)^2) P :=
    (hG.sub (memLp_const _)).integrable_sq
  have hIJ : Integrable (fun z => (F z-G z-(∫ p,F p-G p ∂P))^2) P :=
    ((hF.sub hG).sub (memLp_const _)).integrable_sq
  change variance (F-G) P ≤ _
  rw [variance_eq_integral (hF.sub hG).aemeasurable,variance_eq_integral hF.aemeasurable,
    variance_eq_integral hG.aemeasurable,← integral_add hI' hJ',← integral_const_mul]
  apply integral_mono hIJ ((hI'.add hJ').const_mul _)
  intro z
  simp only [Pi.add_apply]
  rw [integral_sub hI hJ]
  nlinarith only [sq_nonneg ((F z-∫ p,F p ∂P)+(G z-∫ p,G p ∂P))]

set_option maxHeartbeats 1400000 in
theorem anchored_planted_list_variance {T : Type*} [MeasurableSpace T]
    (D : Trial) (hD : MomentTrial D) {v : ℝ} (hv : 0 < v)
    (χ : Measure T) [IsFiniteMeasure χ] {q : T → Level} (hq : Measurable q)
    (hqν : χ.map q ≤ freeMeasure D) (hC : ∀ᵐ z ∂χ, v ≤ cdf D (q z))
    {w : T → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1)
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
    variance (fun p => ∫ z,w z*φ (rawPlanted D (q z) p) ∂χ) (physicalLaw D) ≤
      32/(clockMass D.N D.β D.ρ*v)*χ.real univ := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let η := signedPositivePush χ q w
  let ζ := signedPositivePush χ q (-w)
  have hη := signedPositivePush_le χ hq fun z => (le_abs_self _).trans (hW z)
  have hζ := signedPositivePush_le (w:=-w) χ hq fun z => (neg_le_abs _).trans (hW z)
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hη.trans hqν)
  let _ : IsFiniteMeasure ζ := isFiniteMeasure_of_le _ (hζ.trans hqν)
  have hCC : ∀ᵐ u : Level ∂χ.map q, v ≤ cdf D u :=
    (ae_map_iff hq.aemeasurable (measurableSet_le measurable_const
      ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe))).mpr hC
  let F (p : Sample D) := ∫ u,φ (rawPlanted D u p) ∂η
  let G (p : Sample D) := ∫ u,φ (rawPlanted D u p) ∂ζ
  have hφB x : |φ x| ≤ |x| := by simpa only [Real.dist_eq,hφ₀,sub_zero,NNReal.coe_one,one_mul] using hφ.dist_le_mul x 0
  have hF₀ : Measurable (fun u : Level×Sample D => φ (rawPlanted D u.1 u.2)) :=
    hφ.continuous.measurable.comp (rawPlanted_joint D)
  have hLp (σ : Measure Level) [IsFiniteMeasure σ] :
      MemLp (fun p : Sample D => ∫ u,φ (rawPlanted D u p) ∂σ) 2 P :=
    MemLp.of_bound hF₀.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (4*σ.real univ) (.of_forall fun p => norm_integral_le_of_norm_le_const (.of_forall fun u =>
        (hφB _).trans (rawPlanted_bound D _ _)))
  have hEq (p : Sample D) :
      (∫ z,w z*φ (rawPlanted D (q z) p) ∂χ) = F p-G p :=
    signedPush_read χ hq hw hW (hF₀.comp (measurable_id.prodMk measurable_const))
      (fun u => (hφB _).trans (rawPlanted_bound D _ _))
  have hηV : variance F P ≤ 16/(clockMass D.N D.β D.ρ*v)*η.real univ := by
    simpa only [one_mul] using anchored_planted_submeasure_variance D hD hv (hη.trans hqν)
      (hCC.filter_mono (ae_mono hη)) (w:=fun _ => 1) measurable_const (fun _ => by norm_num) hφ hφ₀
  have hζV : variance G P ≤ 16/(clockMass D.N D.β D.ρ*v)*ζ.real univ := by
    simpa only [one_mul] using anchored_planted_submeasure_variance D hD hv (hζ.trans hqν)
      (hCC.filter_mono (ae_mono hζ)) (w:=fun _ => 1) measurable_const (fun _ => by norm_num) hφ hφ₀
  have hMass := signedPush_mass χ hq hw hW
  have hClock := Energy.clockMass_pos D hD.2.2.1
  simp_rw [hEq]
  exact (variance_sub_le_two P (hLp η) (hLp ζ)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hηV hζV) (by norm_num)).trans (by
      rw [← mul_add]
      calc
        _ ≤ 2*(16/(clockMass D.N D.β D.ρ*v)*χ.real univ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hMass (by positivity)) (by norm_num)
        _ = _ := by ring))

end
end SKSharp.UpperFlank
