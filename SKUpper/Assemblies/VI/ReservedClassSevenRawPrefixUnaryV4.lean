module
public import SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixNormV4
public import SKUpper.Assemblies.VI.ReservedClassSevenTinyPriceV4
import all SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3
import all SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixNormV4

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped BigOperators ENNReal Classical
namespace SKUpper

private theorem reservedPrefixSignedWeight_pushV4 {S T : Type*} [mS : MeasurableSpace S] [mT : MeasurableSpace T]
    (μ : Measure S) [IsFiniteMeasure μ] {φ : S → T} (hφ : Measurable φ)
    {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) :
    ∃ g : T → ℝ, Measurable g ∧ (∀ y, |g y| ≤ B) ∧
      ∀ u : T → ℝ, Measurable u → (∀ y, |u y| ≤ 1) →
        (∫ x, f x * u (φ x) ∂μ) = ∫ y, g y * u y ∂μ.map φ := by
  let m := MeasurableSpace.comap φ mT
  have hm : m ≤ mS := hφ.comap_le
  have hfInt : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hCE : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  obtain ⟨g₀, hg₀, heq⟩ := hCE.exists_eq_measurable_comp
  let g := fun y => clip B (g₀ y)
  have hg : Measurable g := measurable_const.max (measurable_const.min hg₀.measurable)
  have hLo := condExp_mono (m := m) (integrable_const (-B)) hfInt
    (Eventually.of_forall fun x => (abs_le.mp (hb x)).1)
  have hHi := condExp_mono (m := m) hfInt (integrable_const B)
    (Eventually.of_forall fun x => (abs_le.mp (hb x)).2)
  rw [condExp_const hm] at hLo hHi
  have hcongr : μ[f | m] =ᵐ[μ] g ∘ φ := by
    filter_upwards [hLo, hHi] with x hlo hhi
    change -B ≤ μ[f | m] x at hlo
    change μ[f | m] x ≤ B at hhi
    rw [show (g ∘ φ) x = clip B (μ[f | m] x) from congrArg (clip B)
      (congrFun heq x).symm]
    rw [clip, min_eq_right hhi, max_eq_right hlo]
  refine ⟨g, hg, fun _ => clip_abs_le hB _, ?_⟩
  intro u hu hbu
  have huMeas : Measurable[m] (u ∘ φ) := hu.comp (Measurable.of_comap_le le_rfl)
  have hpull := condExp_stronglyMeasurable_mul_of_bound (μ := μ)
    hm huMeas.stronglyMeasurable hfInt 1
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hbu (φ x))
  calc
    _ = ∫ x, μ[(u ∘ φ) * f | m] x ∂μ := by
      rw [integral_condExp hm]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    _ = ∫ x, g (φ x) * u (φ x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hpull, hcongr] with x hx hy
      simpa only [Pi.mul_apply, Function.comp_apply, hy, mul_comm] using hx
    _ = _ := (integral_map hφ.aemeasurable (hg.mul hu).aestronglyMeasurable).symm

private theorem reservedPrefixRankBand_mapV4 (D : Trial) (band : ℕ) :
    ((freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)).map (freeQuantile D) =
      (freeMeasure D).restrict (cdfBand D band) := by
  have hφ : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  let v := signedBand D band
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  have hb : MeasurableSet (cdfBand D band) :=
    (MeasurableSet.const (v ≤ 1)).inter ((measurableSet_le measurable_const h).inter
      ((measurableSet_lt h measurable_const).union
        ((MeasurableSet.const (1 < 2 * v)).inter (measurableSet_eq_fun h measurable_const))))
  rw [← Measure.restrict_map hφ hb, show (freeRanks D.s).map (freeQuantile D) = freeMeasure D from
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s]

section

attribute [local irreducible] freeQuantile centeredSelf

set_option maxHeartbeats 450000 in
private theorem reservedPrefixRankFiber_pairingV4 {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q]
    {sample : Ω → Sample D} (hs : Measurable sample)
    {Z : Ω → ℝ} (hZ : Measurable Z) (hiZ : Integrable Z Q)
    (band : ℕ) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ w, |f w| ≤ B) (hB : 0 ≤ B) :
    let ν := (freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)
    ∃ g : Level → ℝ, Measurable g ∧ (∀ q, |g q| ≤ B) ∧
      (∫ w, f w * (∫ x, Z x * centeredSelf D (freeQuantile D w) (sample x) ∂Q) ∂ν) =
        ∫ x, (∫ q, g q * centeredSelf D q (sample x) ∂(freeMeasure D).restrict (cdfBand D band)) *
          Z x ∂Q := by
  intro ν
  let _ : IsFiniteMeasure (freeRanks D.s) :=
    ⟨by rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hφ : Measurable (freeQuantile D) := by
    unfold freeQuantile
    exact QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  obtain ⟨g, hg, hgb, hpush⟩ := reservedPrefixSignedWeight_pushV4 ν hφ hf hB hb
  refine ⟨g, hg, hgb, ?_⟩
  let H : ℝ → Ω → ℝ := fun w x => centeredSelf D (freeQuantile D w) (sample x)
  have hH : Measurable (Function.uncurry H) := (centeredSelf_joint_measurable D).comp
    ((hφ.comp measurable_fst).prodMk (hs.comp measurable_snd))
  have hHb (w : ℝ) (x : Ω) : |H w x| ≤ 1 :=
    centeredSelf_abs_le_one D (freeQuantile D w) (sample x)
  have hprod : Integrable (fun wx : ℝ × Ω => f wx.1 * (Z wx.2 * H wx.1 wx.2)) (ν.prod Q) := by
    have hi : Integrable (fun wx : ℝ × Ω => B * |Z wx.2|) (ν.prod Q) :=
      (integrable_const (μ := ν) B).mul_prod hiZ.abs
    refine hi.mono' (((hf.comp measurable_fst).mul ((hZ.comp measurable_snd).mul hH)).aestronglyMeasurable)
      (Eventually.of_forall fun wx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hbound : |Z wx.2| * |H wx.1 wx.2| ≤ |Z wx.2| :=
      (mul_le_mul_of_nonneg_left (hHb wx.1 wx.2) (abs_nonneg _)).trans_eq (mul_one _)
    exact mul_le_mul (hb wx.1) hbound (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  calc
    _ = ∫ w, ∫ x, f w * (Z x * H w x) ∂Q ∂ν := by
      exact integral_congr_ae (Eventually.of_forall fun w =>
        (integral_const_mul (μ := Q) (f w) (fun x => Z x * H w x)).symm)
    _ = ∫ x, ∫ w, f w * (Z x * H w x) ∂ν ∂Q := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hmeas : Measurable (fun q => centeredSelf D q (sample x)) :=
        (centeredSelf_joint_measurable D).comp (measurable_id.prodMk measurable_const)
      have heq : (∫ w, f w * H w x ∂ν) =
          ∫ q, g q * centeredSelf D q (sample x) ∂(freeMeasure D).restrict (cdfBand D band) :=
        (hpush _ hmeas (fun q => centeredSelf_abs_le_one D q (sample x))).trans
          (congrArg (fun η => ∫ q, g q * centeredSelf D q (sample x) ∂η) (reservedPrefixRankBand_mapV4 D band))
      calc
        _ = ∫ w, (f w * H w x) * Z x ∂ν := by
          apply integral_congr_ae
          exact Eventually.of_forall fun w => by ring
        _ = _ := (integral_mul_const (μ := ν) (Z x) (fun w => f w * H w x)).trans
          (congrArg (· * Z x) heq)

end

theorem reservedRawPrefixBandedUnary_leV4 (pin : UnaryPinStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : SectionFive D K tag) :
    ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (sample : Ω → Sample D),
      Measurable sample → (Q : Measure Ω).map sample = physicalLaw D →
      ∀ (band : ℕ) (Z : Ω → ℝ) (f : ℝ → ℝ) (B : ℝ),
        MemLp Z 2 (Q : Measure Ω) → Measurable Z → Measurable f → 0 ≤ B →
        (∀ w, |f w| ≤ B) → ∀ (N : ℝ), reservedObservationL2V4 (Q : Measure Ω) Z ≤ N →
        let ν := (freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)
        |∫ w, f w * (∫ x, Z x * centeredSelf D (freeQuantile D w) (sample x) ∂(Q : Measure Ω)) ∂ν| ≤
          Real.sqrt 2 * A * logSize D.N ^ k * B / Real.sqrt (signedMass D) * N := by
  obtain ⟨A,k,hA,hk,hPin⟩ := reservedRawFiber_unaryPriceV2 pin hD
  refine ⟨A,k,hA,hk,?_⟩
  intro Ω _ Q sample hs hlaw band Z f B hLp hZ hf hB hbound N hN ν
  obtain ⟨g,hg,hgb,hweight⟩ :=
    reservedPrefixRankFiber_pairingV4 (D := D) (Q := (Q : Measure Ω)) hs hZ
      (hLp.integrable (by norm_num)) band hf hbound hB
  have hlog : 0 ≤ logSize D.N := by
    unfold logSize
    have hn := Nat.cast_nonneg (α := ℝ) D.N
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith)]
  rw [hweight]
  exact (hPin Ω Q sample hs hlaw band Z g B hLp hg hgb).trans
    (mul_le_mul_of_nonneg_left hN (by positivity))

theorem reservedRawPrefixBandedProjectedUnary_leV4 (pin : UnaryPinStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : SectionFive D K tag) :
    ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (sample : Ω → Sample D),
      Measurable sample → (Q : Measure Ω).map sample = physicalLaw D →
      ∀ (band : ℕ) (Z : Ω → ℝ) (past : {F : MeasurableSpace Ω // F ≤ m}),
      ∀ (f : ℝ → ℝ) (B : ℝ), MemLp Z 2 (Q : Measure Ω) → Measurable f → 0 ≤ B →
        (∀ w, |f w| ≤ B) → ∀ (N : ℝ), reservedObservationL2V4 (Q : Measure Ω) Z ≤ N →
        let ν := (freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)
        |∫ w, f w * (∫ x, (Q : Measure Ω)[Z | past.val] x *
          centeredSelf D (freeQuantile D w) (sample x) ∂(Q : Measure Ω)) ∂ν| ≤
          Real.sqrt 2 * A * logSize D.N ^ k * B / Real.sqrt (signedMass D) * N := by
  obtain ⟨A,k,hA,hk,hPin⟩ := reservedRawPrefixBandedUnary_leV4 pin hD
  refine ⟨A,k,hA,hk,?_⟩
  intro Ω _ Q sample hs hlaw band Z past f B hLp hf hB hbound N hN ν
  let μ := (Q : Measure Ω)
  let W := μ[Z | past.val]
  have hW : MemLp W 2 μ := hLp.condExp (by norm_num)
  have hMeas : Measurable W :=
    ((stronglyMeasurable_condExp (μ := μ) (f := Z) (m := past.val)).mono past.property).measurable
  have hContract : reservedObservationL2V4 μ W ≤ reservedObservationL2V4 μ Z := by
    rw [observationL2_eq_lpNormV4 hW.aestronglyMeasurable,
      observationL2_eq_lpNormV4 hLp.aestronglyMeasurable]
    exact hLp.lpNorm_condExp_le_lpNorm (by norm_num)
  exact hPin Ω Q sample hs hlaw band W f B hW hMeas hf hB hbound N (hContract.trans hN)

end SKUpper
