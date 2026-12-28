module
public import SX.EarlyLong.Statements.Pairing

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set SKUpper SKSharp
open scoped ENNReal

noncomputable section

private lemma longVersion_smul_iff (D : Trial) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c ≠ ∞)
    (χ : Measure LongList) (f : LongTest) (w : Option (LongList → Level))
    (P : LongList → Path.Point D → ℝ) :
    LongVersion D (c • χ) f w P ↔ LongVersion D χ f w P := by
  unfold LongVersion
  rw [Measure.prod_smul_left, integrable_smul_measure hc0 hc1]
  constructor
  · rintro ⟨hm, hint, hae⟩
    refine ⟨hm, hint, ?_⟩
    have h2 := Measure.ae_smul_measure hae c⁻¹
    rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc1, one_smul] at h2
  · rintro ⟨hm, hint, hae⟩
    exact ⟨hm, hint, Measure.ae_smul_measure hae c⟩

private lemma pairing_smul (D : Trial) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c ≠ ∞)
    (χ : Measure LongList) (f : LongTest) (w : Option (LongList → Level)) (cost : ℝ)
    (h : SKSharp.EL.Pairing D χ f w cost) :
    SKSharp.EL.Pairing D (c • χ) f w (c.toReal * cost) := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  unfold SKSharp.EL.Pairing at h ⊢
  obtain ⟨⟨P, hP⟩, hall⟩ := h
  refine ⟨⟨P, (longVersion_smul_iff D hc0 hc1 χ f w P).2 hP⟩, ?_⟩
  intro Q hQ b l u hl hu
  have hQχ := (longVersion_smul_iff D hc0 hc1 χ f w Q).1 hQ
  obtain ⟨h1, h2, h3⟩ := hall Q hQχ b l u hl hu
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.prod_smul_left]
    exact (integrable_smul_measure hc0 hc1).2 h1
  · exact (integrable_smul_measure hc0 hc1).2 h2
  · rw [integral_smul_measure, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg

public theorem PairingDiagonal : SKSharp.EL.PairingDiagonalStatement := by
  unfold SKSharp.EL.PairingDiagonalStatement SKSharp.EL.DiagonalTestStatement
  intro D i c η hF hdom hmass w hw
  unfold SKSharp.EL.FreshAt at hF
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hdom.trans Measure.restrict_le_self)
  have hδ : Measurable fun q : Level => ((q, q) : LongList) :=
    measurable_id.prodMk measurable_id
  set μ := η.map fun q : Level => ((q, q) : LongList) with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hμuniv : μ univ = η univ := by
    rw [hμ, Measure.map_apply hδ MeasurableSet.univ]
    simp
  have hμreal : μ.real univ = η.real univ := by
    rw [measureReal_def, measureReal_def, hμuniv]
  have hμfst : μ.map Prod.fst = η := by
    rw [hμ, Measure.map_map measurable_fst hδ]
    exact Measure.map_id
  have hμsnd : μ.map Prod.snd = η := by
    rw [hμ, Measure.map_map measurable_snd hδ]
    exact Measure.map_id
  have hμae : ∀ᵐ z ∂μ, z.2 ≤ z.1 := by
    rw [hμ]
    exact (ae_map_iff hδ.aemeasurable (measurableSet_le measurable_snd measurable_fst)).2
      (Filter.Eventually.of_forall fun q => le_refl q)
  have hhalf : ∀ ν : Measure Level, (2⁻¹ : ℝ≥0∞) • ν ≤ ν := by
    intro ν
    rw [Measure.le_iff']
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 one_le_two)
  set χ := (2⁻¹ : ℝ≥0∞) • μ with hχ
  have hμχ : (2 : ℝ≥0∞) • χ = μ := by
    rw [hχ, smul_smul, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_smul]
  have : IsFiniteMeasure χ :=
    ⟨by
      rw [hχ, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 two_ne_zero).lt_top (measure_lt_top μ univ)⟩
  have hχreal : χ.real univ = 2⁻¹ * μ.real univ := by
    rw [measureReal_def, measureReal_def, hχ, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hχmass : χ.real univ ≤ bandValue D.s i := by
    rw [hχreal, hμreal]
    linarith
  have hχfst : χ.map Prod.fst ≤ (freeMeasure D).restrict (cdfBand D i) := by
    rw [hχ, Measure.map_smul _ measurable_fst.aemeasurable, hμfst]
    exact (hhalf η).trans hdom
  have hχsnd : χ.map Prod.snd ≤ (freeMeasure D).restrict (cdfBand D i) := by
    rw [hχ, Measure.map_smul _ measurable_snd.aemeasurable, hμsnd]
    exact (hhalf η).trans hdom
  have hχae : ∀ᵐ z ∂χ, z.2 ≤ z.1 := Measure.ae_smul_measure hμae _
  have hmeas : Measurable (fun u : LongList × ℝ × ℝ =>
      (fun (_ : LongList) (x y : ℝ) => x) u.1 u.2.1 u.2.2) :=
    measurable_fst.comp measurable_snd
  have hlip : ∀ (z : LongList) (x y x' y' : ℝ),
      |(fun (_ : LongList) (x y : ℝ) => x) z x y - (fun (_ : LongList) (x y : ℝ) => x) z x' y'|
        ≤ 1 * (|x - x'| + |y - y'|) := by
    intro z x y x' y'
    show |x - x'| ≤ 1 * (|x - x'| + |y - y'|)
    rw [one_mul]
    linarith [abs_nonneg (y - y')]
  have hP := hF χ hχmass hχfst hχsnd hχae 1 (fun _ x _ => x) zero_le_one hmeas
    (fun _ => rfl) hlip w hw
  have key := pairing_smul D (c := (2 : ℝ≥0∞)) two_ne_zero (by simp : (2 : ℝ≥0∞) ≠ ∞) χ
    (fun _ x _ => x) w _ hP
  rw [hμχ, ENNReal.toReal_ofNat] at key
  exact key

end

end SKSharp.EarlyLong.Proofs
