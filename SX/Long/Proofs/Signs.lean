module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open Filter MeasureTheory ProbabilityTheory Set SKUpper

private lemma scaled_centered (D : Trial) (f : LongTest) (s : LongList → ℝ) (z : LongList) :
    longCenteredTest D (fun z x y => s z * f z x y) z
      = fun ω => s z * longCenteredTest D f z ω := by
  funext ω
  simp only [longCenteredTest, integral_const_mul]
  ring

private lemma scaled_projection (D : Trial) (f : LongTest) (s : LongList → ℝ)
    (w : Option (LongList → Level)) (z : LongList) :
    longProjection D (fun z x y => s z * f z x y) w z
      =ᵐ[Path.law D] fun ω => s z * longProjection D f w z ω := by
  cases w with
  | none =>
    simp only [longProjection]
    exact ae_of_all _ (congrFun (scaled_centered D f s z))
  | some t =>
    simp only [longProjection]
    rw [scaled_centered D f s z]
    have h1 : (fun ω => s z * longCenteredTest D f z ω) = s z • longCenteredTest D f z := by
      funext ω
      rfl
    rw [h1]
    exact condExp_smul (s z) (longCenteredTest D f z) (Path.past D (t z))

private lemma test_scaled {L : ℝ} {f : LongTest} (hf : Test L f) (s : LongList → ℝ)
    (hs : Measurable s) (hsb : ∀ z, |s z| ≤ 1) :
    Test L (fun z x y => s z * f z x y) := by
  refine ⟨hf.pos, ?_, ?_, ?_⟩
  · exact (hs.comp measurable_fst).mul hf.meas
  · intro z
    simp [hf.anchor z]
  · intro z x y x' y'
    show |s z * f z x y - s z * f z x' y'| ≤ L * (|x - x'| + |y - y'|)
    rw [← mul_sub, abs_mul]
    have h1 := hf.lip z x y x' y'
    calc |s z| * |f z x y - f z x' y'| ≤ 1 * |f z x y - f z x' y'| :=
          mul_le_mul_of_nonneg_right (hsb z) (abs_nonneg _)
      _ = |f z x y - f z x' y'| := one_mul _
      _ ≤ L * (|x - x'| + |y - y'|) := h1

private lemma listLaw_restrict {D : Trial} {i : ℕ} {χ : Measure LongList}
    (hχ : ListLaw D i χ) (E : Set LongList) : ListLaw D i (χ.restrict E) := by
  have hfin := hχ.finite
  have hle : χ.restrict E ≤ χ := Measure.restrict_le_self
  have hu : (χ.restrict E) univ ≤ χ univ := Measure.le_iff'.1 hle univ
  have hsmall : (χ.restrict E).real univ ≤ χ.real univ := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top χ univ) hu
  exact ⟨inferInstance, hsmall.trans hχ.small,
    (Measure.map_mono hle measurable_fst).trans hχ.fst,
    (Measure.map_mono hle measurable_snd).trans hχ.snd,
    ae_restrict_of_ae hχ.order⟩

private lemma longVersion_scaled (D : Trial) (χ : Measure LongList) [IsFiniteMeasure χ]
    (f : LongTest) (w : Option (LongList → Level)) (P : LongList → Path.Point D → ℝ)
    (hP : LongVersion D χ f w P) (E : Set LongList) (s : LongList → ℝ)
    (hs : Measurable s) (hsb : ∀ z, |s z| ≤ 1) :
    LongVersion D (χ.restrict E) (fun z x y => s z * f z x y) w (fun z ω => s z * P z ω) := by
  obtain ⟨hPm, hPi, hPae⟩ := hP
  have hmeasU : Measurable (Function.uncurry fun z ω => s z * P z ω) :=
    (hs.comp measurable_fst).mul hPm
  have hμle : (χ.restrict E).prod (Path.law D) ≤ χ.prod (Path.law D) := by
    have h : (χ.restrict E).prod ((Path.law D).restrict univ)
        = (χ.prod (Path.law D)).restrict (E ×ˢ univ) :=
      Measure.prod_restrict E univ
    rw [Measure.restrict_univ] at h
    rw [h]
    exact Measure.restrict_le_self
  have hbound : ∀ p : LongList × Path.Point D, ‖s p.1 * P p.1 p.2‖ ≤ ‖P p.1 p.2‖ := by
    intro p
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hsb p.1)
  refine ⟨hmeasU, ?_, ?_⟩
  · exact Integrable.mono (hPi.mono_measure hμle) hmeasU.aestronglyMeasurable
      (ae_of_all _ hbound)
  · have hae : ∀ᵐ z ∂χ, (fun ω => s z * P z ω)
        =ᵐ[Path.law D] longProjection D (fun z x y => s z * f z x y) w z := by
      filter_upwards [hPae] with z hz
      filter_upwards [hz, scaled_projection D f s w z] with ω hω hω'
      simp only [hω, hω']
    exact ae_restrict_of_ae hae

public theorem Signs : SKSharp.Long.SignsStatement := by
  intro D i _t _hB χ hχ L f hf w _hw P hP s hs hsb E _hE g U
  have := hχ.finite
  exact ⟨listLaw_restrict hχ E, test_scaled hf s hs hsb,
    longVersion_scaled D χ f w P hP E s hs hsb⟩

end SKSharp.Long.Proofs
