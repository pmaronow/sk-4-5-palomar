module
public import SX.Short.Statements.OrderedFresh

namespace SKSharp.Short.Proofs

open MeasureTheory Set

private theorem sop_zero_le (x : SKUpper.Level) : (0 : SKUpper.Level) ≤ x := by
  show ((0 : SKUpper.Level) : ℝ) ≤ (x : ℝ)
  simpa using x.2.1

private theorem sop_le_one (x : SKUpper.Level) : x ≤ (1 : SKUpper.Level) := by
  show (x : ℝ) ≤ ((1 : SKUpper.Level) : ℝ)
  simpa using x.2.2

private noncomputable def sopG (F : SKUpper.Level → ℝ) (z : SKUpper.Level × SKUpper.Level)
    (θ : ℝ) : ENNReal :=
  (Set.Ioc (F z.2) (F z.1)).indicator (fun _ => (1 : ENNReal)) θ

private theorem sop_sec_meas (F : SKUpper.Level → ℝ) (hmF : Measurable F) (θ : ℝ) :
    MeasurableSet {z : SKUpper.Level × SKUpper.Level | F z.2 < θ ∧ θ ≤ F z.1} :=
  (measurableSet_lt (hmF.comp measurable_snd) measurable_const).inter
    (measurableSet_le measurable_const (hmF.comp measurable_fst))

private theorem sop_key (χ : Measure (SKUpper.Level × SKUpper.Level)) [IsFiniteMeasure χ]
    (H : ℝ) (hH : 0 ≤ H)
    (hT : ∀ t : SKUpper.Level, χ.real {z | z.2 ≤ t ∧ t ≤ z.1} ≤ H)
    (F : SKUpper.Level → ℝ) (hF : Monotone F) :
    ∫⁻ z, ENNReal.ofReal (F z.1 - F z.2) ∂χ
      ≤ ENNReal.ofReal H * ENNReal.ofReal (F 1 - F 0) := by
  have hmF : Measurable F := hF.measurable

  have hS : MeasurableSet {p : (SKUpper.Level × SKUpper.Level) × ℝ |
      F p.1.2 < p.2 ∧ p.2 ≤ F p.1.1} :=
    (measurableSet_lt (hmF.comp (measurable_snd.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd (hmF.comp (measurable_fst.comp measurable_fst)))
  have hG : Function.uncurry (fun (z : SKUpper.Level × SKUpper.Level) (θ : ℝ) => sopG F z θ)
      = {p : (SKUpper.Level × SKUpper.Level) × ℝ | F p.1.2 < p.2 ∧ p.2 ≤ F p.1.1}.indicator
          (fun _ => (1 : ENNReal)) := by
    funext p
    rcases p with ⟨z, θ⟩
    simp [sopG, Set.indicator_apply, Set.mem_Ioc]

  have hswap : ∫⁻ z, ∫⁻ θ, sopG F z θ ∂volume ∂χ
      = ∫⁻ θ, ∫⁻ z, sopG F z θ ∂χ ∂volume := by
    apply lintegral_lintegral_swap
    rw [hG]
    exact (measurable_const.indicator hS).aemeasurable

  have hslice : ∀ θ : ℝ, ∫⁻ z, sopG F z θ ∂χ
      = χ {z : SKUpper.Level × SKUpper.Level | F z.2 < θ ∧ θ ≤ F z.1} := by
    intro θ
    have hfun : (fun z : SKUpper.Level × SKUpper.Level => sopG F z θ)
        = {z : SKUpper.Level × SKUpper.Level | F z.2 < θ ∧ θ ≤ F z.1}.indicator
            (fun _ => (1 : ENNReal)) := by
      funext z
      simp [sopG, Set.indicator_apply, Set.mem_Ioc]
    rw [hfun, lintegral_indicator_const (sop_sec_meas F hmF θ), one_mul]

  have hbound : ∀ θ : ℝ, χ {z : SKUpper.Level × SKUpper.Level | F z.2 < θ ∧ θ ≤ F z.1}
      ≤ (Set.Ioc (F 0) (F 1)).indicator (fun _ => ENNReal.ofReal H) θ := by
    intro θ
    by_cases hθ : θ ∈ Set.Ioc (F 0) (F 1)
    · rw [Set.indicator_of_mem hθ]
      obtain ⟨hθ0, hθ1⟩ := Set.mem_Ioc.mp hθ
      set V : Set ℝ := Subtype.val '' {x : SKUpper.Level | θ ≤ F x} with hV
      have hne : V.Nonempty := ⟨((1 : SKUpper.Level) : ℝ), (1 : SKUpper.Level), hθ1, rfl⟩
      have hbdd : BddBelow V := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.2.1⟩
      have hs0 : 0 ≤ sInf V := le_csInf hne (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)
      have hs1 : sInf V ≤ 1 :=
        (csInf_le hbdd ⟨(1 : SKUpper.Level), hθ1, rfl⟩).trans (1 : SKUpper.Level).2.2
      obtain ⟨t, ht⟩ : ∃ t : SKUpper.Level, (t : ℝ) = sInf V := ⟨⟨sInf V, hs0, hs1⟩, rfl⟩
      have hsub : {z : SKUpper.Level × SKUpper.Level | F z.2 < θ ∧ θ ≤ F z.1}
          ⊆ {z : SKUpper.Level × SKUpper.Level | z.2 ≤ t ∧ t ≤ z.1} := by
        rintro z ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · refine Subtype.coe_le_coe.mp ?_
          rw [ht]
          by_contra hc
          obtain ⟨v, ⟨u, hu, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne (not_le.mp hc)
          have hu' : u ≤ z.2 := Subtype.coe_le_coe.mp (le_of_lt hv)
          have hu2 : θ ≤ F u := hu
          have := hF hu'
          linarith
        · refine Subtype.coe_le_coe.mp ?_
          rw [ht]
          exact csInf_le hbdd ⟨z.1, h2, rfl⟩
      exact (measure_mono hsub).trans
        ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top χ _) hH).2 (hT t))
    · simp only [Set.indicator_apply, hθ, ↓reduceIte]
      have hempty : {z : SKUpper.Level × SKUpper.Level | F z.2 < θ ∧ θ ≤ F z.1} = ∅ := by
        ext z
        constructor
        · rintro ⟨h1, h2⟩
          exfalso
          apply hθ
          rw [Set.mem_Ioc]
          constructor
          · by_contra hc
            linarith [hF (sop_zero_le z.2), not_lt.mp hc]
          · by_contra hc
            linarith [hF (sop_le_one z.1), not_le.mp hc]
        · intro h
          simp at h
      rw [hempty]
      simp

  calc ∫⁻ z, ENNReal.ofReal (F z.1 - F z.2) ∂χ
      = ∫⁻ z, ∫⁻ θ, sopG F z θ ∂volume ∂χ := by
        apply lintegral_congr
        intro z
        simp only [sopG]
        rw [lintegral_indicator_const measurableSet_Ioc, one_mul, Real.volume_Ioc]
    _ = ∫⁻ θ, ∫⁻ z, sopG F z θ ∂χ ∂volume := hswap
    _ = ∫⁻ θ, χ {z : SKUpper.Level × SKUpper.Level | F z.2 < θ ∧ θ ≤ F z.1} ∂volume :=
        lintegral_congr fun θ => hslice θ
    _ ≤ ∫⁻ θ, (Set.Ioc (F 0) (F 1)).indicator (fun _ => ENNReal.ofReal H) θ ∂volume :=
        lintegral_mono hbound
    _ = ENNReal.ofReal H * volume (Set.Ioc (F 0) (F 1)) :=
        lintegral_indicator_const measurableSet_Ioc _
    _ = ENNReal.ofReal H * ENNReal.ofReal (F 1 - F 0) := by
        rw [Real.volume_Ioc]

public theorem ShortOrderedStieltjes : SKSharp.ShortOrderedStieltjesStatement := by
  intro χ _ H hH hae hT F hF
  have hmF : Measurable F := hF.measurable
  have hmeas : Measurable (fun z : SKUpper.Level × SKUpper.Level => F z.1 - F z.2) :=
    (hmF.comp measurable_fst).sub (hmF.comp measurable_snd)
  have hbd : ∀ z : SKUpper.Level × SKUpper.Level, ‖F z.1 - F z.2‖ ≤ F 1 - F 0 := by
    intro z
    rw [Real.norm_eq_abs, abs_le]
    have a1 := hF (sop_zero_le z.1)
    have a2 := hF (sop_le_one z.1)
    have a3 := hF (sop_zero_le z.2)
    have a4 := hF (sop_le_one z.2)
    constructor <;> linarith
  have hint : Integrable (fun z : SKUpper.Level × SKUpper.Level => F z.1 - F z.2) χ :=
    Integrable.of_bound hmeas.aestronglyMeasurable (F 1 - F 0) (ae_of_all χ hbd)
  have hnn : 0 ≤ᵐ[χ] (fun z : SKUpper.Level × SKUpper.Level => F z.1 - F z.2) :=
    hae.mono fun z hz => sub_nonneg.mpr (hF hz)
  have hint_eq : ∫ z, (F z.1 - F z.2) ∂χ
      = (∫⁻ z, ENNReal.ofReal (F z.1 - F z.2) ∂χ).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable
  have hF01 : 0 ≤ F 1 - F 0 := sub_nonneg.mpr (hF (sop_zero_le 1))
  have hkey := sop_key χ H hH hT F hF
  have hkey' : ∫⁻ z, ENNReal.ofReal (F z.1 - F z.2) ∂χ
      ≤ ENNReal.ofReal (H * (F 1 - F 0)) := by
    rw [ENNReal.ofReal_mul hH]
    exact hkey
  refine ⟨hint, ?_⟩
  rw [hint_eq]
  calc (∫⁻ z, ENNReal.ofReal (F z.1 - F z.2) ∂χ).toReal
      ≤ (ENNReal.ofReal (H * (F 1 - F 0))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hkey'
    _ = H * (F 1 - F 0) := ENNReal.toReal_ofReal (mul_nonneg hH hF01)

end SKSharp.Short.Proofs
