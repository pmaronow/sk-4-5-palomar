module
public import SKUpper.Statements.I.ObservedPastIdentificationParts

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace SKUpper

private theorem oipi_state_measurable (D : Trial) (q : Level) (a : ℝ≥0)
    (ha : a ≤ (q : ℝ).toNNReal) :
    Measurable[observedPast D q]
      (fun z : Sample D => QuantitativePaper.vectorMeasureState D.profile.val D.β
        (oldTime D) (oldTimeBound D) a z.1) := by
  have hq1 : (q : ℝ).toNNReal ≤ 1 := by
    simpa using Real.toNNReal_le_toNNReal q.property.2
  have ha1 : a ≤ 1 := ha.trans hq1
  have hpa : (0 : ℝ) ≤ (a : ℝ) := a.coe_nonneg
  have hpa1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  let p : Level := ⟨(a : ℝ), ⟨hpa, hpa1⟩⟩
  have hpq' : (a : ℝ) ≤ (q : ℝ) := by
    have h2 : (a : ℝ) ≤ (((q : ℝ).toNNReal : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr ha
    rwa [Real.coe_toNNReal _ q.property.1] at h2
  have hpq : p ≤ q := hpq'
  have hpa_eq : (p : ℝ).toNNReal = a := by
    show (a : ℝ).toNNReal = a
    exact Real.toNNReal_coe
  have hle : MeasurableSpace.comap (fun z : Sample D =>
      QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) a z.1)
      inferInstance ≤ observedPast D q := by
    have h1 : MeasurableSpace.comap (fun z : Sample D =>
        QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
          (p : ℝ).toNNReal z.1) inferInstance ≤
        ⨆ r : {r : Level // r ≤ q}, MeasurableSpace.comap (fun z : Sample D =>
          QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
            (r.val : ℝ).toNNReal z.1) inferInstance :=
      le_iSup (fun r : {r : Level // r ≤ q} => MeasurableSpace.comap (fun z : Sample D =>
          QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
            (r.val : ℝ).toNNReal z.1) inferInstance) ⟨p, hpq⟩
    rw [hpa_eq] at h1
    unfold observedPast
    exact le_sup_of_le_right h1
  exact measurable_iff_comap_le.mpr hle

private theorem oipi_old_measurable (D : Trial) (q : Level) :
    Measurable[observedPast D q] (fun z : Sample D => z.1.1) :=
  measurable_iff_comap_le.mpr (by unfold observedPast; exact le_sup_left)

private theorem oipi_brownian_identity (D : Trial) (hρ : 0 < D.ρ) (r : ℝ≥0) (hr : r ≤ 1)
    (z : Sample D) :
    QuantitativePaper.disorderVectorBrownian r z.1 =
      (Real.sqrt (fieldSpeed D.β D.ρ))⁻¹ •
        (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) r z.1 -
          ∫ s in (0 : ℝ)..(r : ℝ),
            QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
              s.toNNReal z.1.1
              (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
                s.toNNReal z.1)) := by
  have hEq := QuantitativePaper.vectorMeasureState_equation (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) r hr z.1
  have hI : (∫ s in (0 : ℝ)..(r : ℝ),
      ((1 - oldTime D) * D.β ^ 2 * Paper.parisiCDF D.profile.val s) •
        QuantitativePaper.vectorMeasureGradient D.profile.val D.β (oldTime D)
          (projIcc (0 : ℝ) 1 zero_le_one s) z.1.1
          (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
            s.toNNReal z.1)) =
      ∫ s in (0 : ℝ)..(r : ℝ),
        QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
          s.toNNReal z.1.1
          (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
            s.toNNReal z.1) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le r.coe_nonneg] at hs
    have hs0 : 0 ≤ s := hs.1
    simp only [QuantitativePaper.vectorMeasureDrift, Real.coe_toNNReal s hs0]
  have hc : (1 - oldTime D) * D.β ^ 2 = fieldSpeed D.β D.ρ := by
    unfold oldTime fieldSpeed
    ring
  have hpos : 0 < fieldSpeed D.β D.ρ := by
    unfold fieldSpeed
    exact mul_pos (pow_pos D.positiveBeta 2) hρ
  have hne : Real.sqrt (fieldSpeed D.β D.ρ) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [hI, hc] at hEq
  rw [hEq, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hne, one_smul]

set_option maxHeartbeats 1000000 in

private theorem oipi_brownian_measurable (D : Trial) (hρ : 0 < D.ρ) (q : Level) (j : ℝ≥0)
    (hj : j ≤ (q : ℝ).toNNReal) :
    Measurable[observedPast D q]
      (fun z : Sample D => QuantitativePaper.disorderVectorBrownian j z.1) := by
  have hq1 : (q : ℝ).toNNReal ≤ 1 := by
    simpa using Real.toNNReal_le_toNNReal q.property.2
  have hj1 : j ≤ 1 := hj.trans hq1
  letI : MeasurableSpace (Sample D) := observedPast D q
  have hz1 : Measurable (fun z : Sample D => z.1.1) := oipi_old_measurable D q
  have hstate : Measurable (fun z : Sample D =>
      QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) j z.1) :=
    oipi_state_measurable D q j hj
  let S : ℝ → Sample D → QuantitativePaper.Field D.N := fun s z =>
    QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (min s.toNNReal (q : ℝ).toNNReal) z.1
  have hScont : ∀ z : Sample D, Continuous (fun s : ℝ => S s z) := by
    intro z
    exact (QuantitativePaper.continuous_vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) z.1).comp (continuous_real_toNNReal.min continuous_const)
  have hSmeas : ∀ s : ℝ, Measurable (S s) := fun s =>
    oipi_state_measurable D q _ (min_le_right _ _)
  have hSjoint : Measurable (Function.uncurry S) :=
    measurable_uncurry_of_continuous_of_measurable hScont hSmeas
  have hharg : Measurable (fun p : ℝ × Sample D =>
      (p.1.toNNReal, (p.2.1.1, S p.1 p.2))) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk
      ((hz1.comp measurable_snd).prodMk hSjoint)
  have hG : Measurable (fun p : ℝ × Sample D =>
      QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
        p.1.toNNReal p.2.1.1 (S p.1 p.2)) :=
    (QuantitativePaper.vectorMeasureDriftData D.profile.val D.β (oldTime D)
      (oldTimeBound D)).measurable.comp hharg
  have hInt := hG.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Set.Ioc (0 : ℝ) (j : ℝ)))
  have hJpt : ∀ z : Sample D,
      (∫ s in (0 : ℝ)..(j : ℝ),
        QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
          s.toNNReal z.1.1
          (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
            s.toNNReal z.1)) =
      ∫ s in Set.Ioc (0 : ℝ) (j : ℝ),
        QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
          s.toNNReal z.1.1 (S s z) := by
    intro z
    rw [intervalIntegral.integral_of_le j.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have h1 : s.toNNReal ≤ j := by
      have h2 := Real.toNNReal_le_toNNReal hs.2
      rwa [Real.toNNReal_coe] at h2
    simp only [S, min_eq_left (h1.trans hj)]
  have hJmeas : Measurable (fun z : Sample D =>
      ∫ s in (0 : ℝ)..(j : ℝ),
        QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
          s.toNNReal z.1.1
          (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
            s.toNNReal z.1)) := by
    simp only [hJpt]
    exact hInt.measurable
  have hid : (fun z : Sample D => QuantitativePaper.disorderVectorBrownian j z.1) =
      fun z : Sample D =>
        (Real.sqrt (fieldSpeed D.β D.ρ))⁻¹ •
          (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) j
              z.1 -
            ∫ s in (0 : ℝ)..(j : ℝ),
              QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D)
                (oldTimeBound D) s.toNNReal z.1.1
                (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D)
                  (oldTimeBound D) s.toNNReal z.1)) :=
    funext fun z => oipi_brownian_identity D hρ j hj1 z
  rw [hid]
  exact (hstate.sub hJmeas).const_smul ((Real.sqrt (fieldSpeed D.β D.ρ))⁻¹)

public theorem observedPastIdentificationObservationInversion_of_deps :
    ObservedPastIdentificationObservationInversionStatement := by
  intro D hρ q
  have hq1 : (q : ℝ).toNNReal ≤ 1 := by
    simpa using Real.toNNReal_le_toNNReal q.property.2
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · unfold observedPast brownianPast QuantitativePaper.vectorSpinPast
    apply sup_le
    · exact measurable_iff_comap_le.mp
        ((QuantitativePaper.stronglyMeasurable_initialVectorDisorder (n := D.N)
          (q : ℝ).toNNReal).measurable.comp (comap_measurable (fun z : Sample D => z.1)))
    · apply iSup_le
      intro r
      have hrle : (r.1 : ℝ).toNNReal ≤ (q : ℝ).toNNReal :=
        Real.toNNReal_le_toNNReal r.2
      have hstate : Measurable[QuantitativePaper.vectorBrownianFiltration D.N
          (q : ℝ).toNNReal] (fun z : QuantitativePaper.VectorDisorderBrownianSample D.N =>
            QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
              (r.1 : ℝ).toNNReal z) :=
        ((QuantitativePaper.stronglyAdapted_vectorMeasureState (n := D.N) D.profile.val D.β
          (oldTime D) (oldTimeBound D) (r.1 : ℝ).toNNReal).measurable).mono
          ((QuantitativePaper.vectorBrownianFiltration D.N).mono hrle) le_rfl
      exact measurable_iff_comap_le.mp (hstate.comp (comap_measurable (fun z : Sample D => z.1)))
  · unfold observedPast brownianPast QuantitativePaper.vectorSpinPast
    have hF : ∀ Q' : ℝ≥0, (QuantitativePaper.vectorBrownianFiltration D.N) Q' =
        ⨆ j ≤ Q', MeasurableSpace.comap (QuantitativePaper.vectorBrownianRecord (n := D.N) j)
          inferInstance := fun _ => rfl
    rw [hF]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun j => iSup_le fun hj => ?_
    have hrec : Measurable[observedPast D q]
        (fun z : Sample D => QuantitativePaper.vectorBrownianRecord (n := D.N) j z.1) :=
      (oipi_old_measurable D q).prodMk (oipi_brownian_measurable D hρ q j hj)
    exact measurable_iff_comap_le.mp hrec
  · intro z
    have h := oipi_brownian_identity D hρ (q : ℝ).toNNReal hq1 z
    have hcoe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ q.property.1
    rw [hcoe] at h
    unfold canonicalObservedState
    exact h

end SKUpper
