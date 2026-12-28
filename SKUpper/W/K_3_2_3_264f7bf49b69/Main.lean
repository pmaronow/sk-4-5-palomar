module
public import SKUpper.Statements.I.QuantileTangent
public import SKUpper.Statements.I.PenalizedAttainmentContactParts
public import QuantitativeFollowup.FollowupVariationalSourceFacts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

private theorem ae_eq_of_monotone_map_eq (a b : ℝ)
    (f g : ℝ → Paper.Overlap)
    (hf : MonotoneOn (fun x => (f x : ℝ)) (Ioo a b))
    (hg : MonotoneOn (fun x => (g x : ℝ)) (Ioo a b))
    (hmf : Measurable f) (hmg : Measurable g)
    (hmap : (volume.restrict (Ioo a b)).map f =
      (volume.restrict (Ioo a b)).map g) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), f x = g x := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Ioo]
  have hcuts : ∀ r : ℚ, ∀ᵐ x ∂μ, ((f x : Paper.Overlap) : ℝ) ≤ r ↔
      ((g x : Paper.Overlap) : ℝ) ≤ r := by
    intro r
    let S : Set Paper.Overlap := {q | (q : ℝ) ≤ r}
    have hS : MeasurableSet S := by
      exact measurable_subtype_coe measurableSet_Iic
    have hmaps := congrArg (fun ν : Measure Paper.Overlap => ν S) hmap
    have hmass : μ (f ⁻¹' S) = μ (g ⁻¹' S) := by
      simpa only [Measure.map_apply hmf hS, Measure.map_apply hmg hS] using hmaps
    let A : Set ℝ := Ioo a b ∩ f ⁻¹' S
    let B : Set ℝ := Ioo a b ∩ g ⁻¹' S
    have hAmeas : MeasurableSet A := measurableSet_Ioo.inter (hmf hS)
    have hBmeas : MeasurableSet B := measurableSet_Ioo.inter (hmg hS)
    have hAset : A ∩ Ioo a b = A := by
      ext x
      change (x ∈ A ∧ x ∈ Ioo a b) ↔ x ∈ A
      constructor
      · exact And.left
      · intro hx
        exact ⟨hx, hx.1⟩
    have hBset : B ∩ Ioo a b = B := by
      ext x
      change (x ∈ B ∧ x ∈ Ioo a b) ↔ x ∈ B
      constructor
      · exact And.left
      · intro hx
        exact ⟨hx, hx.1⟩
    have hpreA : μ (f ⁻¹' S) = volume A := by
      change (volume.restrict (Ioo a b)) (f ⁻¹' S) = _
      rw [Measure.restrict_apply (hmf hS)]
      congr 1
      ext x
      simp [A, Set.inter_comm]
    have hpreB : μ (g ⁻¹' S) = volume B := by
      change (volume.restrict (Ioo a b)) (g ⁻¹' S) = _
      rw [Measure.restrict_apply (hmg hS)]
      congr 1
      ext x
      simp [B, Set.inter_comm]
    have hAμ : μ A = volume A := by
      change (volume.restrict (Ioo a b)) A = _
      rw [Measure.restrict_apply hAmeas, hAset]
    have hBμ : μ B = volume B := by
      change (volume.restrict (Ioo a b)) B = _
      rw [Measure.restrict_apply hBmeas, hBset]
    have hmassAB : μ A = μ B := by
      calc
        μ A = volume A := hAμ
        _ = μ (f ⁻¹' S) := hpreA.symm
        _ = μ (g ⁻¹' S) := hmass
        _ = volume B := hpreB
        _ = μ B := hBμ.symm
    have hnest : A ⊆ B ∨ B ⊆ A := by
      by_cases hAB : A ⊆ B
      · exact Or.inl hAB
      · right
        intro y hyB
        by_contra hyA
        obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hAB
        rcases le_total x y with hxy | hyx
        · have hgy := hg hxA.1 hyB.1 hxy
          exact hxB (⟨hxA.1, hgy.trans hyB.2⟩)
        · have hfy := hf hyB.1 hxA.1 hyx
          have hyr : (f y : ℝ) ≤ r := hfy.trans hxA.2
          exact hyA (⟨hyB.1, hyr⟩)
    have hAB : A =ᵐ[μ] B := by
      rcases hnest with hsub | hsub
      · exact ae_eq_of_subset_of_measure_ge hsub (le_of_eq hmassAB.symm)
          hAmeas.nullMeasurableSet (measure_ne_top μ B)
      · exact (ae_eq_of_subset_of_measure_ge hsub (le_of_eq hmassAB)
          hBmeas.nullMeasurableSet (measure_ne_top μ A)).symm
    filter_upwards [hAB, ae_restrict_mem measurableSet_Ioo] with x habx hx
    constructor
    · intro hfx
      apply (habx.mp ⟨hx, hfx⟩).2
    · intro hgx
      apply (habx.mpr ⟨hx, hgx⟩).2
  have hall := (ae_all_iff.mpr hcuts : ∀ᵐ x ∂μ, ∀ r : ℚ,
    ((f x : Paper.Overlap) : ℝ) ≤ r ↔ ((g x : Paper.Overlap) : ℝ) ≤ r)
  filter_upwards [hall] with x hx
  apply Subtype.ext
  apply le_antisymm
  · by_contra h
    have hlt : (g x : ℝ) < (f x : ℝ) := lt_of_not_ge h
    obtain ⟨r, hgr, hrf⟩ := exists_rat_btwn hlt
    have hleft : (g x : ℝ) ≤ r := hgr.le
    have hright := (hx r).mpr hleft
    exact (not_le_of_gt hrf) hright
  · by_contra h
    have hlt : (f x : ℝ) < (g x : ℝ) := lt_of_not_ge h
    obtain ⟨r, hfr, hrg⟩ := exists_rat_btwn hlt
    have hleft : (f x : ℝ) ≤ r := hfr.le
    have hright := (hx r).mp hleft
    exact (not_le_of_gt hrg) hright

private theorem integrable_of_measurable_ae_norm_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ}
    (c : ℝ) (hf : Measurable f)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ c) : Integrable f μ := by
  apply (integrable_const c).mono' hf.aestronglyMeasurable
  filter_upwards [hb] with x hx
  simpa only [Real.norm_eq_abs] using hx

public theorem penalizedAttainmentContactSelfConsistentUpdate_of_deps :
    QuantileTangentFloorStatement → PenalizedAttainmentContactSelfConsistentUpdateStatement := by
  intro hFloor D C hPen
  rcases hPen with ⟨hρ, ⟨hCmeas, hCmono, hCrange⟩, hmin⟩
  let ν : Measure ℝ := freeRanks D.s
  letI : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp [ν, freeRanks, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo]
  let q : ℝ → ℝ := fun w => (canonicalFreeRank D w : ℝ)
  let e : ℝ → ℝ := fun w => expectedSelfOverlap D (freeQuantile D w)
  let cb : ℝ → ℝ := fun w => max 0 (min 1 (C w))
  let p : ℝ → ℝ := fun w => (e w + cb w) / 2
  let pActual : ℝ → ℝ := fun w => (e w + C w) / 2
  have hs01 : D.s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact D.floorRange.1.le
    · linarith [D.floorRange.2]
  have hinterval : 0 < 1 - D.s := by linarith [D.floorRange.2]
  have ht : oldTime D < 1 := by
    dsimp [oldTime]
    linarith
  have htime : oldTime D ≤ 1 := oldTimeBound D
  have hEcont : Continuous (expectedSelfOverlap D) := by
    dsimp [expectedSelfOverlap]
    exact QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hEmono : Monotone (expectedSelfOverlap D) := by
    dsimp [expectedSelfOverlap]
    exact QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β
      (oldTime D) D.s D.positiveBeta.ne' ht
  have hErange (w : ℝ) : e w ∈ Icc (0 : ℝ) 1 := by
    dsimp [e, expectedSelfOverlap]
    exact QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β
      (oldTime D) D.s htime (freeQuantile D w)
  have hemeas : Measurable e := by
    exact hEcont.measurable.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  have hcbRange (w : ℝ) : cb w ∈ Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [cb]
      exact le_max_left _ _
    · dsimp [cb]
      exact (max_le_iff).2 ⟨by norm_num, (min_le_left _ _).trans le_rfl⟩
  have hcbmeas : Measurable cb := by
    dsimp [cb]
    fun_prop
  have hcbmono : MonotoneOn cb (Ioo 0 (1 - D.s)) := by
    intro x hx y hy hxy
    dsimp [cb]
    exact max_le_max le_rfl (min_le_min le_rfl (hCmono hx hy hxy))
  have hpRange (w : ℝ) : p w ∈ Icc (0 : ℝ) 1 := by
    have he := hErange w
    have hc := hcbRange w
    constructor <;> dsimp [p] <;> nlinarith [he.1, he.2, hc.1, hc.2]
  have hpmono : MonotoneOn p (Ioo 0 (1 - D.s)) := by
    intro x hx y hy hxy
    have he : e x ≤ e y := by
      change expectedSelfOverlap D (freeQuantile D x) ≤
        expectedSelfOverlap D (freeQuantile D y)
      exact hEmono (QuantitativeFollowup.parisiFreeQuantile_monotone
        D.profile.val D.s hxy)
    have hc := hcbmono hx hy hxy
    dsimp [p]
    rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add he hc
  have hpmeas : Measurable p := by
    dsimp [p]
    fun_prop
  let f : ℝ → Paper.Overlap := fun w => ⟨p w, hpRange w⟩
  have hfmeas : Measurable f := by
    dsimp [f]
    exact hpmeas.subtype_mk
  have hfmono : MonotoneOn (fun w => ((f w : Paper.Overlap) : ℝ))
      (Ioo 0 (1 - D.s)) := by
    simpa [f] using hpmono
  let η : Measure Paper.Overlap := ν.map f
  have hη : η univ = ENNReal.ofReal (1 - D.s) := by
    dsimp [η, ν, freeRanks]
    rw [Measure.map_apply hfmeas MeasurableSet.univ]
    simp [Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
  let μupdate : Profile D.s := ⟨
    QuantitativeFollowup.profileOfFreeMeasure D.s η hs01 hη,
    QuantitativeFollowup.profileOfFreeMeasure_mem_floor D.s η hs01 hη⟩
  let qn : ℝ → ℝ := fun w => (canonicalFreeRank (atProfile D μupdate) w : ℝ)
  have hqMeas : Measurable (fun w => (canonicalFreeRank D w : ℝ)) := by
    exact measurable_subtype_coe.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  have hqnMeas : Measurable (fun w =>
      (canonicalFreeRank (atProfile D μupdate) w : ℝ)) := by
    exact measurable_subtype_coe.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable μupdate.val D.s)
  have hqRange (w : ℝ) : q w ∈ Icc (0 : ℝ) 1 := by
    exact (freeQuantile D w).property
  have hqnRange (w : ℝ) : qn w ∈ Icc (0 : ℝ) 1 := by
    exact (freeQuantile (atProfile D μupdate) w).property
  have hqnmono : MonotoneOn
      (fun w => ((freeQuantile (atProfile D μupdate) w : Paper.Overlap) : ℝ))
      (Ioo 0 (1 - D.s)) := by
    intro x hx y hy hxy
    exact QuantitativeFollowup.parisiFreeQuantile_monotone μupdate.val D.s hxy
  have hmap : (ν.map (fun w => freeQuantile (atProfile D μupdate) w)) = η := by
    change (volume.restrict (Ioo 0 (1 - D.s))).map
      (QuantitativeFollowup.parisiFreeQuantile μupdate.val D.s) = η
    rw [QuantitativeFollowup.parisiFreeQuantile_printed_open_map,
      QuantitativeFollowup.profileOfFreeMeasure_free]
  have hqnae : ∀ᵐ w ∂ν, qn w = p w := by
    have hae := ae_eq_of_monotone_map_eq 0 (1 - D.s)
      (fun w => freeQuantile (atProfile D μupdate) w) f hqnmono hfmono
      (QuantitativeFollowup.parisiFreeQuantile_measurable μupdate.val D.s) hfmeas hmap
    filter_upwards [hae] with w hw
    have heq := congrArg (fun z : Paper.Overlap => (z : ℝ)) hw
    simpa [qn, f] using heq
  have hCae : ∀ᵐ w ∂ν, cb w = C w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have h := hCrange w hw
    dsimp [cb]
    rw [min_eq_right h.2, max_eq_right h.1]
  have hqnActual : ∀ᵐ w ∂ν, qn w = pActual w := by
    filter_upwards [hqnae, hCae] with w hwq hwC
    dsimp [pActual, p] at *
    rw [hwC] at hwq
    exact hwq
  have hqInt : Integrable q ν := by
    apply integrable_of_measurable_ae_norm_le 1 hqMeas
    filter_upwards with w
    have h := hqRange w
    simpa only [q, Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hqnInt : Integrable qn ν := by
    apply integrable_of_measurable_ae_norm_le 1 hqnMeas
    filter_upwards with w
    have h := hqnRange w
    simpa only [qn, Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have heInt : Integrable e ν := by
    apply integrable_of_measurable_ae_norm_le 1 hemeas
    filter_upwards with w
    have h := hErange w
    simpa only [e, Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hCInt : Integrable C ν := by
    apply integrable_of_measurable_ae_norm_le 1 hCmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have h := hCrange w hw
    simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hCrangeAE : ∀ᵐ w ∂ν, C w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact hCrange w hw
  have hqM : Measurable q := by simpa [q] using hqMeas
  have hqnM : Measurable qn := by simpa [qn] using hqnMeas
  have hpActualInt : Integrable pActual ν := by
    dsimp [pActual]
    exact (heInt.add hCInt).div_const 2
  have hpActualMeas : Measurable pActual := by
    exact (hemeas.add hCmeas).div_const 2
  let A1 : ℝ → ℝ := fun w => (q w - e w) * (qn w - q w)
  let A2 : ℝ → ℝ := fun w => (qn w - q w)^2
  let Jn : ℝ → ℝ := fun w => (qn w - C w)^2
  let J0 : ℝ → ℝ := fun w => (q w - C w)^2
  let F12 : ℝ → ℝ := fun w => 2 * A1 w + A2 w
  let T : ℝ → ℝ := fun w => (F12 w + Jn w) - J0 w
  have hA1Meas : Measurable A1 := by
    exact (hqM.sub hemeas).mul (hqnM.sub hqM)
  have hA2Meas : Measurable A2 := by
    exact (hqnM.sub hqM).pow_const 2
  have hJnMeas : Measurable Jn := by
    exact (hqnM.sub hCmeas).pow_const 2
  have hJ0Meas : Measurable J0 := by
    exact (hqM.sub hCmeas).pow_const 2
  have hA1Int : Integrable A1 ν := by
    apply integrable_of_measurable_ae_norm_le 1 hA1Meas
    filter_upwards with w
    have hq := hqRange w
    have he := hErange w
    have hqn := hqnRange w
    have hdiff₁ : |q w - e w| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hq.1, hq.2, he.1, he.2]
    have hdiff₂ : |qn w - q w| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hqn.1, hqn.2, hq.1, hq.2]
    change |(q w - e w) * (qn w - q w)| ≤ 1
    calc
      |(q w - e w) * (qn w - q w)| = |q w - e w| * |qn w - q w| := abs_mul _ _
      _ ≤ 1 * 1 :=
        mul_le_mul hdiff₁ hdiff₂ (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hA2Int : Integrable A2 ν := by
    apply integrable_of_measurable_ae_norm_le 1 hA2Meas
    filter_upwards with w
    have hq := hqRange w
    have hqn := hqnRange w
    have hd : -1 ≤ qn w - q w ∧ qn w - q w ≤ 1 := by
      constructor <;> linarith [hqn.1, hqn.2, hq.1, hq.2]
    have hsquare : (qn w - q w)^2 ≤ 1 := by
      nlinarith [sq_nonneg ((qn w - q w) - 1), sq_nonneg ((qn w - q w) + 1)]
    change |(qn w - q w)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsquare
  have hJnInt : Integrable Jn ν := by
    apply integrable_of_measurable_ae_norm_le 1 hJnMeas
    filter_upwards [hCrangeAE] with w hc
    have hqn := hqnRange w
    have hd : -1 ≤ qn w - C w ∧ qn w - C w ≤ 1 := by
      constructor <;> linarith [hqn.1, hqn.2, hc.1, hc.2]
    have hsquare : (qn w - C w)^2 ≤ 1 := by
      nlinarith [sq_nonneg ((qn w - C w) - 1), sq_nonneg ((qn w - C w) + 1)]
    change |(qn w - C w)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsquare
  have hJ0Int : Integrable J0 ν := by
    apply integrable_of_measurable_ae_norm_le 1 hJ0Meas
    filter_upwards [hCrangeAE] with w hc
    have hq := hqRange w
    have hd : -1 ≤ q w - C w ∧ q w - C w ≤ 1 := by
      constructor <;> linarith [hq.1, hq.2, hc.1, hc.2]
    have hsquare : (q w - C w)^2 ≤ 1 := by
      nlinarith [sq_nonneg ((q w - C w) - 1), sq_nonneg ((q w - C w) + 1)]
    change |(q w - C w)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsquare
  have hF12Int : Integrable F12 ν := by
    dsimp [F12]
    exact (hA1Int.const_mul 2).add hA2Int
  have hF12integral : (∫ w, F12 w ∂ν) =
      2 * (∫ w, A1 w ∂ν) + (∫ w, A2 w ∂ν) := by
    change (∫ w, ((fun z => 2 * A1 z) + A2) w ∂ν) = _
    rw [integral_add' (hA1Int.const_mul 2) hA2Int, integral_const_mul]
  have hTInt : Integrable T ν := by
    dsimp [T]
    exact (hF12Int.add hJnInt).sub hJ0Int
  have hSqInt : Integrable (fun w => (q w - pActual w)^2) ν := by
    have hSqMeas : Measurable (fun w => (q w - pActual w)^2) := by fun_prop
    apply integrable_of_measurable_ae_norm_le 1 hSqMeas
    filter_upwards [hCrangeAE] with w hc
    have hq := hqRange w
    have he := hErange w
    have hp : pActual w ∈ Icc (0 : ℝ) 1 := by
      dsimp [pActual]
      constructor <;> nlinarith [he.1, he.2, hc.1, hc.2]
    have hd : -1 ≤ q w - pActual w ∧ q w - pActual w ≤ 1 := by
      constructor <;> linarith [hq.1, hq.2, hp.1, hp.2]
    have hsquare : (q w - pActual w)^2 ≤ 1 := by
      nlinarith [sq_nonneg ((q w - pActual w) - 1), sq_nonneg ((q w - pActual w) + 1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsquare
  have hTae : T =ᵐ[ν] (fun w => -2 * (q w - pActual w)^2) := by
    filter_upwards [hqnActual] with w hw
    dsimp [T, F12, A1, A2, Jn, J0, pActual] at *
    rw [hw]
    ring
  have hTintegral : (∫ w, T w ∂ν) =
      2 * (∫ w, A1 w ∂ν) + (∫ w, A2 w ∂ν) +
        (∫ w, Jn w ∂ν) - (∫ w, J0 w ∂ν) := by
    change (∫ w, ((F12 + Jn) w) - J0 w ∂ν) = _
    calc
      _ = (∫ w, (F12 + Jn) w ∂ν) - (∫ w, J0 w ∂ν) :=
        integral_sub (hF12Int.add hJnInt) hJ0Int
      _ = (∫ w, F12 w ∂ν) + (∫ w, Jn w ∂ν) -
          (∫ w, J0 w ∂ν) := by
        rw [integral_add' hF12Int hJnInt]
      _ = 2 * (∫ w, A1 w ∂ν) + (∫ w, A2 w ∂ν) +
          (∫ w, Jn w ∂ν) - (∫ w, J0 w ∂ν) := by rw [hF12integral]
  have hTintegralSq : (∫ w, T w ∂ν) =
      -2 * (∫ w, (q w - pActual w)^2 ∂ν) := by
    rw [integral_congr_ae hTae]
    rw [integral_const_mul]
  have hfloor := hFloor D μupdate
  have hfloor' : trialValue (atProfile D μupdate) - trialValue D ≤
      fieldSpeed D.β D.ρ / 2 * (∫ w, A1 w ∂ν) +
        fieldSpeed D.β D.ρ / 4 * (∫ w, A2 w ∂ν) := by
    simpa [A1, A2, q, qn, e, ν, freeRankVelocity, rankDistanceSq] using hfloor
  have hmin' : trialValue D + fieldSpeed D.β D.ρ / 4 * (∫ w, J0 w ∂ν) ≤
      trialValue (atProfile D μupdate) + fieldSpeed D.β D.ρ / 4 * (∫ w, Jn w ∂ν) := by
    simpa [centerObjective, trialValue, q, qn, J0, Jn, ν, atProfile,
      canonicalFreeRank, freeQuantile] using hmin μupdate
  have hnonneg : 0 ≤ fieldSpeed D.β D.ρ / 2 * (∫ w, A1 w ∂ν) +
      fieldSpeed D.β D.ρ / 4 * (∫ w, A2 w ∂ν) +
        fieldSpeed D.β D.ρ / 4 * ((∫ w, Jn w ∂ν) - (∫ w, J0 w ∂ν)) := by
    linarith
  have hcombine : 0 ≤ fieldSpeed D.β D.ρ / 4 * (∫ w, T w ∂ν) := by
    rw [hTintegral]
    linarith [hnonneg]
  have hspeed : 0 < fieldSpeed D.β D.ρ := by
    exact mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hsquare : ∫ w, (q w - pActual w)^2 ∂ν = 0 := by
    rw [hTintegralSq] at hcombine
    have hsquare_nonneg : 0 ≤ ∫ w, (q w - pActual w)^2 ∂ν :=
      integral_nonneg fun w => sq_nonneg _
    nlinarith
  have hsqae : (fun w => (q w - pActual w)^2) =ᵐ[ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun w => sq_nonneg _) hSqInt).mp
    exact hsquare
  have hcontact : ∀ᵐ w ∂ν, q w = pActual w := by
    filter_upwards [hsqae] with w hw
    have hzero : (q w - pActual w)^2 = 0 := by simpa using hw
    have : q w - pActual w = 0 := (sq_eq_zero_iff.mp hzero)
    linarith
  refine ⟨?_, ?_⟩
  · refine ⟨μupdate, ?_⟩
    filter_upwards [hqnActual, hCae] with w hwq hwC
    change qn w = (expectedSelfOverlap D (freeQuantile D w) + C w) / 2
    dsimp [qn, pActual, e] at hwq ⊢
    exact hwq
  · filter_upwards [hcontact] with w hw
    change 2 * q w = expectedSelfOverlap D (freeQuantile D w) + C w
    dsimp [pActual, e] at hw ⊢
    linarith

end SKUpper
