module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTraceParts

open Filter Set
open scoped Topology

public theorem SKUpper.W.K_II_4_slope_206324a1540e.main :
    SKUpper.SpinMomentsBracketsMeanEvolutionStatement →
      SKUpper.SupportTraceSlopeStatement := by
  intro evolution _ D moment q hq
  rcases moment with ⟨hN, hβ, hρ, hLip⟩
  obtain ⟨hcontinuous, hmono, hzero, f, hf, hvalue, hderiv⟩ := evolution D hN hρ
  have hnonneg : 0 ≤ SKUpper.expectedSelfOverlap D q := by
    exact QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β
      (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D) q |>.1
  have hqnonneg : 0 ≤ (q : ℝ) := q.property.1
  have hmeanLip := hLip q hq (0 : SKUpper.Level)
  have hmeanAbs : |SKUpper.expectedSelfOverlap D q| ≤ 4 * (q : ℝ) := by
    simpa [hzero, abs_of_nonneg hqnonneg] using hmeanLip
  have hmeanUpper : SKUpper.expectedSelfOverlap D q ≤ 4 * (q : ℝ) :=
    (le_abs_self _).trans hmeanAbs

  have hM : 0 < SKUpper.clockMass D.N D.β D.ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr D.positiveSize)
      (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  have hqderiv := hderiv q
  have hSlopeLimit :
      Filter.Tendsto (slope f (q : ℝ)) (𝓝[≠] (q : ℝ))
        (𝓝 (SKUpper.clockMass D.N D.β D.ρ * SKUpper.meanHessianSquare D q)) :=
    hqderiv.tendsto_slope
  have hsubset : Set.Icc (0 : ℝ) 1 \ {(q : ℝ)} ⊆ {(q : ℝ)}ᶜ := by
    intro x hx
    exact hx.2
  have hSlopeLimit' := hSlopeLimit.mono_left (nhdsWithin_mono (q : ℝ) hsubset)
  have hSlopeFilter : NeBot (𝓝[Set.Icc (0 : ℝ) 1 \ {(q : ℝ)}] (q : ℝ)) := by
    by_cases hq1 : (q : ℝ) < 1
    · have hsource : NeBot (𝓝[Set.Ioi (q : ℝ) ∩ Set.Iio (1 : ℝ)] (q : ℝ)) := by
        have hwithin : Set.Iio (1 : ℝ) ∈ 𝓝[Set.Ioi (q : ℝ)] (q : ℝ) :=
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hq1)
        rw [nhdsWithin_inter_of_mem' hwithin]
        exact nhdsGT_neBot_of_exists_gt ⟨1, hq1⟩
      apply hsource.mono (nhdsWithin_mono (q : ℝ) ?_)
      intro x hx
      rcases hx with ⟨hxq, hx1⟩
      exact ⟨⟨le_trans hqnonneg hxq.le, hx1.le⟩, by simp [ne_of_gt hxq]⟩
    · have hqeq : (q : ℝ) = 1 := le_antisymm q.property.2 (le_of_not_gt hq1)
      have h0q : 0 < (q : ℝ) := by rw [hqeq]; norm_num
      have hsource : NeBot (𝓝[Set.Ioi (0 : ℝ) ∩ Set.Iio (q : ℝ)] (q : ℝ)) := by
        have hwithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Iio (q : ℝ)] (q : ℝ) :=
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds h0q)
        rw [nhdsWithin_inter_of_mem hwithin]
        exact nhdsLT_neBot_of_exists_lt ⟨0, by rw [hqeq]; norm_num⟩
      apply hsource.mono (nhdsWithin_mono (q : ℝ) ?_)
      intro x hx
      rcases hx with ⟨hx0, hxq⟩
      rw [hqeq] at hxq
      exact ⟨⟨le_of_lt hx0, hxq.le⟩, by simpa [hqeq] using ne_of_lt hxq⟩
  have hSlopeBound :
      ∀ᶠ x in 𝓝[Set.Icc (0 : ℝ) 1 \ {(q : ℝ)}] (q : ℝ), slope f (q : ℝ) x ≤ 4 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : x ≠ (q : ℝ) := by simpa using hx.2
    let z : SKUpper.Level := ⟨x, hx.1⟩
    have hpointLip := hLip q hq z
    have hvalues : |f x - f (q : ℝ)| ≤ 4 * |x - (q : ℝ)| := by
      simpa [hvalue z, hvalue q, z] using hpointLip
    have hden : x - (q : ℝ) ≠ 0 := sub_ne_zero.mpr hxne
    have hquot : |(f x - f (q : ℝ)) / (x - (q : ℝ))| ≤ 4 := by
      rw [abs_div]
      calc
        |f x - f (q : ℝ)| / |x - (q : ℝ)| ≤
            (4 * |x - (q : ℝ)|) / |x - (q : ℝ)| :=
              div_le_div_of_nonneg_right hvalues (abs_nonneg _)
        _ = 4 := by field_simp [ne_of_gt (abs_pos.mpr hden)]
    rw [slope_def_field]
    exact (le_abs_self _).trans hquot
  letI : NeBot (𝓝[Set.Icc (0 : ℝ) 1 \ {(q : ℝ)}] (q : ℝ)) := hSlopeFilter
  have hderivBound :
      SKUpper.clockMass D.N D.β D.ρ * SKUpper.meanHessianSquare D q ≤ 4 :=
    le_of_tendsto hSlopeLimit' hSlopeBound
  have hessianBound : SKUpper.meanHessianSquare D q ≤
      4 / SKUpper.clockMass D.N D.β D.ρ := by
    rw [le_div_iff₀ hM]
    nlinarith [hderivBound]
  exact ⟨hnonneg, hmeanUpper, hessianBound⟩
