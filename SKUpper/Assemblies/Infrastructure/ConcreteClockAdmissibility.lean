module
public import SKUpper.Statements.Infrastructure.ConcreteClockAdmissibility
public import SKUpper.Statements.II.VarianceMapTransport

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace SKUpper

private theorem field_clock_nonneg (D : Trial) : 0 ≤ fieldSpeed D.β D.ρ :=
  mul_nonneg (sq_nonneg _) D.timeRange.1

private theorem incident_nonneg (D : Trial) : 0 ≤ incidentVariance D := by
  unfold incidentVariance oldTime
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
    (sub_nonneg.mpr hN)) (Nat.cast_nonneg _)

private theorem scalar_nonneg (D : Trial) : 0 ≤ scalarSpeed D :=
  add_nonneg (field_clock_nonneg D) (incident_nonneg D)

private theorem clock_sum (D : Trial) (hρ : 0 < D.ρ) (h : varianceMap D = id)
    (q : Level) :
    scalarSpeed D * (varianceMap D q : ℝ) =
      fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q := by
  have hs : 0 < scalarSpeed D :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos D.positiveBeta) hρ) (incident_nonneg D)
  rw [h]
  by_cases hq0 : q = 0
  · subst q
    simp [extendedMean, clockAnchors, anchorMean]
  by_cases hq1 : q = 1
  · subst q
    simp [extendedMean, clockAnchors, anchorMean, scalarSpeed]
  have hqlo : 0 < (q : ℝ) := lt_of_le_of_ne q.property.1
    (fun h0 => hq0 (Subtype.ext h0.symm))
  have hqhi : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2
    (fun h1 => hq1 (Subtype.ext h1))
  let a := (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D
  have ha : max 0 (min 1 a) = (q : ℝ) := by
    have hm := congrArg (fun f : Level → Level => (f q : ℝ)) h
    simpa only [varianceMap, coe_projIcc, id_eq] using hm
  have hmin : min 1 a = (q : ℝ) := by
    have hn : ¬ min 1 a ≤ 0 := by
      intro hle
      rw [max_eq_left hle] at ha
      exact (ne_of_gt hqlo) ha.symm
    rwa [max_eq_right (le_of_lt (lt_of_not_ge hn))] at ha
  have ha' : a = (q : ℝ) := by
    have hn : ¬ 1 ≤ a := by
      intro hle
      rw [min_eq_left hle] at hmin
      exact hqhi.ne hmin.symm
    rwa [min_eq_right (le_of_lt (lt_of_not_ge hn))] at hmin
  exact (mul_comm _ _).trans ((div_eq_iff hs.ne').mp ha').symm

private theorem clock_lipschitz {f g : Level → ℝ} {L M : ℝ≥0} (a b : ℝ)
    (hf : LipschitzWith L f) (hg : LipschitzWith M g) :
    ∃ K : ℝ≥0, LipschitzWith K (fun q => a * f q + b * g q) :=
  ⟨_, ((lipschitzWith_smul (β := ℝ) a).comp hf).add ((lipschitzWith_smul (β := ℝ) b).comp hg)⟩

private theorem rows_of_varianceMap (D : Trial) (h0 : varianceMap D 0 = 0)
    (hmono : Monotone (varianceMap D)) {L : ℝ≥0}
    (hlip : LipschitzWith L (fun q => (varianceMap D q : ℝ)))
    (hsum : ∀ q : Level, scalarSpeed D * (varianceMap D q : ℝ) =
      fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) :
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ)) := by
  have hs := field_clock_nonneg D
  have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have hc (z : Level) :
      let c := fun q : Level => ((z : ℝ) * fieldSpeed D.β D.ρ) * (q : ℝ) +
        ((1 - (z : ℝ)) * scalarSpeed D) * (varianceMap D q : ℝ)
      c 0 = 0 ∧ Monotone c ∧ ∃ C : ℝ≥0, LipschitzWith C c := by
    refine ⟨by simp [h0], ?_, clock_lipschitz _ _ hlin hlip⟩
    intro _ _ hpq
    exact add_le_add (mul_le_mul_of_nonneg_left hpq (mul_nonneg z.2.1 hs))
      (mul_le_mul_of_nonneg_left (hmono hpq)
        (mul_nonneg (sub_nonneg.mpr z.2.2) (scalar_nonneg D)))
  have hclock (z : Level) :
      (fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ) +
        (1 - (z : ℝ)) * incidentVariance D * extendedMean D q) =
      fun q : Level => ((z : ℝ) * fieldSpeed D.β D.ρ) * (q : ℝ) +
        ((1 - (z : ℝ)) * scalarSpeed D) * (varianceMap D q : ℝ) := by
    funext q
    linear_combination -(1 - (z : ℝ)) * (hsum q)
  have hprobe (z : Level) :
      let f := fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ) +
        (1 - (z : ℝ)) * incidentVariance D * extendedMean D q
      f 0 = 0 ∧ Monotone f ∧ ∃ C : ℝ≥0, LipschitzWith C f :=
    (congrArg (fun f : Level → ℝ => f 0 = 0 ∧ Monotone f ∧
      ∃ C : ℝ≥0, LipschitzWith C f) (hclock z)).mpr (hc z)
  have hfield : let f := fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ)
      f 0 = 0 ∧ Monotone f ∧ ∃ C : ℝ≥0, LipschitzWith C f := by
    simpa using hc 1
  have hscalar : let f := fun q : Level => scalarSpeed D * (varianceMap D q : ℝ)
      f 0 = 0 ∧ Monotone f ∧ ∃ C : ℝ≥0, LipschitzWith C f := by
    simpa using hc 0
  have hb : 0 ≤ D.β ^ 2 * oldTime D / (D.N : ℝ) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2)) (Nat.cast_nonneg _)
  have hfloor : D.s ∈ Ioo (0 : ℝ) 1 :=
    ⟨D.floorRange.1, lt_of_le_of_lt D.floorRange.2 (by norm_num)⟩
  constructor
  · intro ζ
    refine ⟨hfloor, D.profile.property, ?_, ?_⟩
    · intro e
      dsimp only [twoProbeRow]
      split_ifs <;> first
      | exact hb
      | exact le_refl (0 : ℝ)
      | exact div_nonneg (mul_nonneg (ζ 0).2.1 (incident_nonneg D)) (Nat.cast_nonneg _)
      | exact div_nonneg (mul_nonneg (ζ 1).2.1 (incident_nonneg D)) (Nat.cast_nonneg _)
    · intro i
      dsimp only [twoProbeRow]
      by_cases hi : (i : ℕ) < D.N - 1
      · simpa only [ite_eq_left hi, zero_mul, add_zero] using hfield
      · by_cases heq : (i : ℕ) = D.N - 1
        · simpa only [ite_eq_right hi, ite_eq_left heq] using hprobe (ζ 0)
        · simpa only [ite_eq_right hi, ite_eq_right heq] using hprobe (ζ 1)
  · intro θ
    refine ⟨hfloor, D.profile.property, ?_, ?_⟩
    · intro e
      dsimp only [columnRow]
      split_ifs
      · exact hb
      · exact le_rfl
    · intro i
      by_cases hi : (i : ℕ) < D.N
      · simpa only [columnRow, ite_eq_left hi] using hfield
      · simpa only [columnRow, ite_eq_right hi] using hscalar

private theorem rows_of_clockGeometry (D : Trial) (h : VarianceClockGeometry D) :
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ)) := by
  obtain ⟨_, _, hpos, _, hmono, h0, _, hsec, hval, _⟩ := h
  have hlip : LipschitzWith 4 (fun q : Level => (varianceMap D q : ℝ)) := by
    have bound {p q : Level} (hpq : p ≤ q) :
        (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
      rcases hpq.lt_or_eq with hlt | rfl
      · exact (hsec p q hlt).2
      · simp
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (varianceMap D p : ℝ) (varianceMap D q : ℝ) ≤
      (4 : ℝ) * dist (p : ℝ) (q : ℝ)
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total p q with hpq | hqp
    · have hm : (varianceMap D p : ℝ) ≤ (varianceMap D q : ℝ) := hmono.monotone hpq
      have hv : (p : ℝ) ≤ (q : ℝ) := hpq
      rw [abs_sub_comm ((varianceMap D p : ℝ)), abs_sub_comm (p : ℝ),
        abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hv)]
      exact bound hpq
    · have hm : (varianceMap D q : ℝ) ≤ (varianceMap D p : ℝ) := hmono.monotone hqp
      have hv : (q : ℝ) ≤ (p : ℝ) := hqp
      rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hv)]
      exact bound hqp
  refine rows_of_varianceMap D h0 hmono.monotone hlip (fun q => ?_)
  rw [hval q, mul_div_cancel₀ _ hpos.ne']

theorem concreteClockAdmissibility_of_varianceMapTransport :
    VarianceMapTransportStatement → ConcreteClockAdmissibilityStatement := by
  intro h D K tag _ hD
  cases tag with
  | ordinary =>
    have heq := h D K .ordinary hD
    exact rows_of_varianceMap D (by rw [heq]; rfl) (by rw [heq]; exact monotone_id)
      (by rw [heq]; exact LipschitzWith.subtype_val _) (clock_sum D hD.2.2.2.1 heq)
  | hard => exact rows_of_clockGeometry D (h D K .hard hD).1
  | middle => exact rows_of_clockGeometry D (h D K .middle hD).1

end SKUpper
