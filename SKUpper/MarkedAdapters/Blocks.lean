module
public import SKUpper.Marked.API
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.II.VarianceMapTransportParts

@[expose] public section
noncomputable section
open scoped NNReal
namespace SKUpper.Marked

private theorem clockData_of_ordinary_identity (D : Trial) (hρ : 0 < D.ρ)
    (hid : varianceMap D = id) : ClockData D := by
  have hc : 0 < fieldSpeed D.β D.ρ := mul_pos (pow_pos D.positiveBeta 2) hρ
  have ha := incidentVariance_nonneg D
  have hd : 0 < scalarSpeed D := add_pos_of_pos_of_nonneg hc ha
  have mono : Monotone (varianceMap D) := hid.symm ▸ monotone_id
  have lip : LipschitzWith 1 (varianceMap D) := hid.symm ▸ LipschitzWith.id
  refine ⟨by simp [hid], mono, ⟨1, lip⟩, fun q => ?_⟩
  have hm := extendedMean_mem_unit D q
  have hlo : 0 ≤ fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q :=
    add_nonneg (mul_nonneg hc.le q.2.1) (mul_nonneg ha hm.1)
  have hhi : fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q ≤
      scalarSpeed D := by
    simpa only [scalarSpeed, mul_one] using add_le_add (mul_le_mul_of_nonneg_left q.2.2 hc.le)
      (mul_le_mul_of_nonneg_left hm.2 ha)
  have hval : (varianceMap D q : ℝ) =
      (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D := by
    unfold varianceMap
    rw [Set.projIcc_of_mem _ ⟨div_nonneg hlo hd.le, (div_le_one hd).2 hhi⟩]
  simpa only [mul_comm] using (eq_div_iff hd.ne').1 hval

private theorem clockData_of_fixed_center_geometry (D : Trial) (h : VarianceClockGeometry D) :
    ClockData D := by
  obtain ⟨_, _, hd, _, hmono, hz, _, hsec, hval, _⟩ := h
  refine ⟨hz, hmono.monotone, ⟨4, lipschitzWith_iff_dist_le_mul.2 ?_⟩, fun q => ?_⟩
  · have ordered (p q : Level) (hpq : p ≤ q) :
        dist (varianceMap D p) (varianceMap D q) ≤ (4 : ℝ) * dist p q := by
      rcases hpq.eq_or_lt with rfl | hpq
      · simp
      have hdiff : (varianceMap D p : ℝ) ≤ (varianceMap D q : ℝ) := hmono.monotone hpq.le
      have hpq' : (p : ℝ) ≤ (q : ℝ) := hpq.le
      change dist (varianceMap D p : ℝ) (varianceMap D q : ℝ) ≤ 4 * dist (p : ℝ) (q : ℝ)
      rw [dist_comm (varianceMap D p : ℝ), dist_comm (p : ℝ), Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hdiff), abs_of_nonneg (sub_nonneg.mpr hpq')]
      exact (hsec p q hpq).2
    intro p q
    rcases le_total p q with hpq | hqp
    · exact ordered p q hpq
    · rw [dist_comm (varianceMap D p) (varianceMap D q), dist_comm p q]
      exact ordered q p hqp
  · simpa only [mul_comm] using (eq_div_iff hd.ne').1 (hval q)

theorem trialClockData_of_frozen (transport : VarianceMapTransportStatement) :
    TrialClockDataStatement := by
  intro D K tag hD
  have h := transport D K tag hD
  cases tag with
  | ordinary => exact clockData_of_ordinary_identity D hD.2.2.2.1 h
  | hard => exact clockData_of_fixed_center_geometry D h.1
  | middle => exact clockData_of_fixed_center_geometry D h.1

theorem trialClockData_of_frozen_parts (inputs : VarianceMapTransportTrialInputsStatement)
    (anchors : VarianceMapTransportAnchorExtensionStatement) : TrialClockDataStatement := by
  intro D K tag hD
  have h := inputs D K tag hD
  cases tag with
  | ordinary => exact clockData_of_ordinary_identity D hD.2.2.2.1 (anchors.2 D h.1 h.2)
  | hard => exact clockData_of_fixed_center_geometry D (anchors.1 D h.1)
  | middle => exact clockData_of_fixed_center_geometry D (anchors.1 D h.1)

private theorem sourceAxis_on_parameter (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  have hcoord : sourceParameter (ζ color : ℝ) = ζ color :=
    Set.projIcc_of_mem _ (ζ color).property
  simp [sourceAxis, hcoord]

theorem sourceSlopes_of_frozen : CompensatedSourceRepeatedSourceJetStatement → SourceSlopesStatement := by
  intro repeated D K tag hD A hA factors hf moves ζ color hm
  simpa only [sourceAxis_on_parameter] using
    (repeated D K tag hD A hA factors hf moves ζ color (by omega)).2.2

theorem sourceThirdSlopes_of_frozen :
    CompensatedSourceRepeatedSourceJetStatement → SourceThirdSlopesStatement := by
  intro repeated D K tag hD A hA factors hf i j ζ color
  simpa only [List.cons_append, List.nil_append, sourceAxis_on_parameter] using
    (repeated D K tag hD A hA factors hf [i,j] ζ color (by simp)).2.2

theorem sourceChargeStrictFutureAttachments : CompensatedSourceStrictFutureAttachmentsStatement := by
  intro D K tag hD k H hk
  obtain ⟨hpair, hm, ht, htotal⟩ := strictFuture_attachment_total D H.skeleton hk
  exact ⟨Filter.Eventually.of_forall hpair, hm, ht, htotal⟩

theorem sourceChargeVertexAtomCharges_of_trialInputs :
    FieldClusterDegreeStatement → VarianceMapTransportTrialInputsStatement →
      CompensatedSourceVertexAtomChargesStatement := by
  intro degrees trials
  refine ⟨degrees, addressRankMeasureLaw, addressMass, ?_⟩
  intro D K tag hd k H i hk
  obtain ⟨identity, root, top⟩ := sourceVertex_charge_identities D H.skeleton i
  refine ⟨identity, root, top, ?_⟩
  intro nonordinary
  have hatom : (freeMeasure D) {H.skeleton.level i} = 0 := by
    cases tag with
    | ordinary => exact (nonordinary rfl).elim
    | hard => exact (trials D K .hard hd.2.2).2 _
    | middle => exact (trials D K .middle hd.2.2).2 _
  exact sourceVertex_atomless_endpoints D _ hatom

theorem protectedComparison_from_frozen (grid : RetainedDyadicPotentialLocalUniformStatement)
    (cont : RowPotentialJointContinuityStatement) (clock : VarianceMapTransportStatement)
    (realize : SourceRealizationStatement) (heat : CompensatedSourceRepeatedSourceJetStatement) :
    ProtectedMixedComparisonStatement :=
  let clocks := trialClockData_of_frozen clock
  actualProtectedComparison (rows_of_clockData clocks) (physicalNormalization grid cont clocks).2
    realize (sourceSlopes_of_frozen heat) (sourceThirdSlopes_of_frozen heat)

end SKUpper.Marked
