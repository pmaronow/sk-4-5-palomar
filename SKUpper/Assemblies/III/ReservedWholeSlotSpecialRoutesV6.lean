module
public import SKUpper.Assemblies.III.ReservedWholeSlotRouteBudgetV6
public import SKUpper.MarkedAdapters.RowLawsV3
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import SKUpper.Marked.SourceBindingV2

@[expose] public section
noncomputable section

open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators

namespace SKUpper.ReservedClassSeven

theorem centeredJointThermal_piece_zeroV6 {D : Trial} {π : Measure (Level × Level)}
    {a C V : ℝ} {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V)
    (j : RoutePiecesV6 rows .jointThermal) : rowPieceIntegral rows j.1 = 0 := by
  let R := rows.get j.1.1
  let P := R.piece j.1.2
  let S := R.partition.piece j.1.2
  have hroute : P.route = .jointThermal := j.property
  by_cases hz : Marked.creationMeasure π D.s R.r S = 0
  · change ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r S = 0
    simp [hz]
  change (R.piece j.1.2).route = .jointThermal at hroute
  generalize hP : R.piece j.1.2 = Q at hroute
  obtain ⟨_, _, _, _, route, _, hr⟩ := Q
  change route = .jointThermal at hroute
  subst route
  rw [ite_eq_right hz] at hr
  exact Bool.noConfusion hr.1

theorem centeredUnusedThermal_piece_zeroV6
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    {D : Trial} (hρ : 0 < D.ρ) {π : Measure (Level × Level)}
    {a C V : ℝ} (ha : 0 ≤ a) {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V)
    (readout : WholeSlotWeightedReadoutOnV6 rows)
    (j : RoutePiecesV6 rows .unusedThermal) : rowPieceIntegral rows j.1 = 0 := by
  let R := rows.get j.1.1
  let P := R.piece j.1.2
  let S := R.partition.piece j.1.2
  have hroute : P.route = .unusedThermal := j.property
  by_cases hz : Marked.creationMeasure π D.s R.r S = 0
  · change ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r S = 0
    simp [hz]
  have hm := readout R (List.get_mem _ _) j.1.2 (Or.inl hroute)
  change (R.piece j.1.2).route = .unusedThermal at hroute
  generalize hP : R.piece j.1.2 = Q at hroute
  obtain ⟨_, _, _, _, route, _, hr⟩ := Q
  change route = .unusedThermal at hroute
  subst route
  rw [ite_eq_right hz] at hr
  obtain ⟨_, hpart, unused, _⟩ := hr
  change ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r S = 0
  have hs : MeasurableSet S := R.partition.measurable_piece j.1.2
  have hzero : R.term.integrand =ᵐ[Marked.creationMeasure π D.s R.r S] fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_mem hs, hm] with z hS hRead
    have hOcc := (R.partition.covers z).mp ⟨j.1.2, hS⟩
    unfold ReservedActualTerm.integrand
    rw [unusedThermal_moment_zeroV6 unary hρ ha R.term unused hpart hS hOcc (hRead hOcc),
      mul_zero]
  exact (integral_congr_ae hzero).trans (by simp)

private theorem freshPart_abs_le_two (D : Trial) {k : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (g : Couplings D.N) (σ : Fin k → Configuration D.N)
    (x : Fin D.N → ℝ) (part : OverlapPart) :
    |physicalPairPart D G ab g σ x part| ≤ 2 := by
  let q := pairMeet G ab
  set H := vectorMeasureGradient D.profile.val D.β (oldTime D) q (g,0) (WithLp.toLp 2 x)
  have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hH := norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (g,0) (WithLp.toLp 2 x)
  have hS : 0 ≤ enteringSelf D q g x ∧ enteringSelf D q g x ≤ 1 := by
    change 0 ≤ (∑ i, (H i)^2) / (D.N : ℝ) ∧ (∑ i, (H i)^2) / (D.N : ℝ) ≤ 1
    refine ⟨by positivity, (div_le_one hn).2 ?_⟩
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hH).trans_eq (Real.sq_sqrt hn.le)
  have hm := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hm
  cases part
  · change |enteringSelf D q g x - expectedSelfOverlap D q| ≤ 2
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hS.1, abs_of_nonneg hm.1]
      linarith [hm.2, hS.2])
  · change |overlap D.N (σ ab.1) (σ ab.2) - enteringSelf D q g x| ≤ 2
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hS.1]
      linarith [abs_vectorOverlap_le_one D.positiveSize (σ ab.1) (σ ab.2), hS.2])

theorem centeredNativeMoment_abs_leV6 {D : Trial} {a : ℝ} (ha : 0 ≤ a) {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a false r B)
    {z : ReservedActualLabels r} (hz : z ∈ P.occupied)
    (read : AEMeasurable (P.readout ⟨z,hz⟩) (physicalSummandLaw D (P.summand ⟨z,hz⟩) 2 3)) :
    |∫ x, x.2.1 * x.2.2 ∂P.observations z| ≤ 8 * endpointWidth D.N := by
  let y : P.occupied := ⟨z,hz⟩
  let X := P.summand y
  let G := X.history.original
  let μ := physicalSummandLaw D X 2 3
  have hraw := (Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw
  let U := reservedWholeSlot (D := D) a z.1.2 X P.originalFirst
  have hU (x) : |U x| ≤ 2 * endpointWidth D.N := reservedWholeSlot_abs_leV6 a ha _ _ _ x
  have hm : |∫ x, U x ∂μ| ≤ 2 * endpointWidth D.N := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := U)
        (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hU x)
  have hW (x) : |(P.readout y x).2.1| ≤ 4 * endpointWidth D.N := by
    change |U x - ∫ s, U s ∂μ| ≤ _
    exact (abs_sub _ _).trans (by linarith only [hU x, hm])
  have hfresh (x) : |(P.readout y x).2.2| ≤ 2 := by
    let d : Fin 3 := if P.originalFirst then 2 else 1
    change |physicalPairPart D G (P.freshPair y) x.1 x.2.1 (x.2.2 d) P.freshPart| ≤ 2
    exact freshPart_abs_le_two _ _ _ _ _ _ _
  let f : B × ℝ × ℝ → ℝ := fun x => x.2.1 * x.2.2
  have hf : Measurable f := measurable_snd.fst.mul measurable_snd.snd
  have hp (x) : |f (P.readout y x)| ≤ 8 * endpointWidth D.N := by
    dsimp [f]
    rw [abs_mul]
    exact (mul_le_mul (hW x) (hfresh x) (abs_nonneg _) (by unfold endpointWidth; positivity)).trans_eq (by ring)
  unfold ReservedActualTerm.observations
  rw [dite_eq_left hz]
  change |∫ x, f x ∂μ.map (P.readout y)| ≤ _
  rw [integral_map read hf.aestronglyMeasurable]
  change |∫ x, f (P.readout y x) ∂μ| ≤ _
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f (P.readout y x))
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hp x)

theorem wholeSlotTiny_priceV6 {D : Trial} {π : Measure (Level × Level)} {a C V B : ℝ}
    {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V)
    (ha : 0 ≤ a) (readout : WholeSlotWeightedReadoutOnV6 rows)
    (coefficient : ∀ j : RoutePiecesV6 rows .tiny,
      let R := rows.get j.1.1
      Integrable R.term.coefficient (Marked.creationMeasure π D.s R.r (R.partition.piece j.1.2)))
    (mass : (∑ j : RoutePiecesV6 rows .tiny,
      let R := rows.get j.1.1
      (R.term.variation π (R.partition.piece j.1.2)).real univ) ≤ B) :
    WholeSlotRoutePriceOnV6 rows .tiny (8 * endpointWidth D.N * B) 0 := by
  classical
  have hprice (j : RoutePiecesV6 rows .tiny) :
      let R := rows.get j.1.1
      |rowPieceIntegral rows j.1| ≤
        (8 * endpointWidth D.N) * (R.term.variation π (R.partition.piece j.1.2)).real univ := by
    let R := rows.get j.1.1
    let S := R.partition.piece j.1.2
    have hre : (R.piece j.1.2).route = .tiny := j.property
    apply term_bound_by_variation R.term π S _ (coefficient j)
    filter_upwards [ae_restrict_mem (R.partition.measurable_piece j.1.2),
      readout R (List.get_mem _ _) j.1.2 (Or.inr hre)] with z hz hread
    have hp := (R.partition.covers z).mp ⟨j.1.2, hz⟩
    exact centeredNativeMoment_abs_leV6 ha R.term hp (hread hp)
  unfold WholeSlotRoutePriceOnV6
  rw [add_zero]
  calc
    _ ≤ ∑ j : RoutePiecesV6 rows .tiny, |rowPieceIntegral rows j.1| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j : RoutePiecesV6 rows .tiny,
        (8 * endpointWidth D.N) * ((rows.get j.1.1).term.variation π
          ((rows.get j.1.1).partition.piece j.1.2)).real univ :=
      Finset.sum_le_sum fun j _ => hprice j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left mass (by unfold endpointWidth; positivity)

end SKUpper.ReservedClassSeven
