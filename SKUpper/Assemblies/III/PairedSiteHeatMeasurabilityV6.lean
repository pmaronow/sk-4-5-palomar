module
public import SKUpper.Assemblies.III.PairedExteriorSelectionV6
public import SKUpper.Assemblies.III.NonreservedColumnHigherV3
public import SKUpper.Assemblies.III.ColumnHeatRecordV3
public import SKUpper.Marked.ScheduledRecords
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper Set Filter
open scoped Topology BigOperators Classical

namespace SKUpper
open ColumnHeat

theorem columnHeatRow_admissibleV6 (D : Trial) (ζ : Level)
    (clock : VarianceClockGeometry D) (base : AdmissibleRow (columnRow D 0)) :
    AdmissibleRow (columnHeatRow D ζ) := by
  obtain ⟨_, hIncident, hSpeed, _, _, _, _, _, formula, _, _⟩ := clock
  have hField : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  let g : Level → ℝ := fun q => fieldSpeed D.β D.ρ * (q : ℝ)
  have hg₀ : g 0 = 0 := by simp [g]
  have hg : Monotone g := fun _ _ h => mul_le_mul_of_nonneg_left h hField
  have hgL : LipschitzWith _ g :=
    (lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp (LipschitzWith.subtype_val _)
  refine ⟨base.1, base.2.1, ?_, ?_⟩
  · intro edge
    change 0 ≤ if edge.val.2.val = D.N then
      (ζ : ℝ) * incidentVariance D / (D.N : ℝ) else (columnRow D 0).bondVar edge
    split
    · exact div_nonneg (mul_nonneg ζ.property.1 hIncident.le) (Nat.cast_nonneg _)
    · exact base.2.2.1 edge
  · intro i
    let f := (columnRow D 0).clock i
    have ⟨fzero, fmono, L, fLip⟩ := base.2.2.2 i
    change f 0 = 0 at fzero
    have eq (q : Level) : (columnHeatRow D ζ).clock i q = (1 - (ζ : ℝ)) * f q + (ζ : ℝ) * g q := by
      dsimp [columnHeatRow, f, g, columnRow]
      have hi : i.val < D.N ∨ i.val = D.N := by omega
      obtain h | h := hi
      · simp only [h, ite_true, (show i.val ≠ D.N from h.ne), ite_false]
        ring
      · simp only [h, lt_irrefl, ite_true, ite_false]
        have he := (div_eq_iff hSpeed.ne').1 (formula q).symm
        linear_combination -(ζ : ℝ) * he
    rw [funext eq]
    refine ⟨by simp [fzero, hg₀], fun p q hpq => add_le_add
      (mul_le_mul_of_nonneg_left (fmono hpq) (sub_nonneg.mpr ζ.property.2))
      (mul_le_mul_of_nonneg_left (hg hpq) ζ.property.1), ?_⟩
    exact ⟨_, ((lipschitzWith_smul (β := ℝ) (1-(ζ : ℝ))).comp fLip).add
      ((lipschitzWith_smul (β := ℝ) (ζ : ℝ)).comp hgL)⟩

private theorem measurable_expectedSelfOverlapV6 (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable

private theorem measurable_pairClipV6 (D : Trial) (hρ : 0 < D.ρ)
    (spin : JointSpinVersionStatement) :
    Measurable (fun z : Level × Sample D => pairClip D z.1 z.2) := by
  have hSpin := (spin D hρ).1
  have hMean := (measurable_expectedSelfOverlapV6 D).comp
    (measurable_fst : Measurable (Prod.fst : Level × Sample D → Level))
  unfold pairClip
  apply Finset.measurable_sum
  intro σ _
  apply Finset.measurable_sum
  intro τ _
  exact ((hSpin σ).mul (hSpin τ)).mul (measurable_const.max
    (measurable_const.min (measurable_const.sub hMean)))

private theorem measurable_clipMeanV6 (D : Trial) (hρ : 0 < D.ρ) (spin : JointSpinVersionStatement) :
    Measurable (clipMean D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact (measurable_pairClipV6 D hρ spin).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_sectionPairingV6 {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (P : Measure B) [IsFiniteMeasure P] {f g : A × B → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun pq : A × A => ∫ z, f (pq.1,z) * g (pq.2,z) ∂P) := by
  have fst : Measurable (fun z : (A × A) × B => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have snd : Measurable (fun z : (A × A) × B => (z.1.2, z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have h := (hf.comp fst).mul (hg.comp snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

private theorem measurable_centeredSelfV6 (D : Trial) :
    Measurable (Function.uncurry (centeredSelf D)) :=
  (QuantitativeFollowup.measurable_uncurry_vectorSelfOverlap D.profile.val D.β
    (oldTime D) (oldTimeBound D)).sub
      ((measurable_expectedSelfOverlapV6 D).comp measurable_fst)

private theorem measurable_projectedClipV6 (D : Trial) (hρ : 0 < D.ρ)
    (spin : JointSpinVersionStatement) :
    Measurable (Function.uncurry (projectedClip D)) :=
  (measurable_pairClipV6 D hρ spin).sub ((measurable_clipMeanV6 D hρ spin).comp measurable_fst)

private theorem measurable_clippedCovarianceV6 (D : Trial) (hρ : 0 < D.ρ)
    (spin : JointSpinVersionStatement) :
    Measurable (fun pq : Level × Level => clippedCovariance D pq.1 pq.2) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact measurable_sectionPairingV6 (physicalLaw D) (measurable_centeredSelfV6 D)
    (measurable_projectedClipV6 D hρ spin)

theorem measurable_columnHeatCovarianceV6 (D : Trial) (ζ : Level) (hρ : 0 < D.ρ)
    (admissible : AdmissibleRow (columnHeatRow D ζ)) (spin : JointSpinVersionStatement)
    (kernel : RowKernelStatement) :
    Measurable (fun pq : Level × Level => columnHeatCovariance D (max pq.1 pq.2) pq.2 ζ) := by
  let Q := fun pq : Level × Level => protectedSchedule (max pq.1 pq.2) pq.2
  have schedule (j : ℕ) : Measurable (fun pq => Q pq j) := by
    match j with
    | 0 => exact measurable_const
    | 1 => exact measurable_fst.max measurable_snd
    | 2 => exact measurable_snd
    | _ + 3 => exact measurable_const
  let law : Kernel (Level × Level) (ColumnSample D) :=
    ⟨fun pq => rawLaw (columnHeatRow D ζ) (Q pq) protectedTree,
      Marked.scheduledRawLaw _ admissible Q schedule protectedTree⟩
  let _ : IsMarkovKernel law := ⟨fun pq => by
    have hQ : Antitone (Q pq) := (Marked.protectedSchedule_antitone_iff _ _).2 (le_max_right _ _)
    exact (kernel _ _ admissible).2.2.2.2.2.2.2 3 (Q pq) protectedTree rfl hQ rfl⟩
  let F := fun z : (Level × Level) × ColumnSample D => columnActive D z.2
  let H := fun z : (Level × Level) × ColumnSample D => columnProtected D z.1.2 z.2
  have hSpins : Measurable (fun z : ColumnSample D => FiniteTerminalGenealogy.spins protectedTree z.2) :=
    (FiniteTerminalGenealogy.measurable_spins protectedTree).comp measurable_snd
  have hF : Measurable F := by
    unfold F columnActive columnProbeSpin
    fun_prop
  have hH : Measurable H := by
    unfold H columnProtected columnOldSpins centeredPairClip clip
    have hMean := measurable_expectedSelfOverlapV6 D
    have hClip := measurable_clipMeanV6 D hρ spin
    fun_prop
  have integrate {f : (Level × Level) × ColumnSample D → ℝ} (hf : Measurable f) :
      Measurable (fun pq => ∫ z, f (pq,z) ∂law pq) :=
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := law)).measurable
  change Measurable (fun pq =>
    (∫ z, F (pq,z) * H (pq,z) ∂law pq) - (∫ z, F (pq,z) ∂law pq) * ∫ z, H (pq,z) ∂law pq)
  exact (integrate (hF.mul hH)).sub ((integrate hF).mul (integrate hH))

theorem pairedSitePhysicalMeasurableV6_of_heat
    (variance : VarianceMapTransportStatement) (rows : Marked.TrialRowsAdmissibleStatement)
    (spin : JointSpinVersionStatement) (kernel : RowKernelStatement)
    (heat : PhysicalColumnFullSiteHeatStatement) :
    PairedSitePhysicalMeasurabilityV6Statement := by
  intro D K tag i E Kext Δ Cw Cg domain
  let π := orderedTest (extractIndexedV2 D E Kext)
  obtain ⟨sectionFive, notOrdinary, hρ, _, _, _, _, _, _, _, pairs, _, _⟩ := domain.1.1
  have clock : VarianceClockGeometry D := by
    have v := variance D K tag sectionFive
    cases tag
    · exact notOrdinary.elim
    · exact v.1
    · exact v.1
  have base := (rows D K tag sectionFive.2.1 sectionFive).2 0
  have heatMeas (ζ : Level) := measurable_columnHeatCovarianceV6 D ζ hρ
    (columnHeatRow_admissibleV6 D ζ clock base) spin kernel
  intro tied
  let preimage : Level × Level → Level × Level := fun z => (if tied then z.2 else z.1, z.2)
  have hPreimage : Measurable preimage := by
    cases tied
    · exact measurable_id
    · exact measurable_snd.prodMk measurable_snd
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc (n : ℕ) : c n ∈ Icc (0 : ℝ) 1 \ {0} := by
    have hpos : 0 < c n := by dsimp [c]; positivity
    have hle : c n ≤ 1 := by
      apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨⟨hpos.le, hle⟩, hpos.ne'⟩
  have hcLimit : Tendsto c atTop (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hc⟩
  let price := fun p q => incidentVariance D / (2 * (D.N : ℝ)) *
    ∑ j : Fin D.N, deriv (deriv (fun t => columnCovariance D p q (columnDirection j t))) 0
  let approx := fun n z =>
    (columnHeatCovariance D (max (preimage z).1 (preimage z).2) (preimage z).2 (sourceParameter (c n)) -
      columnHeatCovariance D (max (preimage z).1 (preimage z).2) (preimage z).2 (sourceParameter 0)) / c n
  have hTrace : AEStronglyMeasurable (fun z => price (preimage z).1 (preimage z).2) π := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := approx)
    · intro n
      exact ((((heatMeas (sourceParameter (c n))).comp hPreimage).sub
        ((heatMeas (sourceParameter 0)).comp hPreimage)).div_const (c n)).aestronglyMeasurable
    · filter_upwards [pairs] with z hz
      have hLate : (preimage z).1 ∈ freeSupport D ∩ physicalInterior := by
        cases tied
        · exact hz.1
        · exact hz.2.1
      have hOrder : (preimage z).2 ≤ (preimage z).1 := by
        cases tied
        · exact hz.2.2.1.le
        · exact le_rfl
      have d := heat D K tag sectionFive (preimage z).1 (preimage z).2 hLate hz.2.1 hOrder
      have step := (hasDerivWithinAt_iff_tendsto_slope.1 d).comp hcLimit
      simpa only [Function.comp_def, slope_def_field, sub_zero, sourceParameter, approx, price,
        max_eq_left hOrder] using step
  have hCov := (measurable_clippedCovarianceV6 D hρ spin).comp hPreimage
  have hWeight := nonreservedResponseWeight_measurableV3 variance domain
  have hMeas := hWeight.aestronglyMeasurable.mul
    (hCov.aestronglyMeasurable.sub (aestronglyMeasurable_const.mul hTrace :
      AEStronglyMeasurable (fun z => (((D.N : ℝ) - 1) / (D.N : ℝ)) *
        price (preimage z).1 (preimage z).2) π))
  refine hMeas.congr (ae_of_all _ fun z => ?_)
  let p := (preimage z).1
  let q := z.2
  let g := responseFactor D * imageMultiplier D (varianceMap D p)
  let R := (((D.N : ℝ) - 1) / (D.N : ℝ)) * price p q
  change responseWeight D z * (clippedCovariance D p q - R) =
    responseWeight D z * ((1-g) * clippedCovariance D p q - (R - g * clippedCovariance D p q))
  ring

end SKUpper
