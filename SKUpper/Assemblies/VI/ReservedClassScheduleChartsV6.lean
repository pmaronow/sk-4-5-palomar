module
public import SKUpper.Statements.VI.ReservedClassScheduleChartsV6
public import SKUpper.Assemblies.VI.ReservedClassPhysicalScheduleV5
public import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5
public import SKUpper.Statements.III.RetainedStemLawV2
public import SKUpper.Statements.II.VarianceMapTransport
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import SKUpper.Assemblies.II.SpinCovarianceProcess
import SKUpper.Proofs.III.RetainedStemRestartContinuityV2
import SKUpper.W.K_S_SpinCovarianceProcessStatement_1_fe0c2b5bdc95.Main

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper QuantitativeFollowup

set_option maxHeartbeats 300000

private theorem expectedSelfOverlap_measurableV6 (D : Trial) :
    Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable

private theorem receivingSpinWeight_measurableV6 (D : Trial) (hρ : 0 < D.ρ)
    (continuity : RetainedStemRestartContinuityV2Statement) (σ : Configuration D.N) :
    Measurable (fun z : Level × Couplings D.N × (Fin D.N → ℝ) =>
      (receivingSpinKernel D z.1 z.2.1 z.2.2).real {σ}) := by
  let f (qx : Level × (Fin D.N → ℝ)) (g : Couplings D.N) :=
    (receivingSpinKernel D qx.1 g qx.2).real {σ}
  have hM : Measurable (Function.uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable (u := f)
    · intro g
      exact continuity D hρ g {σ} (measurableSet_singleton _)
    · intro qx
      let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) qx.1
      have read : Measurable (fun g : Couplings D.N =>
          (((g,0), WithLp.toLp 2 qx.2) : VectorState D.N)) :=
        (measurable_id.prodMk measurable_const).prodMk measurable_const
      simpa only [f, receivingSpinKernel, K, Measure.real, Function.comp_def] using
        ((K.measurable_coe (measurableSet_singleton σ)).comp read).ennreal_toReal
  have read : Measurable (fun z : Level × Couplings D.N × (Fin D.N → ℝ) =>
      ((z.1, z.2.2), z.2.1)) :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  simpa only [f, Function.uncurry, Function.comp_def] using hM.comp read

theorem reservedClipMean_measurableV6 (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (clipMean D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hc (σ τ : Configuration D.N) : Measurable (fun z : Level × Sample D =>
      clip (endpointWidth D.N) (overlap D.N σ τ - expectedSelfOverlap D z.1)) :=
    measurable_const.max (measurable_const.min
      (measurable_const.sub ((expectedSelfOverlap_measurableV6 D).comp measurable_fst)))
  have spin := (jointSpinVersion_of_shiftedRestart shiftedRestartSpinContinuity_of_deps D hρ).1
  have hp : Measurable (Function.uncurry (pairClip D)) :=
    Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ =>
      ((spin σ).mul (spin τ)).mul (hc σ τ)
  exact hp.stronglyMeasurable.integral_prod_right'.measurable

private theorem jointEnteringSelf_measurableV6 (D : Trial) :
    Measurable (fun z : Level × Couplings D.N × (Fin D.N → ℝ) => enteringSelf D z.1 z.2.1 z.2.2) := by
  let s (z : Level × Couplings D.N × (Fin D.N → ℝ)) : Level × VectorParameter D.N :=
    (z.1, (z.2.1,0), WithLp.toLp 2 z.2.2)
  have hs : Measurable s := measurable_fst.prodMk
    ((measurable_snd.fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 _).comp measurable_snd.snd))
  have hm := (measurable_vectorMeasureGradient D.profile.val D.β (oldTime D) (oldTimeBound D)).comp hs
  unfold enteringSelf
  simp only [← EuclideanSpace.real_norm_sq_eq]
  exact (hm.norm.pow_const 2).div_const _

private theorem jointCenteredPairClip_measurableV6 (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Configuration D.N × Configuration D.N =>
      centeredPairClip D z.1 z.2.1 z.2.2) := by
  have hover := (measurable_of_finite (fun z : Configuration D.N × Configuration D.N =>
    overlap D.N z.1 z.2)).comp (measurable_snd :
      Measurable (Prod.snd : Level × Configuration D.N × Configuration D.N → _))
  have hmean : Measurable (fun z : Level × Configuration D.N × Configuration D.N =>
      expectedSelfOverlap D z.1) := (expectedSelfOverlap_measurableV6 D).comp measurable_fst
  have hclip : Measurable (fun z : Level × Configuration D.N × Configuration D.N =>
      clipMean D z.1) := (reservedClipMean_measurableV6 D hρ).comp measurable_fst
  exact (measurable_const.max (measurable_const.min (hover.sub hmean))).sub hclip

private theorem jointEnteringClip_measurableV6 (D : Trial) (hρ : 0 < D.ρ)
    (continuity : RetainedStemRestartContinuityV2Statement) :
    Measurable (fun z : Level × Couplings D.N × (Fin D.N → ℝ) => enteringClip D z.1 z.2.1 z.2.2) := by
  have center (σ τ : Configuration D.N) : Measurable (fun z : Level × Couplings D.N × (Fin D.N → ℝ) =>
      centeredPairClip D z.1 σ τ) := by
    have read : Measurable (fun z : Level × Couplings D.N × (Fin D.N → ℝ) => (z.1, σ, τ)) :=
      measurable_fst.prodMk measurable_const
    simpa only [Function.comp_def] using (jointCenteredPairClip_measurableV6 D hρ).comp read
  change Measurable (fun z : Level × Couplings D.N × (Fin D.N → ℝ) =>
    ∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
      (receivingSpinKernel D z.1 z.2.1 z.2.2).real {σ} *
        (receivingSpinKernel D z.1 z.2.1 z.2.2).real {τ} * centeredPairClip D z.1 σ τ)
  exact Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ =>
    ((receivingSpinWeight_measurableV6 D hρ continuity σ).mul
      (receivingSpinWeight_measurableV6 D hρ continuity τ)).mul (center σ τ)

def reservedClassSchedulePathV6 {k : ℕ} (original : Fin 4 → Fin k)
    (first second : Fin k × Fin k) (j : Fin 3) : Fin k :=
  if j = 0 then original 2 else if j = 1 then first.1 else second.1

def reservedClassScheduleMarksV6 {k : ℕ} (G : OriginalTree k) (original : Fin 4 → Fin k)
    (first second : Fin k × Fin k) (j : Fin 3) : Level :=
  if j = 0 then pairMeet G (original 2,original 3)
  else if j = 1 then pairMeet G first else pairMeet G second

def reservedClassPhysicalTestV6 (D : Trial) {k : ℕ} (G : OriginalTree k)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k) (q : Level)
    (a b : OverlapPart) (p : ProtectedPart) (y : ObservedTreeSample D.N k 3) : ℝ :=
  let whole := centeredPairClip D q (y.2.1 (original 2)) (y.2.1 (original 3))
  let projected := enteringClip D q y.1 (y.2.2 0)
  let protectedPart := match p with
    | .whole => whole
    | .projected => projected
    | .privateResidual => whole - projected
  protectedPart * physicalPairPart D G first y.1 y.2.1 (y.2.2 1) a *
    physicalPairPart D G second y.1 y.2.1 (y.2.2 2) b

def reservedClassPhysicalOnScheduleV6 (D : Trial) {k : ℕ} (G : OriginalTree k)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k) (q : Level)
    (a b : OverlapPart) (p : ProtectedPart) : ℝ :=
  ∫ y, reservedClassPhysicalTestV6 D G original first second q a b p y
    ∂observedTreeLaw (physicalRow D) G
      (reservedClassSchedulePathV6 original first second) (reservedClassScheduleMarksV6 G original first second)

theorem measurable_reservedClassPhysicalOnScheduleV6 {I : Type} [MeasurableSpace I]
    (D : Trial) (hρ : 0 < D.ρ) (rows : RowKernelStatement)
    (continuity : RetainedStemRestartContinuityV2Statement)
    {d k : ℕ} (T : FiniteTerminalGenealogy d) (labels : Fin k ≃ SpinAddress T)
    (schedule : I → ℕ → Level) (measured : ∀ j, Measurable (fun i => schedule i j))
    (valid : ∀ i, Antitone (schedule i) ∧ schedule i 0 = 1 ∧ schedule i d = 0)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k)
    (q : I → Level) (hq : Measurable q) (a b : OverlapPart) (p : ProtectedPart) :
    Measurable (fun i => reservedClassPhysicalOnScheduleV6 D ⟨d,T,schedule i,valid i,labels⟩
      original first second (q i) a b p) := by
  let G (i : I) : OriginalTree k := ⟨d,T,schedule i,valid i,labels⟩
  let Ω := I × ObservedTreeSample D.N k 3
  have meet (ab : Fin k × Fin k) : Measurable (fun i => pairMeet (G i) ab) :=
    measured (observationCommonLevel T (labels ab.1) (labels ab.2))
  have marks (j : Fin 3) : Measurable (fun i => reservedClassScheduleMarksV6 (G i) original first second j) := by
    unfold reservedClassScheduleMarksV6
    split
    · exact meet _
    · split
      · exact meet _
      · exact meet _
  let Z (u : Ω) := reservedClassPhysicalTestV6 D (G u.1) original first second (q u.1) a b p u.2
  have hLevel : Measurable (fun u : Ω => q u.1) := hq.comp measurable_fst
  have hSpin (j : Fin k) : Measurable (fun u : Ω => u.2.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.fst
  have whole : Measurable (fun u : Ω => centeredPairClip D (q u.1) (u.2.2.1 (original 2))
      (u.2.2.1 (original 3))) := by
    simpa only [Function.comp_def] using (jointCenteredPairClip_measurableV6 D hρ).comp
      (hLevel.prodMk ((hSpin _).prodMk (hSpin _)))
  have field (j : Fin 3) : Measurable (fun u : Ω => u.2.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.snd
  have proj : Measurable (fun u : Ω => enteringClip D (q u.1) u.2.1 (u.2.2.2 0)) := by
    simpa only [Function.comp_def] using (jointEnteringClip_measurableV6 D hρ continuity).comp
      (hLevel.prodMk (measurable_snd.fst.prodMk (field 0)))
  have part (ab : Fin k × Fin k) (j : Fin 3) (c : OverlapPart) :
      Measurable (fun u : Ω => physicalPairPart D (G u.1) ab u.2.1 u.2.2.1 (u.2.2.2 j) c) := by
    have atMeet : Measurable (fun u : Ω => pairMeet (G u.1) ab) := (meet ab).comp measurable_fst
    have s := (jointEnteringSelf_measurableV6 D).comp
      (atMeet.prodMk (measurable_snd.fst.prodMk (field j)))
    have mean := (expectedSelfOverlap_measurableV6 D).comp atMeet
    have o := (measurable_of_finite (fun st : Configuration D.N × Configuration D.N =>
      overlap D.N st.1 st.2)).comp ((hSpin ab.1).prodMk (hSpin ab.2))
    cases c <;> simp only [physicalPairPart]
    · exact s.sub mean
    · exact o.sub s
  have hZ : Measurable Z := by
    cases p <;> simp only [Z, reservedClassPhysicalTestV6]
    · exact (whole.mul (part first 1 a)).mul (part second 2 b)
    · exact (proj.mul (part first 1 a)).mul (part second 2 b)
    · exact (((whole.sub proj).mul (part first 1 a)).mul (part second 2 b))
  unfold reservedClassPhysicalOnScheduleV6
  exact measurable_observedTreeIntegralOnScheduleV5 (physicalRow D) (physicalSourceRow_admissible D)
    rows T labels schedule measured valid (reservedClassSchedulePathV6 original first second)
    (fun i => reservedClassScheduleMarksV6 (G i) original first second) marks Z hZ

private def classScheduleScalarPairsV6 {k : ℕ} (original : Fin 4 → Fin k)
    (first second : Fin k × Fin k) : Fin 3 → Fin k × Fin k
  | 0 => (original 0, original 1)
  | 1 => first
  | _ => second

private theorem classScheduleScalar_eq_actualV6 {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) {k : ℕ} (G : OriginalTree k) (original : Fin 4 → Fin k)
    (first second : Fin k × Fin k) (h : X.arity = k)
    (ht : (cast (congrArg OriginalTree h) X.history.original : OriginalTree k) = G)
    (ho : ∀ i, Fin.cast h (X.original i) = original i)
    (hf : (Fin.cast h X.first.1,Fin.cast h X.first.2) = first)
    (hs : (Fin.cast h X.second.1,Fin.cast h X.second.2) = second) :
    scalarSourceCumulant D X 0 1 =
      reservedScalarCumulantOnScheduleV5 D G.tree G.level (fun j =>
        let ab := classScheduleScalarPairsV6 original first second j
        (G.labels ab.1, G.labels ab.2)) := by
  subst k
  have ht' : X.history.original = G := by simpa using ht
  have ho' : X.original = original := funext (by simpa using ho)
  have hf' : X.first = first := by simpa using hf
  have hs' : X.second = second := by simpa using hs
  rw [scalarSourceCumulant_eq_scheduleV5, ht', ← ho', ← hf', ← hs']
  rfl

private theorem classSchedulePhysical_eq_actualV6 {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) {k : ℕ} (G : OriginalTree k) (original : Fin 4 → Fin k)
    (first second : Fin k × Fin k) (h : X.arity = k)
    (ht : (cast (congrArg OriginalTree h) X.history.original : OriginalTree k) = G)
    (ho : ∀ i, Fin.cast h (X.original i) = original i)
    (hf : (Fin.cast h X.first.1,Fin.cast h X.first.2) = first)
    (hs : (Fin.cast h X.second.1,Fin.cast h X.second.2) = second)
    (q : Level) (a b : OverlapPart) (p : ProtectedPart) :
    physicalComponentMoment (D := D) q X a b p =
      reservedClassPhysicalOnScheduleV6 D G original first second q a b p := by
  subst k
  have ht' : X.history.original = G := by simpa using ht
  have ho' : X.original = original := funext (by simpa using ho)
  have hf' : X.first = first := by simpa using hf
  have hs' : X.second = second := by simpa using hs
  rw [← ht', ← ho', ← hf', ← hs']
  cases p <;> rfl

namespace ReservedClassScheduleRowV6

variable {D : Trial} {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
  {r : ReservedClassReadoutV5} (row : ReservedClassScheduleRowV6 D P r)

theorem measurable_scalar (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable (fun y : row.domain => scalarSourceCumulant D (row.source y).reservedSummand 0 1) := by
  have h := measurable_reservedScalarCumulantOnScheduleV5 D scalar variance row.tree row.time row.measured
    (fun j => let ab := classScheduleScalarPairsV6 row.original row.first row.second j
      (row.labels ab.1,row.labels ab.2))
  convert h using 1
  funext y
  obtain ⟨e, ht, ho, hf, hs⟩ := row.actual y
  exact classScheduleScalar_eq_actualV6 _ ⟨row.depth,row.tree,row.time y,row.valid y,row.labels⟩
    _ _ _ e ht ho hf hs

theorem measurable_physical (hρ : 0 < D.ρ) (rows : RowKernelStatement)
    (continuity : RetainedStemRestartContinuityV2Statement) :
    Measurable (fun y : row.domain => physicalComponentMoment (D := D) y.val.1.2
      (row.source y).reservedSummand row.key.leftPart row.key.rightPart row.key.protectedPart) := by
  have hq : Measurable (fun y : row.domain => y.val.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)
  have h := measurable_reservedClassPhysicalOnScheduleV6 D hρ rows continuity row.tree row.labels
    row.time row.measured row.valid row.original row.first row.second _ hq
    row.key.leftPart row.key.rightPart row.key.protectedPart
  convert h using 1
  funext y
  obtain ⟨e, ht, ho, hf, hs⟩ := row.actual y
  exact classSchedulePhysical_eq_actualV6 _ ⟨row.depth,row.tree,row.time y,row.valid y,row.labels⟩
    _ _ _ e ht ho hf hs _ _ _ _

end ReservedClassScheduleRowV6

namespace ReservedClassScheduleChartsV6

variable {D : Trial} {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
  (charts : ReservedClassScheduleChartsV6 D P)

theorem row_domainFacts (r : ReservedClassReadoutV5) (j : Fin (charts.count r)) :
    MeasurableSet (charts.row r j).domain ∧ (charts.row r j).domain ⊆ (charts.row r j).key.occupied P r := by
  let row := charts.row r j
  obtain ⟨part, eq⟩ := charts.partition r row.key
  have hd : part.piece j = row.domain := by simpa only [row, dite_true] using eq j
  refine ⟨hd ▸ part.measurable_piece j, ?_⟩
  intro y hy
  have hm : y ∈ part.piece j := by rwa [hd]
  exact (part.covers y).mp ⟨j, hm⟩

def toV5 {π : Measure (Level × Level)} (hρ : 0 < D.ρ) (rows : RowKernelStatement)
    (continuity : RetainedStemRestartContinuityV2Statement)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (exhausted : charts.Exhausted π) : ReservedClassRankChartsV5 D π P where
  count := charts.count
  row r j :=
    let row := charts.row r j
    let geometry := charts.row_domainFacts r j
    ⟨row.key, row.domain, geometry.1, geometry.2, row.source, row.source_eq, row.measurableCoefficient,
      row.measurable_scalar scalar variance, row.measurable_physical hρ rows continuity⟩
  partition := charts.partition
  exhausted := exhausted

end ReservedClassScheduleChartsV6

private theorem reservedClassScalarDataV6 (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) :
    AdmissibleRow (responseScalarRow D) ∧ Measurable (varianceMap D) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, mass.2.1,
      fun _ => le_rfl, fun _ => ?_⟩
    have hSub : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
    refine ⟨by simp [responseScalarRow], fun _ _ h => mul_le_mul_of_nonneg_left h clock.2.2.1.le, ?_⟩
    exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hSub⟩
  · obtain ⟨e, he⟩ := clock.2.2.2.1
    rw [show varianceMap D = (fun q => e q) from funext fun q => (he q).symm]
    exact e.continuous.measurable

theorem reservedClassReadoutChartCoverV5_of_scheduleV6
    (rows : RowKernelStatement) (continuity : RetainedStemRestartContinuityV2Statement)
    (variance : VarianceMapTransportStatement)
    (geometry : ReservedClassReadoutScheduleGeometryV6Statement)
    (exhaustion : ReservedClassReadoutScheduleExhaustionV6Statement) :
    ReservedClassReadoutChartCoverV5Statement := by
  intro D K i E precision X test nonzero B exterior
  obtain ⟨P,⟨charts⟩⟩ := geometry D K i E precision X test nonzero B exterior
  have hExhaust := exhaustion D K i E precision X test nonzero B exterior P charts
  have clocks : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    rcases test.2.2.2 with hard | middle
    · exact variance D K .hard hard.1
    · exact variance D K .middle middle.1
  obtain ⟨scalar, measured⟩ := reservedClassScalarDataV6 D clocks.1 clocks.2
  exact ⟨P, ⟨charts.toV5 clocks.1.1.1 rows continuity scalar measured hExhaust⟩⟩

theorem reservedClassReadoutChartCoverV5_of_nativeScheduleV6
    (rows : RowKernelStatement) (variance : VarianceMapTransportStatement)
    (geometry : ReservedClassReadoutScheduleGeometryV6Statement)
    (exhaustion : ReservedClassReadoutScheduleExhaustionV6Statement) :
    ReservedClassReadoutChartCoverV5Statement :=
  reservedClassReadoutChartCoverV5_of_scheduleV6 rows retainedStemRestartContinuityV2 variance geometry exhaustion

end SKUpper
