module
public import SKUpper.Assemblies.III.OriginalThermalSquaresV6
public import SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6
public import SKUpper.Assemblies.III.OriginalThermalRankSumsV6
public import SKUpper.Assemblies.III.PairedProtectedClipCenterV5
public import SKUpper.Assemblies.III.CrossedReusePhysical
public import SKUpper.Marked.SourceBindingV2
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper
private theorem enteringSelf_eq_norm_sq (D : Trial) (q : Level)
    (g : Couplings D.N) (x : Fin D.N → ℝ) :
    enteringSelf D q g x =
      ‖vectorMeasureGradient D.profile.val D.β (oldTime D) q (g, 0) (WithLp.toLp 2 x)‖^2 /
        (D.N : ℝ) := by
  rw [enteringSelf, EuclideanSpace.real_norm_sq_eq]

open QuantitativePaper in
theorem enteringSelf_abs_le_oneV6 (D : Trial) (q : Level)
    (g : Couplings D.N) (x : Fin D.N → ℝ) : |enteringSelf D q g x| ≤ 1 := by
  rw [enteringSelf_eq_norm_sq, abs_of_nonneg (by positivity),
    div_le_one₀ (Nat.cast_pos.mpr D.positiveSize)]
  calc
    _ ≤ (Real.sqrt (D.N : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D)
        q (g,0) (WithLp.toLp 2 x)) 2
    _ = _ := Real.sq_sqrt (Nat.cast_nonneg _)

open QuantitativePaper in
private theorem overlap_abs_le_one (D : Trial) (σ τ : Configuration D.N) :
    |overlap D.N σ τ| ≤ 1 := by
  have hN : (D.N : ℝ) ≠ 0 := (Nat.cast_pos.mpr D.positiveSize).ne'
  unfold overlap
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (D.N : ℝ))]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq
    (by simp [abs_mul, Paper.abs_spinSign, hN])

open QuantitativePaper in
theorem physicalSummand_thermalSquare_integrableV6 {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) (ab : Fin X.arity × Fin X.arity) (j : Fin 3) :
    Integrable (fun y => (physicalPairPart D X.history.original ab y.1
      y.2.1 (y.2.2 j) .thermal)^2) (physicalSummandLaw D X 2 3) := by
  let G := X.history.original
  let type := ObservedTreeSample D.N X.arity 3
  let P := physicalSummandLaw D X 2 3
  let _ : IsProbabilityMeasure P :=
    Marked.observedTreeLaw_probability _ _ _ _
      ((Marked.normalizedRowLawsV3.1 D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
        G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  let sp (i : Fin X.arity) : type → Configuration D.N := fun y => y.2.1 i
  let fld : type → (Fin D.N → ℝ) := fun y => y.2.2 j
  have hsp (i : Fin X.arity) : Measurable (sp i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hf : Measurable fld := (measurable_pi_apply j).comp measurable_snd.snd
  have hO := (measurable_of_finite
    (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)).comp
      ((hsp ab.1).prodMk (hsp ab.2))
  have hSelf := (measurable_enteringSelf_uncurry D (pairMeet G ab)).comp (measurable_fst.prodMk hf)
  apply (integrable_const (μ := P) (4 : ℝ)).mono'
    ((hO.sub hSelf).pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  let r := physicalPairPart D G ab y.1 y.2.1 (y.2.2 j) .thermal
  have hr : |r| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [overlap_abs_le_one D (sp ab.1 y) (sp ab.2 y),
      enteringSelf_abs_le_oneV6 D (pairMeet G ab) y.1 (fld y)])
  change ‖r ^ 2‖ ≤ 4
  rw [Real.norm_eq_abs, abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans_eq (by norm_num)

private theorem signedMesh_nonneg (D : Trial) : 0 ≤ signedMesh D :=
  Real.rpow_nonneg (Nat.cast_nonneg D.N) _

private theorem absClip_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : |clip T x| ≤ T :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clipMean_abs_leV6 (D : Trial) (q : Level) : |clipMean D q| ≤ signedMesh D := by
  let _ : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let _ : IsProbabilityMeasure ((replicaLaw D q).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  rw [clipMean_eq_replicaLawV5]
  change |∫ z, clip (signedMesh D) _ ∂(replicaLaw D q).map Prod.snd| ≤ _
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (replicaLaw D q).map Prod.snd)
      (C := signedMesh D) (f := fun p => clip (signedMesh D)
        (overlap D.N p.1 p.2 - expectedSelfOverlap D q))
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using absClip_le (signedMesh_nonneg D) _)

private theorem protectedValue_abs_leV6 {D : Trial} {H : HistoryTree 4} (q : Level)
    (X : ConnectedSummand H) (σ : Fin X.arity → Configuration D.N) :
    |protectedValue q X σ| ≤ 2 * signedMesh D := by
  change |clip (signedMesh D) _ - clipMean D q| ≤ _
  have hc := absClip_le (signedMesh_nonneg D)
    (overlap D.N (σ (X.original 2)) (σ (X.original 3)) - expectedSelfOverlap D q)
  exact (abs_sub _ _).trans (by linarith only [hc, clipMean_abs_leV6 D q])

private theorem abs_mul_le_half_sq_sum (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

theorem physicalComponent_twoThermals_leV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    let X := A.summand u v
    |physicalComponentMoment (D := D) q X .thermal .thermal .whole| ≤ signedMesh D *
      (physicalThermalSquare D (pairMeet X.history.original X.first) +
        physicalThermalSquare D (pairMeet X.history.original X.second)) := by
  intro X
  let μ := physicalSummandLaw D X 2 3
  let T := signedMesh D
  let F : ObservedTreeSample D.N X.arity 3 → ℝ := fun y => protectedValue q X y.2.1
  let U : ObservedTreeSample D.N X.arity 3 → ℝ := fun y =>
    physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .thermal
  let V : ObservedTreeSample D.N X.arity 3 → ℝ := fun y =>
    physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .thermal
  have hU : Integrable (fun y => U y ^ 2) μ := physicalSummand_thermalSquare_integrableV6 X X.first 1
  have hV : Integrable (fun y => V y ^ 2) μ := physicalSummand_thermalSquare_integrableV6 X X.second 2
  have hfirst : (∫ y, U y ^ 2 ∂μ) = physicalThermalSquare D (pairMeet X.history.original X.first) :=
    physicalSummand_thermalSquare_eqV6 domain hρ X 2 3 1 (A.pair_neV6 u v 1)
  have hsecond : (∫ y, V y ^ 2 ∂μ) = physicalThermalSquare D (pairMeet X.history.original X.second) :=
    physicalSummand_thermalSquare_eqV6 domain hρ X 2 3 2 (A.pair_neV6 u v 2)
  change |∫ y, F y * U y * V y ∂μ| ≤ _
  rw [← hfirst, ← hsecond, ← integral_add hU hV, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((hU.add hV).const_mul T) (.of_forall fun y => ?_))
  change |F y * U y * V y| ≤ T * (U y ^ 2 + V y ^ 2)
  rw [mul_assoc, abs_mul]
  calc
    _ ≤ (2 * T) * ((U y ^ 2 + V y ^ 2) / 2) :=
      mul_le_mul (protectedValue_abs_leV6 q X y.2.1) (abs_mul_le_half_sq_sum _ _)
        (abs_nonneg _) (mul_nonneg (by norm_num) (signedMesh_nonneg D))
    _ = _ := by ring

private abbrev atNamedOriginal (O : TestedOrigin) : Prop := O = .earlier ∨ O = .later

private theorem classifiedParts_five (strict : Bool) (O Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) :
    ProtectedReuseChoiceV2.classifiedParts strict O Q f 5 =
      if atNamedOriginal O ∧ atNamedOriginal Q then f .thermal .thermal .whole else 0 := by
  cases O <;> cases Q <;> cases strict <;>
    simp [ProtectedReuseChoiceV2.classifiedParts, componentClass, atNamedOriginal]

theorem componentClass_five_leV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (hTag : tag ≠ .ordinary)
    {p q : Level} (A : protectedAppendsChoice D p q) (strict : Bool) :
    |componentClassValueWith D q A.val strict 5| ≤
      (137532 * D.β ^ 4 * signedMesh D) * (thermalMoment D p + thermalMoment D q) := by
  let B := thermalMoment D p + thermalMoment D q
  let T := signedMesh D
  have hB : 0 ≤ B := add_nonneg (thermalMoment_nonneg _ _) (thermalMoment_nonneg _ _)
  have hT : 0 ≤ T := signedMesh_nonneg D
  have clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have ht := Marked.trialVarianceTransportV4 D K tag domain.2.2
    cases tag
    · exact (hTag rfl).elim
    · exact ht
    · exact ht
  have htest (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
      (hu : legalMove D A.val.base.skeleton u)
      (hv : legalMove D (u.apply A.val.first).after.skeleton v) :
      let X := A.val.summand u v
      |ProtectedReuseChoiceV2.classifiedParts strict (X.history.testedOrigin X.first)
          (X.history.testedOrigin X.second) (physicalComponentMoment (D := D) q X) 5| ≤ 2*T*B := by
    intro X
    rw [classifiedParts_five]
    split_ifs with h
    · have hl (ab : Fin X.arity × Fin X.arity) (hb : atNamedOriginal (X.history.testedOrigin ab)) :
          physicalThermalSquare D (pairMeet X.history.original ab) ≤ B := by
        have hm := protectedAppend_originalMeetLevelsV6 A u v hu hv ab
        have bound (z : Level) : physicalThermalSquare D z ≤ thermalMoment D z := by
          unfold thermalMoment
          exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
        rcases hb with he | he
        · rw [hm.1 he]
          exact (bound q).trans (le_add_of_nonneg_left (thermalMoment_nonneg _ _))
        · rw [hm.2 he]
          exact (bound p).trans (le_add_of_nonneg_right (thermalMoment_nonneg _ _))
      exact (physicalComponent_twoThermals_leV6 domain hρ q A.val u v).trans (by
        change T * _ ≤ _
        simpa only [← two_mul, mul_left_comm 2 T, mul_assoc] using
          mul_le_mul_of_nonneg_left (add_le_add (hl X.first h.1) (hl X.second h.2)) hT)
    · simp only [abs_zero]
      positivity
  change |sourcePrefactor D true * A.val.integral (fun u v =>
    let X := A.val.summand u v
    scalarSourceCumulant D X 0 1 * ProtectedReuseChoiceV2.classifiedParts strict
      (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
      (physicalComponentMoment (D := D) q X) 5)| ≤ _
  rw [abs_mul]
  calc
    _ ≤ D.β ^ 4 * ((73 * 157) * (6 * (2*T*B))) := by
      refine mul_le_mul (sourcePrefactor_abs_le_beta_four D) ?_ (abs_nonneg _) (by positivity)
      apply connectedAppends_abs_le_legalV6 A.val _ (by positivity)
      intro u hu v hv
      dsimp only
      rw [abs_mul]
      exact mul_le_mul (scalarSourceCumulant_abs_le Marked.normalizedRowLawsV3.1
        clock.1.2.2.2.2.1.monotone clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1 clock.2 _ 0 1)
        (htest u v hu hv) (abs_nonneg _) (by norm_num)
    _ = _ := by dsimp [T, B]; ring

end SKUpper
