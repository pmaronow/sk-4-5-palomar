module
public import SKUpper.Assemblies.III.ReservedClassSevenNative
public import SKUpper.Statements.III.ReceiveProjectionKernels
import all SKUpper.Assemblies.III.ReservedClassSevenNative

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup

namespace SKUpper.ReservedClassSeven

private theorem enteringSelf_range (D : Trial) (q : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : 0 ≤ enteringSelf D q g x ∧ enteringSelf D q g x ≤ 1 := by
  let G := vectorMeasureGradient D.profile.val D.β (oldTime D) q (g,0) (WithLp.toLp 2 x)
  have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hG := norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (g,0) (WithLp.toLp 2 x)
  change 0 ≤ (∑ i, (G i)^2) / (D.N : ℝ) ∧ (∑ i, (G i)^2) / (D.N : ℝ) ≤ 1
  refine ⟨by positivity, (div_le_one hn).2 ?_⟩
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hG).trans_eq (Real.sq_sqrt hn.le)

private theorem prefix_abs_le_one (D : Trial) {k : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (g : Couplings D.N) (σ : Fin k → Configuration D.N)
    (x : Fin D.N → ℝ) : |physicalPairPart D G ab g σ x .prefix| ≤ 1 := by
  have hm := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) (pairMeet G ab)
  change 0 ≤ expectedSelfOverlap D (pairMeet G ab) ∧ expectedSelfOverlap D (pairMeet G ab) ≤ 1 at hm
  have hS := enteringSelf_range D (pairMeet G ab) g x
  change |enteringSelf D (pairMeet G ab) g x - expectedSelfOverlap D (pairMeet G ab)| ≤ 1
  exact abs_le.mpr ⟨by linarith [hS.1, hm.2], by linarith [hS.2, hm.1]⟩

theorem reservedWholeSlot_abs_leV6 {D : Trial} {H : HistoryTree 4} (a : ℝ) (ha : 0 ≤ a)
    (q : Level) (X : ConnectedSummand H) (originalFirst : Bool)
    (y : ObservedTreeSample D.N X.arity 3) :
    |reservedWholeSlot (D := D) a q X originalFirst y| ≤ 2 * endpointWidth D.N := by
  let G := X.history.original
  let b := enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q
  let c := if originalFirst then physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) .prefix
    else physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) .prefix
  have hc : |c| ≤ 1 := by
    cases originalFirst
    · exact prefix_abs_le_one D G X.second y.1 y.2.1 (y.2.2 2)
    · exact prefix_abs_le_one D G X.first y.1 y.2.1 (y.2.2 1)
  have hT : 0 ≤ endpointWidth D.N := endpointWidth_nonneg' D
  have hclip : |clip (2 * |b| + a) c| ≤ 1 :=
    (abs_clip_le_input (by positivity) c).trans hc
  change |clip (endpointWidth D.N) b * clip (2 * |b| + a) c - clipMean D q * c| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (abs_clip_le_radius hT b) hclip (abs_nonneg _) hT
  have h2 := mul_le_mul (abs_clipMean_le_radius D q) hc (abs_nonneg _) hT
  linarith only [h1, h2]

theorem unusedThermal_moment_zeroV6
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    {D : Trial} (hρ : 0 < D.ρ) {a : ℝ} (ha : 0 ≤ a) {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a false r B)
    {S : Set (ReservedActualLabels r)} (unused : P.UnusedThermalOn S)
    (part : P.freshPart = .thermal) {z : ReservedActualLabels r}
    (hz : z ∈ S) (hocc : z ∈ P.occupied)
    (read : AEMeasurable (P.readout ⟨z,hocc⟩) (physicalSummandLaw D (P.summand ⟨z,hocc⟩) 2 3)) :
    (∫ x, x.2.1 * x.2.2 ∂P.observations z) = 0 := by
  let y : P.occupied := ⟨z,hocc⟩
  let X := P.summand y
  let Ω := ObservedTreeSample D.N X.arity 3
  let ambient : MeasurableSpace Ω := inferInstance
  let fresh := P.freshPair y
  let w : Fin 3 := if P.originalFirst then 2 else 1
  let state := fun x : Ω => (x.1, x.2.2 w)
  let past := MeasurableSpace.comap state inferInstance
  let kept := past ⊔ MeasurableSpace.comap
    (fun x : Ω => (P.retains y x, (P.readout y x).2.1)) inferInstance
  let _ : MeasurableSpace Ω := ambient
  obtain ⟨Q, hQ, kernel⟩ := unused z hz hocc
  change @CompatibleContinuation Ω (Configuration D.N × Configuration D.N)
    ambient _ Q past kept
    (fun x : Ω => (x.2.1 fresh.1, x.2.1 fresh.2))
    (fun x : Ω => receivingPairKernel D (pairMeet X.history.original fresh) x.1 (x.2.2 w)) at kernel
  let F : ReceivingSubfields Ω := ⟨past, past, kept⟩
  have stateMeas : Measurable[past] state := Measurable.of_comap_le le_rfl
  have wholeMeas : Measurable[kept] (fun x : Ω => (P.readout y x).2.1) :=
    ((Measurable.of_comap_le le_sup_right :
      Measurable[kept] (fun x : Ω => (P.retains y x, (P.readout y x).2.1)))).snd
  have bound (x : Ω) : |(P.readout y x).2.1| ≤ 4 * endpointWidth D.N := by
    let U := reservedWholeSlot (D := D) a z.1.2 X P.originalFirst
    have hU (s) : |U s| ≤ 2 * endpointWidth D.N :=
      reservedWholeSlot_abs_leV6 a ha _ X _ s
    have hm : |∫ s, U s ∂physicalSummandLaw D X 2 3| ≤ 2 * endpointWidth D.N := by
      rw [← hQ]
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := (Q : Measure Ω)) (f := U)
          (C := 2 * endpointWidth D.N) (Filter.Eventually.of_forall (fun s => by simpa only [Real.norm_eq_abs] using hU s))
    change |U x - ∫ s, U s ∂physicalSummandLaw D X 2 3| ≤ _
    exact (abs_sub _ _).trans (by linarith only [hU x, hm])
  have hres (x : Ω) : (P.readout y x).2.2 =
      overlap D.N (x.2.1 fresh.1) (x.2.1 fresh.2) -
        enteringSelf D (pairMeet X.history.original fresh) x.1 (x.2.2 w) := by
    simp only [ReservedActualTerm.readout, reservedReplacementPair, part, fresh, w, X,
      ReservedActualTerm.freshPair, physicalPairPart]
  have hcond := (unary D hρ Ω Q F le_rfl (pairMeet X.history.original fresh)
    Prod.fst (fun x : Ω => x.2.2 w) (fun x : Ω => (x.2.1 fresh.1,x.2.1 fresh.2))
    stateMeas.fst stateMeas.snd kernel).2.2 _ _ wholeMeas bound
  have heq : (fun x : Ω => (P.readout y x).2.1 * (P.readout y x).2.2) =
      fun x : Ω => (P.readout y x).2.1 * (overlap D.N (x.2.1 fresh.1) (x.2.1 fresh.2) -
        enteringSelf D (pairMeet X.history.original fresh) x.1 (x.2.2 w)) :=
    funext fun x => congrArg (fun t => (P.readout y x).2.1 * t) (hres x)
  have result :
      (∫ x : Ω, (P.readout y x).2.1 * (P.readout y x).2.2 ∂(Q : Measure Ω)) = 0 := by
    rw [heq]
    exact (integral_condExp (m := past) (kernel.1.trans kernel.2.1)).symm.trans
      ((integral_congr_ae hcond).trans (by simp))
  unfold ReservedActualTerm.observations
  rw [dite_eq_left hocc]
  let f : B × ℝ × ℝ → ℝ := fun x => x.2.1 * x.2.2
  have hf : Measurable f := measurable_snd.fst.mul measurable_snd.snd
  calc
    _ = ∫ x : Ω, f (P.readout y x) ∂physicalSummandLaw D X 2 3 :=
      integral_map read hf.aestronglyMeasurable
    _ = 0 := by rw [← hQ]; exact result

end SKUpper.ReservedClassSeven
