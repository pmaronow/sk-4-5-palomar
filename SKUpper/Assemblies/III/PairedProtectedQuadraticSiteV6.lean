module
public import SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
public import SKUpper.Assemblies.III.PairedProtectedRestTransportV5
public import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
public import SKUpper.Statements.I.OrdinaryContact
public import SKUpper.Statements.I.PenalizedSlope
import SKUpper.Assemblies.III.PairedSignedPartition
import SKUpper.Marked.Clocks
import SKUpper.Marked.ComparisonJetMass
import QuantitativeFollowup.VectorMeanMartingale

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped BigOperators ENNReal
namespace SKUpper
open ProtectedReuseChoiceV2

private theorem terminal_not_supported (contact : OrdinaryContactStatement)
    (slope : PenalizedSlopeStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag) : (1 : Level) ∉ freeSupport D := by
  have ⟨hβ, hN, trial⟩ := domain.2.2
  cases tag with
  | ordinary => exact (contact D hN hβ trial.2.1 trial.1).2
  | hard =>
    obtain ⟨_, _, _, hmin⟩ := trial.2.2
    exact (slope.2.1 D _ hmin).2.2.2
  | middle =>
    obtain ⟨_, _, _, hmin⟩ := trial.2.2
    exact (slope.2.1 D _ hmin).2.2.2

private theorem supported_mean (D : Trial) (q : Level) (hq : q = 0 ∨ q ∈ freeSupport D)
    (hterminal : (1 : Level) ∉ freeSupport D) : extendedMean D q = expectedSelfOverlap D q := by
  by_cases hzero : q = 0
  · subst q
    rw [Marked.extendedMean_zero]
    exact (vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).symm
  have hmem : (q : ℝ) ∈ clockAnchors D := Or.inl ⟨q, hq.resolve_left hzero, rfl⟩
  have hq₀ : (q : ℝ) ≠ 0 := fun h => hzero (Subtype.ext h)
  have hq₁ : (q : ℝ) ≠ 1 := by
    intro h
    have heq : q = 1 := Subtype.ext h
    exact hterminal (heq ▸ hq.resolve_left hzero)
  simp only [extendedMean, hmem, ite_true, anchorMean, hq₀, hq₁, ite_false,
    projIcc_of_mem _ q.property]

def PairedSiteWithinMoveAEV6 (D : Trial) {k : ℕ} (H : HistoryTree k)
    (P : WithinMove H.vertices k → Prop) : Prop :=
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  (∀ i j h, P (.oldPair i j h)) ∧ (∀ i, ∀ᵐ a ∂ω, P (.oldFresh i a)) ∧
    (∀ᵐ a ∂ω, ∀ᵐ b ∂ω, P (.separate a b)) ∧
    (∀ᵐ a ∂ω, P (.same a)) ∧ (∀ᵐ a ∂ω, ∀ᵐ w ∂(ν a), P (.branch a w))

private theorem PairedSiteWithinMoveAEV6.mono {D : Trial} {k : ℕ} {H : HistoryTree k}
    {P Q : WithinMove H.vertices k → Prop} (hP : PairedSiteWithinMoveAEV6 D H P) (h : ∀ u, P u → Q u) :
    PairedSiteWithinMoveAEV6 D H Q :=
  ⟨fun i j hn => h _ (hP.1 i j hn), fun i => (hP.2.1 i).mono (fun _ hp => h _ hp),
    hP.2.2.1.mono (fun _ ha => ha.mono (fun _ hp => h _ hp)),
    hP.2.2.2.1.mono (fun _ hp => h _ hp),
    hP.2.2.2.2.mono (fun _ ha => ha.mono (fun _ hp => h _ hp))⟩

private theorem withinMoveIntegral_congr {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F G : WithinMove H.vertices k → ℝ) (h : PairedSiteWithinMoveAEV6 D H (fun u => F u = G u)) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H G := by
  classical
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hold (i j : Fin k) : (if hn : i ≠ j then F (.oldPair i j hn) else 0) =
      (if hn : i ≠ j then G (.oldPair i j hn) else 0) := by
    by_cases hn : i ≠ j <;> simp [hn, h.1]
  have hfresh (i : Fin k) : (∫ a, F (.oldFresh i a) ∂ω) = ∫ a, G (.oldFresh i a) ∂ω :=
    integral_congr_ae (h.2.1 i)
  have hsep : (∫ a, (∫ b, F (.separate a b) ∂ω) ∂ω) = ∫ a, (∫ b, G (.separate a b) ∂ω) ∂ω :=
    integral_congr_ae (h.2.2.1.mono (fun _ hb => integral_congr_ae hb))
  have hsame : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂ω) =
      ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂ω :=
    integral_congr_ae (h.2.2.2.1.mono (fun a ha => congrArg (cdf D (choiceAddress D H.skeleton a).2 * ·) ha))
  have hbranch : (∫ a, (∫ w, F (.branch a w) ∂(ν a)) ∂ω) =
      ∫ a, (∫ w, G (.branch a w) ∂(ν a)) ∂ω :=
    integral_congr_ae (h.2.2.2.2.mono (fun _ hw => integral_congr_ae hw))
  dsimp only [ω, ν] at hfresh hsep hsame hbranch
  simp only [withinMoveIntegral, rankedSourceEvaluation, hold, hfresh, hsep, hsame, hbranch]

private theorem abs_withinMoveIntegral {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (F : WithinMove H.vertices k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : PairedSiteWithinMoveAEV6 D H (fun u => |F u| ≤ M)) :
    |withinMoveIntegral (D := D) H F| ≤ (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * M := by
  let G := fun u => if |F u| ≤ M then F u else 0
  have heq : PairedSiteWithinMoveAEV6 D H (fun u => F u = G u) := h.mono (fun u hu => by simp [G, hu])
  have hG (u : WithinMove H.vertices k) : |G u| ≤ M := by
    unfold G
    split_ifs with hu
    · exact hu
    · simpa only [abs_zero] using hM
  rw [withinMoveIntegral_congr H F G heq]
  unfold withinMoveIntegral
  apply Marked.abs_rankedSourceEvaluation_le D H.skeleton hk _ M hM
  · intro i j
    change |(if hij : i ≠ j then G (.oldPair i j hij) else 0)| ≤ M
    split_ifs
    · exact hG _
    · simpa only [abs_zero] using hM
  · exact fun i a => hG (.oldFresh i a)
  · exact fun a b => hG (.separate a b)
  · exact fun a => hG (.same a)
  · exact fun a w => hG (.branch a w)
  · simpa only [abs_zero] using fun _ : ℝ => hM

private theorem abs_connectedAppendIntegral {D : Trial} (A : ConnectedAppends D 4)
    (F : AppendPayoff A) (M : ℝ) (hM : 0 ≤ M)
    (h : PairedSiteWithinMoveAEV6 D A.base (fun u => PairedSiteWithinMoveAEV6 D (u.apply A.first).after (fun v => |F u v| ≤ M))) :
    |A.integral F| ≤ 73 * 157 * M := by
  have hinner (u : A.FirstChoice)
      (hu : PairedSiteWithinMoveAEV6 D (u.apply A.first).after (fun v => |F u v| ≤ M)) :
      |withinMoveIntegral (D := D) (u.apply A.first).after (F u)| ≤ 157 * M := by
    obtain ⟨hlo, hhi⟩ := Marked.addressedAppend_arity_bounds (u.apply A.first)
    have hpos : 0 < (u.apply A.first).arity := by omega
    have hupper : ((u.apply A.first).arity : ℝ) ≤ 6 := by exact_mod_cast hhi
    have hp : (0 : ℝ) ≤ (u.apply A.first).arity := Nat.cast_nonneg _
    refine (abs_withinMoveIntegral _ hpos _ M hM hu).trans (mul_le_mul_of_nonneg_right ?_ hM)
    nlinarith [sq_nonneg (((u.apply A.first).arity : ℝ) - 6),
      mul_nonneg hp (sub_nonneg.mpr hupper)]
  unfold ConnectedAppends.integral
  simpa only [Nat.cast_ofNat, show 4 * (4 : ℝ)^2 + 2 * 4 + 1 = 73 by norm_num, mul_assoc] using
    abs_withinMoveIntegral A.base (by decide) _ (157 * M) (by positivity) (h.mono hinner)

private theorem abs_source_prefactor (D : Trial) : |sourcePrefactor D true| ≤ D.β^4 := by
  let p := ((D.N : ℝ) - 1) / (D.N : ℝ)
  have hn : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hn₁ : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hp : 0 ≤ p ∧ p ≤ 1 := ⟨div_nonneg (sub_nonneg.mpr hn₁) hn.le,
    (div_le_one hn).mpr (by linarith)⟩
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hi : incidentVariance D ≤ D.β^2 := calc
    _ = D.β^2 * oldTime D * p := by unfold incidentVariance p; ring
    _ ≤ D.β^2 * oldTime D := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ht) hp.2
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (oldTimeBound D)
  change |incidentVariance D ^ 2 / 8 * p| ≤ D.β^4
  rw [abs_of_nonneg (mul_nonneg (by positivity) hp.1)]
  calc
    _ ≤ incidentVariance D ^ 2 / 8 := mul_le_of_le_one_right (by positivity) hp.2
    _ ≤ incidentVariance D ^ 2 := by linarith [sq_nonneg (incidentVariance D)]
    _ ≤ (D.β^2)^2 := pow_le_pow_left₀ (Marked.incidentVariance_nonneg D) hi _
    _ = _ := by ring

def pairedPhysicalPayoffV6 {D : Trial} (q : Level) (A : ConnectedAppends D 4) : AppendPayoff A :=
  fun u v =>
    let X := A.summand u v
    scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 2 3 (protectedValue q X)

def pairedRestPayoffV6 {D : Trial} (q : Level) (A : ConnectedAppends D 4) : AppendPayoff A :=
  fun u v =>
    let X := A.summand u v
    scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
      (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
      (appendRestMoment X false) 1

private theorem pairMeet_keep (same : SameOriginalTerminalStatement) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (a b : Fin k) :
    pairMeet B.after.original (B.keep.spin a, B.keep.spin b) = pairMeet H.original (a,b) := by
  have hkeep (i : Fin k) : B.keep.point (H.skeleton.terminal i, 1) =
      (B.after.skeleton.terminal (B.keep.spin i), 1) := by
    calc
      _ = B.keep.point (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) := by
        rw [H.skeleton.ends]
      _ = _ := by rw [B.keep.keep_vertex, B.keep.terminals, B.after.skeleton.ends]
  rw [show pairMeet B.after.original (B.keep.spin a, B.keep.spin b) = _ from
      same _ _ _ _ ⟨B.after.contraction⟩ _ _,
    show pairMeet H.original (a,b) = _ from same _ _ _ _ ⟨H.contraction⟩ _ _, ← hkeep a, ← hkeep b]
  exact B.keep.ancestry _ _ (Or.inl (H.skeleton.ends a).symm) (Or.inl (H.skeleton.ends b).symm)

private theorem protected_pair_meet (same : SameOriginalTerminalStatement) {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u) :
    let X := A.val.summand u v
    pairMeet X.history.original (X.original 2, X.original 3) = q := by
  obtain ⟨_, hbase⟩ := A.property.1
  change pairMeet (v.apply (A.val.second u)).after.original
    ((v.apply (A.val.second u)).keep.spin ((u.apply A.val.first).keep.spin 2),
     (v.apply (A.val.second u)).keep.spin ((u.apply A.val.first).keep.spin 3)) = q
  rw [pairMeet_keep same, pairMeet_keep same, hbase]
  rfl

def PairedProtectedRestEndpointV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ p q, orderedOriginals D p q →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source)
      (A : protectedAppendsChoice D p q),
      A.val = Marked.connectedAppendsOfRealized A.val.base (by decide) source realized →
      protectedPacketRestQuadraticV5 D q A.val 1 = activeQuadratic D .protectedPair p q 1

def PairedProtectedSiteChartsV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ p q, orderedOriginals D p q →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source)
      (A : protectedAppendsChoice D p q),
      A.val = Marked.connectedAppendsOfRealized A.val.base (by decide) source realized →
      AppendIntegrable A.val (pairedPhysicalPayoffV6 q A.val) ∧
      AppendIntegrable A.val (fun u v => pairedRestPayoffV6 q A.val u v - pairedPhysicalPayoffV6 q A.val u v) ∧
      PairedSiteWithinMoveAEV6 D A.val.base (fun u =>
        PairedSiteWithinMoveAEV6 D (u.apply A.val.first).after (fun v =>
          let X := A.val.summand u v
          (pairMeet X.history.original X.first = 0 ∨ pairMeet X.history.original X.first ∈ freeSupport D) ∧
          (pairMeet X.history.original X.second = 0 ∨ pairMeet X.history.original X.second ∈ freeSupport D)))

theorem pairedProtectedQuadraticEndpointV6_of_charts
    (normalize : RawNormalizationStatement) (rows : RowKernelStatement)
    (transport : VarianceMapTransportStatement) (pruned : CompensatedSourcePrunedRecordLawStatement)
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    (rest : PairedProtectedRestEndpointV6Statement) (charts : PairedProtectedSiteChartsV6Statement) :
    PairedProtectedQuadraticEndpointV5Statement := by
  intro β hβ
  have hpos := zero_lt_one.trans hβ
  refine ⟨73 * 157 * 288 * β^4, by positivity, ?_⟩
  intro D K tag hβD domain p q originals source realized packet bound
  let A := packet.val
  obtain ⟨hphysical, hgap, hlocal⟩ := charts D K tag domain p q originals source realized packet bound
  have hEq := rest D K tag domain p q originals source realized packet bound
  have hterminal := terminal_not_supported contact slope domain
  let Δ : AppendPayoff A := fun u v => pairedRestPayoffV6 q A u v - pairedPhysicalPayoffV6 q A u v
  have hpoint : PairedSiteWithinMoveAEV6 D A.base (fun u =>
      PairedSiteWithinMoveAEV6 D (u.apply A.first).after (fun v => |Δ u v| ≤ 288 / (D.N : ℝ))) := by
    refine hlocal.mono fun u hu => hu.mono fun v hv => ?_
    rcases hv with ⟨hfirst, hsecond⟩
    let X := A.summand u v
    let G := X.history.original
    have hR : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 1)) G.level G.tree) :=
      (normalize D K tag domain.2.1 domain.2.2 (sourceFace 0 1)).2
        _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
    have hScalar := activeScalarCumulant_abs_le_sixV3 rows transport domain X 0 1
    have hne : X.original 2 ≠ X.original 3 :=
      fun h => (by decide : (2 : Fin 4) ≠ 3)
        ((u.apply A.first).keep.spin_injective ((v.apply (A.second u)).keep.spin_injective h))
    have hpay := protectedPacketRestMoment_siteCostV5 domain X q hR hne
      (protected_pair_meet pruned.2.1 packet u v)
      (supported_mean D _ hfirst hterminal) (supported_mean D _ hsecond hterminal)
    simp only [Δ, pairedRestPayoffV6, pairedPhysicalPayoffV6, ← mul_sub, abs_mul]
    calc
      _ ≤ 6 * (48 / (D.N : ℝ)) := mul_le_mul hScalar hpay (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hIntegral := abs_connectedAppendIntegral A Δ _ (by positivity) hpoint
  have heq : A.integral (pairedRestPayoffV6 q A) =
      A.integral (pairedPhysicalPayoffV6 q A) + A.integral Δ := by
    rw [← appendIntegral_add A _ _ hphysical hgap]
    congr 1
    funext u v
    ring
  rw [← hEq]
  change |sourcePrefactor D true * A.integral (pairedRestPayoffV6 q A) -
    sourcePrefactor D true * A.integral (pairedPhysicalPayoffV6 q A)| ≤ _
  rw [heq, mul_add, add_sub_cancel_left, abs_mul, ← hβD]
  calc
    _ ≤ D.β^4 * (73 * 157 * (288 / (D.N : ℝ))) :=
      mul_le_mul (abs_source_prefactor D) hIntegral (abs_nonneg _) (by positivity)
    _ = _ := by ring

end SKUpper
