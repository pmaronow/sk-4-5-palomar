module
public import SKUpper.Statements.III.SingleForkRealizedQuadraticV4
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Definitions.Local.II.MomentFork
import SKUpper.Marked.GenealogyObservations
import SKUpper.MarkedAdapters.RowLawsV3
import SKUpper.Marked.ComparisonJetMass
import QuantitativePaper.VectorConditionalReplicaMoments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal NNReal Classical

namespace SKUpper

private theorem integrable_of_real_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → ℝ} {M : ℝ}
    (hf : Measurable F) (hb : ∀ z, |F z| ≤ M) : Integrable F μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)

private theorem replica_overlap_mean_ae (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    ∀ᵐ z ∂physicalLaw D,
      (∫ σ : Configuration D.N × Configuration D.N, overlap D.N σ.1 σ.2
        ∂(terminalKernel D q ×ₖ terminalKernel D q) z) = selfOverlap D q z := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hmean : ∀ᵐ z ∂physicalLaw D, ∀ i : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) ∂terminalKernel D q z) = spinMean D q z.1 i :=
    ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment D.profile.val
      D.β (oldTime D) D.s D.positiveBeta.ne' ht q i
  filter_upwards [hmean] with z hz
  let _ : IsMarkovKernel (terminalKernel D q) :=
    vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  rw [Kernel.prod_apply, integral_overlap_spin_product]
  simp only [hz, selfOverlap, vectorSelfOverlap, EuclideanSpace.real_norm_sq_eq, spinMean]
  ring

private theorem replica_centered_square (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ z, (overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) ^ 2 ∂replicaLaw D q) =
      singleForkPrefixVariance D q + physicalThermalSquare D q := by
  let K := terminalKernel D q ×ₖ terminalKernel D q
  let P := replicaLaw D q
  let E := expectedSelfOverlap D q
  let Y := selfOverlap D q
  let Ω := Sample D × (Configuration D.N × Configuration D.N)
  let O : Ω → ℝ := fun z => overlap D.N z.2.1 z.2.2
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsMarkovKernel (terminalKernel D q) :=
    vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  let _ : IsMarkovKernel K := inferInstanceAs
    (IsMarkovKernel (terminalKernel D q ×ₖ terminalKernel D q))
  let _ : IsProbabilityMeasure P := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have hP : P = physicalLaw D ⊗ₘ K := rfl
  have hE : E ∈ Icc (0 : ℝ) 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  have hY (z : Sample D) : Y z ∈ Icc (0 : ℝ) 1 :=
    vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have hO (z : Ω) : |O z| ≤ 1 := abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2
  have mY : Measurable Y :=
    measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have mO : Measurable O := (measurable_of_finite
    (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)).comp measurable_snd
  let A : Ω → ℝ := fun z => Y z.1 - E
  let B : Ω → ℝ := fun z => O z - Y z.1
  have hA (z : Ω) : |A z| ≤ 1 := by
    rw [abs_le]
    have ha := hY z.1
    dsimp only [A]
    constructor <;> linarith [ha.1, ha.2, hE.1, hE.2]
  have hB (z : Ω) : |B z| ≤ 2 := by
    rw [abs_le]
    have hb := hY z.1
    have ho := abs_le.mp (hO z)
    dsimp only [B]
    constructor <;> linarith [hb.1, hb.2, ho.1, ho.2]
  have mA : Measurable A := (mY.comp measurable_fst).sub measurable_const
  have mB : Measurable B := mO.sub (mY.comp measurable_fst)
  have iAA := integrable_of_real_abs_le (μ := P) (mA.pow_const 2) (M := (1 : ℝ)^2)
    (fun z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hA z) _)
  have iBB := integrable_of_real_abs_le (μ := P) (mB.pow_const 2) (M := (2 : ℝ)^2)
    (fun z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB z) _)
  have iAB := integrable_of_real_abs_le (μ := P) (mA.mul mB) (M := 1 * 2)
    (fun z => by
      change |A z * B z| ≤ 1 * 2
      rw [abs_mul]
      exact mul_le_mul (hA z) (hB z) (abs_nonneg _) zero_le_one)
  have eAB : (∫ z, A z * B z ∂P) = 0 := by
    rw [hP, Measure.integral_compProd (hP ▸ iAB)]
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [replica_overlap_mean_ae D hρ q] with z hz
    change (∫ σ : Configuration D.N × Configuration D.N,
      (Y z - E) * (overlap D.N σ.1 σ.2 - Y z) ∂K z) = 0
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hz]
    simp [Y]
  have eAA : (∫ z, A z ^ 2 ∂P) = singleForkPrefixVariance D q := by
    rw [hP]
    change (∫ z : Ω, (Y z.1 - E)^2 ∂(physicalLaw D ⊗ₘ K)) = _
    let f : Sample D → ℝ := fun z => (Y z - E)^2
    have hf : Measurable f := (mY.sub measurable_const).pow_const 2
    change (∫ z : Ω, f z.1 ∂(physicalLaw D ⊗ₘ K)) = _
    rw [← integral_map (f := f) measurable_fst.aemeasurable hf.aestronglyMeasurable]
    rw [show (physicalLaw D ⊗ₘ K).map Prod.fst = (physicalLaw D ⊗ₘ K).fst from rfl,
      Measure.fst_compProd]
    rfl
  change (∫ z, (O z - E) ^ 2 ∂P) = _
  have he (z : Ω) : (O z - E) ^ 2 = (A z ^ 2 + B z ^ 2) + 2 * (A z * B z) := by
    dsimp only [A, B]
    ring
  simp_rw [he]
  have hsplit := integral_add (iAA.add iBB) (iAB.const_mul 2)
  simp only [Pi.add_apply, Pi.mul_apply] at hsplit
  rw [hsplit, integral_add iAA iBB, integral_const_mul, eAB, eAA]
  simp only [mul_zero, add_zero]
  rfl

private theorem summand_spin_pair_law {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (ab : Fin X.arity × Fin X.arity) :
    (physicalSummandLaw D X left right).map (fun z => (z.2.1 ab.1, z.2.1 ab.2)) =
      (physicalSpinsLaw D X.history.original).map (fun spins => (spins ab.1, spins ab.2)) := by
  let G := X.history.original
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original left else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original left, X.original right)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : Couplings D.N × FiniteTerminalGenealogy.Records (VectorBrownianSample D.N)
    (Configuration D.N) G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  let pair := fun z : Fin X.arity → Configuration D.N => (z ab.1, z ab.2)
  have hp : Measurable pair := (measurable_pi_apply ab.1).prodMk (measurable_pi_apply ab.2)
  have hm : Measurable (fun y : ObservedTreeSample D.N X.arity 3 => y.2.1) := measurable_snd.fst
  change ((rawLaw R G.level G.tree).map read).map (pair ∘ fun y => y.2.1) =
    ((rawLaw R G.level G.tree).map ((fun y => y.2.1) ∘ read)).map pair
  rw [Measure.map_map (hp.comp hm) hread, Measure.map_map hp (hm.comp hread)]
  rfl

private theorem physicalSourceMoment_abs_le_of_same_level
    (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : sourceTestDomain D K tag)
    (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (left right : Fin k) (q : Level)
    (h₁ : X.first.1 ≠ X.first.2) (h₂ : X.second.1 ≠ X.second.2)
    (hq₁ : pairMeet X.history.original X.first = q)
    (hq₂ : pairMeet X.history.original X.second = q) :
    |physicalSourceMoment D X left right (fun _ => 1)| ≤
      singleForkPrefixVariance D q + physicalThermalSquare D q := by
  let G := X.history.original
  let Ω := ObservedTreeSample D.N X.arity 3
  let P : Measure Ω := physicalSummandLaw D X left right
  have hpos : 0 < X.arity := Nat.zero_lt_of_lt X.first.1.isLt
  obtain ⟨_, hspins, hpairs⟩ := endpoint D K tag hD X.arity G hpos 0
  let read (ab : Fin X.arity × Fin X.arity) (z : Ω) := (z.2.1 ab.1, z.2.1 ab.2)
  have mread (ab : Fin X.arity × Fin X.arity) : Measurable (read ab) :=
    ((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply ab.2).comp measurable_snd.fst)
  have mpair (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2)
      (hmeet : pairMeet G ab = q) : P.map (read ab) = (replicaLaw D q).map Prod.snd := by
    rw [show P.map (read ab) = (physicalSpinsLaw D G).map (fun σ => (σ ab.1, σ ab.2))
      from summand_spin_pair_law X left right ab, ← hspins, hpairs _ _ hne]
    exact congrArg (fun r => (replicaLaw D r).map Prod.snd) hmeet
  let _ : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have hpMap : IsProbabilityMeasure (P.map (read X.first)) := by
    rw [mpair _ h₁ hq₁]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (mread X.first).aemeasurable).1 hpMap
  let F : Configuration D.N × Configuration D.N → ℝ :=
    fun p => overlap D.N p.1 p.2 - expectedSelfOverlap D q
  have mF : Measurable F := measurable_of_finite F
  have hF (p : Configuration D.N × Configuration D.N) : |F p| ≤ 2 := by
    have hO := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize p.1 p.2)
    have hE : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
      vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    rw [abs_le]
    dsimp only [F]
    constructor <;> linarith [hO.1, hO.2, hE.1, hE.2]
  let S := singleForkPrefixVariance D q + physicalThermalSquare D q
  have hSq (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2)
      (hmeet : pairMeet G ab = q) : (∫ z, F (read ab z) ^ 2 ∂P) = S := by
    let f : Configuration D.N × Configuration D.N → ℝ := fun p => F p ^ 2
    have hf : Measurable f := mF.pow_const 2
    change (∫ z, f (read ab z) ∂P) = S
    rw [← integral_map (f := f) (mread ab).aemeasurable hf.aestronglyMeasurable,
      mpair _ hne hmeet, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    exact replica_centered_square D hρ q
  let a : Ω → ℝ := F ∘ read X.first
  let b : Ω → ℝ := F ∘ read X.second
  have ma : Measurable a := mF.comp (mread X.first)
  have mb : Measurable b := mF.comp (mread X.second)
  have iSq (g : Ω → ℝ) (mg : Measurable g) (hg : ∀ z, |g z| ≤ 2) :
      Integrable (fun z => g z ^ 2) P :=
    integrable_of_real_abs_le (mg.pow_const 2) (M := (2 : ℝ)^2) (fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg z) _)
  have iab : Integrable (fun z => |a z * b z|) P :=
    integrable_of_real_abs_le (ma.mul mb).abs (M := 2 * 2) (fun z => by
      rw [abs_abs, abs_mul]
      exact mul_le_mul (hF _) (hF _) (abs_nonneg _) (by norm_num))
  have isq := (iSq a ma (fun z => hF _)).add (iSq b mb (fun z => hF _))
  have hdom : (∫ z, 2 * |a z * b z| ∂P) ≤ ∫ z, a z ^ 2 + b z ^ 2 ∂P := by
    refine integral_mono (iab.const_mul 2) isq (fun z => ?_)
    change 2 * |a z * b z| ≤ a z ^ 2 + b z ^ 2
    rw [abs_mul]
    nlinarith only [sq_nonneg (|a z| - |b z|), sq_abs (a z), sq_abs (b z)]
  have hsum := integral_add (iSq a ma (fun z => hF _)) (iSq b mb (fun z => hF _))
  rw [integral_const_mul, hsum] at hdom
  change 2 * (∫ z, |a z * b z| ∂P) ≤
    (∫ z, F (read X.first z) ^ 2 ∂P) + ∫ z, F (read X.second z) ^ 2 ∂P at hdom
  rw [hSq X.first h₁ hq₁, hSq X.second h₂ hq₂] at hdom
  have hmoment : physicalSourceMoment D X left right (fun _ => 1) =
      ∫ z, a z * b z ∂P := by
    simp only [physicalSourceMoment, physicalRawPair, P, one_mul, hq₁, hq₂]
    rfl
  rw [hmoment]
  exact (abs_integral_le_integral_abs).trans (by linarith)

private theorem scalar_cumulant_bound
    {a b c d e f g t : ℝ} (ht : 0 ≤ t)
    (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t) (hg : |g| ≤ t)
    (hb' : |b| ≤ 1) (hc' : |c| ≤ 1)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    |g - a * f - b * e - c * d + 2 * a * b * c| ≤ 6 * t := by
  have hmul {x y : ℝ} (hx : |x| ≤ t) (hy : |y| ≤ 1) : |x * y| ≤ t := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg y) ht).trans_eq (mul_one t)
  have h₁ := abs_sub g (a * f)
  have h₂ := abs_sub (g - a * f) (b * e)
  have h₃ := abs_sub (g - a * f - b * e) (c * d)
  have h₄ := abs_add_le (g - a * f - b * e - c * d) (2 * (a * b * c))
  have h₅ : |2 * (a * b * c)| ≤ 2 * t := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hmul (hmul ha hb') hc') (by norm_num)
  calc
    _ = |g - a * f - b * e - c * d + 2 * (a * b * c)| := by ring_nf
    _ ≤ 6 * t := by linarith [hmul ha hf, hmul hb he, hmul hc hd]

private theorem scalar_row_admissible (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : AdmissibleRow (responseScalarRow D) := by
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, mass.2.1,
    fun _ => le_rfl, fun _ => ?_⟩
  have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  refine ⟨by simp [responseScalarRow], fun _ _ h => mul_le_mul_of_nonneg_left h clock.2.2.1.le, ?_⟩
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hL⟩

private theorem scalar_moment_abs_le_one (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) :
    |scalarPairMoment D X left right B| ≤ 1 := by
  let G := X.history.original
  have hraw := (Marked.normalizedRowLawsV3.1 1 (responseScalarRow D)
    (scalar_row_admissible D clock mass)).2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, mono, zero, one, _⟩ := clock
  let _ : IsProbabilityMeasure (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) :=
    hraw G.depth _ G.tree (by simp [G.schedule.2.1, one]) (mono.monotone.comp_antitone G.schedule.1)
      (by simp [G.schedule.2.2, zero])
  unfold scalarPairMoment
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun z => ?_)).trans_eq
    (by simp)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  simp [abs_mul, Paper.abs_spinSign]

private theorem scalar_cumulant_abs_le_of_odd_blocks (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (left right : Fin k)
    (t : ℝ) (ht : 0 ≤ t)
    (hsingle : ∀ i : Fin 3, |scalarPairMoment D X left right {i}| ≤ t)
    (htriple : |scalarPairMoment D X left right {0, 1, 2}| ≤ t) :
    |scalarSourceCumulant D X left right| ≤ 6 * t := by
  let m := scalarPairMoment D X left right
  have hm (B : Finset (Fin 3)) : |m B| ≤ 1 := scalar_moment_abs_le_one D clock mass X left right B
  exact scalar_cumulant_bound ht (hsingle 0) (hsingle 1) (hsingle 2) htriple
    (hm {1}) (hm {2}) (hm {0, 1}) (hm {0, 2}) (hm {1, 2})

private theorem physical_budget_nonneg (D : Trial) (q : Level) :
    0 ≤ singleForkPrefixVariance D q + physicalThermalSquare D q :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem sourcePrefactor_bound (D : Trial) :
    |sourcePrefactor D false| ≤ D.β^4 / 8 := by
  have hN : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hf : 0 ≤ ((D.N : ℝ) - 1) / (D.N : ℝ) ∧ ((D.N : ℝ) - 1) / (D.N : ℝ) ≤ 1 := by
    constructor
    · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · exact (div_le_one (by linarith : (0 : ℝ) < D.N)).2 (by linarith)
  have ht : 0 ≤ oldTime D := by unfold oldTime; linarith [D.timeRange.2]
  have hProd : 0 ≤ oldTime D * (((D.N : ℝ) - 1) / (D.N : ℝ)) ∧
      oldTime D * (((D.N : ℝ) - 1) / (D.N : ℝ)) ≤ 1 :=
    ⟨mul_nonneg ht hf.1, (mul_le_mul (oldTimeBound D) hf.2 hf.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hinc : incidentVariance D = D.β^2 * (oldTime D * (((D.N : ℝ) - 1) / (D.N : ℝ))) := by
    unfold incidentVariance
    ring
  have hb : 0 ≤ incidentVariance D ∧ incidentVariance D ≤ D.β^2 := by
    rw [hinc]
    exact ⟨mul_nonneg (sq_nonneg _) hProd.1, (mul_le_mul_of_nonneg_left hProd.2
      (sq_nonneg _)).trans_eq (mul_one _)⟩
  simp only [sourcePrefactor, Bool.false_eq_true, ite_false, mul_one,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 8))]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [← pow_mul] using (sq_le_sq₀ hb.1 (sq_nonneg _)).2 hb.2

private theorem outgoing_excess_le_arity {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
    (outgoingCount T i : ℝ) - 1 ≤ (k : ℝ) - 1 := by
  have hs := sum_outgoingCount_weight T (fun _ => (1 : ℝ))
  have ht : (∑ j : Fin (v+1), if j = 0 then (0 : ℝ) else 1) = (v : ℝ) := by
    have he : (∑ j : Fin (v+1), if j = 0 then (0 : ℝ) else 1) =
        ∑ j : Fin (v+1), if j ≠ 0 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 0 <;> simp [hj]
    rw [he]
    rw [← Finset.sum_filter]
    have hc : (Finset.univ.filter (fun j : Fin (v+1) => j ≠ 0)).card = v := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc]
  have he : ∑ j : Fin (v+1), ((outgoingCount T j : ℝ) - 1) = (k : ℝ) - 1 := by
    simp only [mul_one, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [Finset.sum_sub_distrib, hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_one]
    ring
  rw [← he]
  have hnonneg (j : Fin (v+1)) : 0 ≤ (outgoingCount T j : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (outgoingCount_pos T j : 1 ≤ outgoingCount T j))
  exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)

private theorem address_mass_at_vertex {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v + 1)) :
    (addressMeasure D T).real {(i, T.level i)} = vertexCharge D T i := by
  have hp (j : Fin (v + 1)) :
      (ENNReal.ofReal (vertexCharge D T j) • Measure.dirac (j, T.level j) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent j)) (T.level j))).map
          (fun z => (j,z))) {(i, T.level i)} =
      if j = i then ENNReal.ofReal (vertexCharge D T i) else 0 := by
    have hm : Measurable (fun z : Level => (j,z)) := measurable_const.prodMk measurable_id
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hm (measurableSet_singleton _),
      Measure.restrict_apply (hm (measurableSet_singleton _))]
    by_cases h : j = i
    · subst j
      have he : ((fun z : Level => (i,z)) ⁻¹' {(i, T.level i)}) ∩ Ioo
          (T.level (T.parent i)) (T.level i) = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hz, hi⟩
        exact hi.2.ne (congrArg Prod.snd hz)
      simp [he]
    · have he : (fun z : Level => (j,z)) ⁻¹' {(i, T.level i)} = ∅ := by
        ext z
        simp [h]
      simp [he, h, Measure.dirac_apply' _ (measurableSet_singleton _)]
  unfold addressMeasure Measure.real
  rw [Measure.finsetSum_apply]
  simp_rw [hp]
  simp [vertexCharge_nonneg D T i]

private theorem free_measure_atom_zero (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, strict, _⟩ := clock
  have hm : Measurable (varianceMap D) := by
    have h : (varianceMap D) = e := (funext he).symm
    rw [h]
    exact e.continuous.measurable
  have ha := mass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, strict.injective.eq_iff]
  rwa [hs] at ha

private theorem rank_vertex_fiber_mass (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) (i : Fin (v + 1)) :
    (addressRankMeasure D T).real {a | choiceAddress D T a = (i, T.level i)} =
      ((outgoingCount T i : ℝ) - 1) * cdf D (T.level i) := by
  have hm := Measure.map_apply (measurable_choiceAddress D T) (μ := addressRankMeasure D T)
    (measurableSet_singleton (i, T.level i))
  rw [addressRankMeasure_map] at hm
  have he : (addressRankMeasure D T).real {a | choiceAddress D T a = (i, T.level i)} =
      (addressMeasure D T).real {(i, T.level i)} := congrArg ENNReal.toReal hm.symm
  rw [he, address_mass_at_vertex, vertexCharge, measureReal_def, free_measure_atom_zero D clock mass,
    ENNReal.toReal_zero, zero_add]

private theorem far_shell_cdf_le (D : Trial) {j m : ℕ} {far : ℝ} (hfar : 1 ≤ far)
    {q : Level} (hq : q ∈ farShell D j m far) : cdf D q ≤ 4 * ((2 : ℝ)^m)⁻¹ := by
  let v := bandValue D.s j
  let s := ((2 : ℝ)^m)⁻¹
  have h₁ : v ≤ cdf D q ∧ (cdf D q < 2 * v ∨ (1 < 2 * v ∧ cdf D q = 1)) :=
    hq.1.2
  have h₂ : far * v < (varianceMap D q : ℝ) ∧ (varianceMap D q : ℝ) < 2 * s :=
    ⟨hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
  have hv : 0 ≤ v := mul_nonneg (by positivity) D.floorRange.1.le
  have h₃ : v ≤ far * v := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfar hv
  have hb : cdf D q < 2 * v := by
    rcases h₁.2 with h | ⟨h, h'⟩
    · exact h
    · rwa [h']
  linarith [h₂.1, h₂.2]

private theorem updated_vertex_fiber_on_shell (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {j m : ℕ} {far : ℝ} (hfar : 1 ≤ far) {q : Level}
    (hq : q ∈ farShell D j m far) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (i : Fin (B.after.vertices + 1))
    (hi : B.after.skeleton.level i = q) :
    (addressRankMeasure D B.after.skeleton).real {a | choiceAddress D B.after.skeleton a = (i, q)} ≤
      4 * ((2 : ℝ)^m)⁻¹ * ((k : ℝ) + 1) := by
  rw [← hi, rank_vertex_fiber_mass D B.after.skeleton clock mass, hi]
  have hdegree := outgoing_excess_le_arity B.after.skeleton i
  have hsize : (B.arity : ℝ) ≤ (k : ℝ) + 2 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds B).2
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  calc
    _ ≤ ((k : ℝ) + 1) * cdf D q := mul_le_mul_of_nonneg_right
      (by linarith) (Paper.parisiCDF_nonneg _ _)
    _ ≤ _ := by
      rw [mul_comm _ ((k : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (far_shell_cdf_le D hfar hq) hk

def singleForkAddressOccurrencesV4 {v k : ℕ} (w : AddressChoice v → ℝ) :
    WithinMove v k → ℝ
  | .oldPair _ _ _ => 0
  | .oldFresh _ a => w a
  | .separate a b => w a + w b
  | .same a => w a
  | .branch a _ => w a

private theorem integral_abs_le_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F w : Ω → ℝ} (M : ℝ)
    (hw : Integrable w μ) (h : ∀ x, |F x| ≤ M + w x) :
    |∫ x, F x ∂μ| ≤ M * μ.real univ + ∫ x, w x ∂μ := by
  have h' := norm_integral_le_of_norm_le (f := F) ((integrable_const M).add hw)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, Pi.add_apply] using h x)
  change ‖∫ x, F x ∂μ‖ ≤ ∫ x, M + w x ∂μ at h'
  rw [integral_add (integrable_const M) hw, integral_const, smul_eq_mul, mul_comm (μ.real univ) M] at h'
  simpa only [Real.norm_eq_abs] using h'

private theorem triangle_five (a b c d e : ℝ) :
    |a - b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith only [abs_sub a b, abs_add_le (a - b) c, abs_add_le (a - b + c) d,
    abs_add_le (a - b + c + d) e]

private theorem within_move_abs_le_with_address_weight {D : Trial} {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (F : WithinMove H.vertices k → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (w : AddressChoice H.vertices → ℝ)
    (hw : Integrable w (addressRankMeasure D H.skeleton)) (hw₀ : ∀ a, 0 ≤ w a)
    (hF : ∀ u, |F u| ≤ M + singleForkAddressOccurrencesV4 w u) :
    |withinMoveIntegral (D := D) H F| ≤
      (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * M +
        (4 * (k : ℝ) + 2) * ∫ a, w a ∂addressRankMeasure D H.skeleton := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  let I := ∫ a, w a ∂ω
  have hI : 0 ≤ I := integral_nonneg hw₀
  have hω : ω.real univ ≤ (k : ℝ) := Marked.addressRankMeasure_real_univ_le D H.skeleton hk
  have hν : ν.real univ ≤ 1 := Marked.freeRanks_real_univ_le D
  let c (a : AddressChoice H.vertices) := cdf D (choiceAddress D H.skeleton a).2
  let o (i j : Fin k) := if h : i ≠ j then F (.oldPair i j h) else 0
  have ho : |∑ i, ∑ j, o i j| ≤ (k : ℝ) * ((k : ℝ) * M) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, (k : ℝ) * M := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs ..).trans ?_
        calc
          _ ≤ ∑ _j : Fin k, M := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hij : i ≠ j
            · simpa only [o, dite_eq_left hij, singleForkAddressOccurrencesV4, add_zero] using hF (.oldPair i j hij)
            · simpa only [o, dite_eq_right hij, abs_zero] using hM
          _ = (k : ℝ) * M := by simp [nsmul_eq_mul]
      _ = _ := by simp [nsmul_eq_mul]
  have single {g : AddressChoice H.vertices → ℝ} (hg : ∀ a, |g a| ≤ M + w a) :
      |∫ a, g a ∂ω| ≤ M * (k : ℝ) + I :=
    (integral_abs_le_add M hw hg).trans (add_le_add (mul_le_mul_of_nonneg_left hω hM) le_rfl)
  have hof : |2 * (∑ i : Fin k, ∫ a, F (.oldFresh i a) ∂ω)| ≤
      2 * ((k : ℝ) * (M * (k : ℝ) + I)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ i : Fin k, |∫ a, F (.oldFresh i a) ∂ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (M * (k : ℝ) + I) :=
        Finset.sum_le_sum (fun i _ => single (fun a => hF (.oldFresh i a)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hseparate : |∫ a, (∫ b, F (.separate a b) ∂ω) ∂ω| ≤
      (M * (k : ℝ) + I) * (k : ℝ) + (k : ℝ) * I := by
    have hi (a : AddressChoice H.vertices) :
        |∫ b, F (.separate a b) ∂ω| ≤ (M * (k : ℝ) + I) + (k : ℝ) * w a := by
      have hx := integral_abs_le_add (μ := ω) (F := fun b => F (.separate a b)) (M + w a)
        hw (fun b => by simpa only [singleForkAddressOccurrencesV4, add_assoc] using hF (.separate a b))
      calc
        _ ≤ (M + w a) * ω.real univ + I := hx
        _ ≤ (M + w a) * (k : ℝ) + I :=
          add_le_add (mul_le_mul_of_nonneg_left hω (add_nonneg hM (hw₀ a))) le_rfl
        _ = _ := by ring
    have he := integral_abs_le_add (M * (k : ℝ) + I) (hw.const_mul (k : ℝ)) hi
    rw [integral_const_mul] at he
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hω (by positivity)) le_rfl)
  have hsame : |∫ a, c a * F (.same a) ∂ω| ≤ M * (k : ℝ) + I := by
    apply single
    intro a
    rw [abs_mul, abs_of_nonneg (show 0 ≤ c a from Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans (hF (.same a))
  have hbranch : |∫ a, (∫ b in {b | (choiceAddress D H.skeleton a).2 < freeQuantile D b},
      F (.branch a b) ∂ν) ∂ω| ≤ M * (k : ℝ) + I := by
    apply single
    intro a
    let T := {b | (choiceAddress D H.skeleton a).2 < freeQuantile D b}
    have hv : (ν.restrict T).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact (measureReal_mono (subset_univ _)).trans hν
    have hb := norm_integral_le_of_norm_le_const (μ := ν.restrict T) (f := fun b => F (.branch a b))
      (C := M + w a) (Eventually.of_forall (fun b => by
        simpa only [Real.norm_eq_abs, singleForkAddressOccurrencesV4] using hF (.branch a b)))
    exact (by simpa only [Real.norm_eq_abs] using hb : _ ≤ _).trans
      (mul_le_of_le_one_right (add_nonneg hM (hw₀ a)) hv)
  unfold withinMoveIntegral rankedSourceEvaluation
  dsimp only
  simp only [mul_zero, integral_zero, add_zero]
  have e (i j : Fin k) : (if i = j then 0 else if h : i ≠ j then F (.oldPair i j h) else 0) =
      o i j := by
    by_cases h : i = j <;> simp [o, h]
  simp_rw [e]
  refine (triangle_five _ _ _ _ _).trans ?_
  have h := add_le_add (add_le_add (add_le_add (add_le_add ho hof) hseparate) hsame) hbranch
  exact h.trans (by ring_nf; linarith)

def singleForkLegalMoveV4 (D : Trial) {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ a => legalChoice D H.skeleton a
  | .separate a b => legalChoice D H.skeleton a ∧ legalChoice D H.skeleton b
  | .same a => legalChoice D H.skeleton a
  | .branch a b => legalChoice D H.skeleton a ∧ b ∈ Ioo 0 (1 - D.s) ∧
      (choiceAddress D H.skeleton a).2 < freeQuantile D b

private theorem within_move_integral_mask {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (F : WithinMove H.vertices k → ℝ) :
    withinMoveIntegral (D := D) H F =
      withinMoveIntegral (D := D) H (fun u => if singleForkLegalMoveV4 D H u then F u else 0) := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  have hω : ∀ᵐ a ∂ω, legalChoice D H.skeleton a :=
    (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have hν : ∀ᵐ b ∂ν, b ∈ Ioo 0 (1 - D.s) := ae_restrict_mem measurableSet_Ioo
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  let F' : WithinMove H.vertices k → ℝ := fun u => if singleForkLegalMoveV4 D H u then F u else 0
  have hold (i j : Fin k) (h : i ≠ j) : F (.oldPair i j h) = F' (.oldPair i j h) := by
    simp [F', singleForkLegalMoveV4]
  have h₁ (i : Fin k) :
      (∫ a, F (.oldFresh i a) ∂ω) = ∫ a, F' (.oldFresh i a) ∂ω := by
    apply integral_congr_ae
    filter_upwards [hω] with a ha
    simp [F', singleForkLegalMoveV4, ha]
  have h₂ : (∫ a, ∫ b, F (.separate a b) ∂ω ∂ω) = ∫ a, ∫ b, F' (.separate a b) ∂ω ∂ω := by
    apply integral_congr_ae
    filter_upwards [hω] with a ha
    apply integral_congr_ae
    filter_upwards [hω] with b hb
    simp [F', singleForkLegalMoveV4, ha, hb]
  have h₃ : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂ω) =
      ∫ a, cdf D (choiceAddress D H.skeleton a).2 * F' (.same a) ∂ω := by
    apply integral_congr_ae
    filter_upwards [hω] with a ha
    simp [F', singleForkLegalMoveV4, ha]
  have h₄ : (∫ a, ∫ b in {b | (choiceAddress D H.skeleton a).2 < freeQuantile D b},
      F (.branch a b) ∂ν ∂ω) =
      ∫ a, ∫ b in {b | (choiceAddress D H.skeleton a).2 < freeQuantile D b},
        F' (.branch a b) ∂ν ∂ω := by
    apply integral_congr_ae
    filter_upwards [hω] with a ha
    have hs : MeasurableSet {b | (choiceAddress D H.skeleton a).2 < freeQuantile D b} :=
      hq measurableSet_Ioi
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := {b | (choiceAddress D H.skeleton a).2 <
      freeQuantile D b}) hν, ae_restrict_mem (μ := ν) hs] with b hb hlt
    exact (ite_eq_left (show singleForkLegalMoveV4 D H (.branch a b) from ⟨ha, hb, hlt⟩)).symm
  change withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H F'
  simp only [ω, ν] at h₁ h₂ h₃ h₄
  simp only [withinMoveIntegral, rankedSourceEvaluation, hold, h₁, h₂, h₃, h₄]

def singleForkVertexWeightV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (a : AddressChoice v) : ℝ :=
  if choiceAddress D T a = (i, T.level i) then 1 else 0

private theorem singleForkVertexWeightV4_integral (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) :
    Integrable (singleForkVertexWeightV4 D T i) (addressRankMeasure D T) ∧
    (∫ a, singleForkVertexWeightV4 D T i a ∂addressRankMeasure D T) =
      (addressRankMeasure D T).real {a | choiceAddress D T a = (i, T.level i)} := by
  let ω := addressRankMeasure D T
  let B := {a | choiceAddress D T a = (i, T.level i)}
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D T
  have hB : MeasurableSet B := measurable_choiceAddress D T (measurableSet_singleton _)
  have hEq : singleForkVertexWeightV4 D T i = B.indicator (fun _ => (1 : ℝ)) := by
    funext a
    by_cases h : choiceAddress D T a = (i, T.level i) <;> simp [singleForkVertexWeightV4, B, h]
  rw [hEq]
  refine ⟨(integrable_const 1).indicator hB, ?_⟩
  rw [integral_indicator hB, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]

private theorem singleForkVertexWeightV4_nonneg (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (a : AddressChoice v) : 0 ≤ singleForkVertexWeightV4 D T i a := by
  unfold singleForkVertexWeightV4
  split <;> norm_num

private theorem singleForkAddressOccurrencesV4_nonneg {v k : ℕ} {w : AddressChoice v → ℝ}
    (hw : ∀ a, 0 ≤ w a) (u : WithinMove v k) :
    0 ≤ singleForkAddressOccurrencesV4 w u := by
  cases u <;> simp [singleForkAddressOccurrencesV4, hw, add_nonneg]

private theorem singleForkAddressOccurrencesV4_mul {v k : ℕ} (w : AddressChoice v → ℝ)
    (c : ℝ) (u : WithinMove v k) :
    singleForkAddressOccurrencesV4 (fun a => c * w a) u = c * singleForkAddressOccurrencesV4 w u := by
  cases u <;> simp [singleForkAddressOccurrencesV4, mul_add]

private theorem keep_vertex_level {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (i : Fin (H.vertices + 1)) :
    B.after.skeleton.level (B.keep.vertex i) = H.skeleton.level i := by
  have h := B.keep.same_time (i, H.skeleton.level i) (Or.inl rfl)
  rwa [B.keep.keep_vertex] at h

private theorem charged_two_append_bound (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {j m : ℕ} {far : ℝ} (hfar : 1 ≤ far)
    {q : Level} (hq : q ∈ farShell D j m far) (A : ConnectedAppends D 2)
    (i : Fin (A.base.vertices + 1)) (hi : A.base.skeleton.level i = q)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    (M V : ℝ) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hF : ∀ u v, singleForkLegalMoveV4 D A.base u → singleForkLegalMoveV4 D (u.apply A.first).after v →
      let B := u.apply A.first
      |F u v| ≤ M + V * (singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.base.skeleton i) u +
        singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D B.after.skeleton (B.keep.vertex i)) v)) :
    |A.integral F| ≤ 1533 * M + 7456 * V * ((2 : ℝ)^m)⁻¹ := by
  let r := ((2 : ℝ)^m)⁻¹
  have hr : 0 ≤ r := by positivity
  let w := singleForkVertexWeightV4 D A.base.skeleton i
  let projected (u : A.FirstChoice) := withinMoveIntegral (D := D) (u.apply A.first).after (F u)
  let G := 73 * M + 216 * V * r
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hInner (u : A.FirstChoice) (hu : singleForkLegalMoveV4 D A.base u) :
      |projected u| ≤ G + singleForkAddressOccurrencesV4 (fun a => (73 * V) * w a) u := by
    let B := u.apply A.first
    let t := B.keep.vertex i
    let w' := singleForkVertexWeightV4 D B.after.skeleton t
    have h' (a : AddressChoice B.after.vertices) : 0 ≤ w' a := singleForkVertexWeightV4_nonneg D _ _ a
    have hlevel : B.after.skeleton.level t = q := (keep_vertex_level B i).trans hi
    have hw' : (∫ a, w' a ∂addressRankMeasure D B.after.skeleton) ≤ 12 * r := by
      rw [(singleForkVertexWeightV4_integral D B.after.skeleton t).2, hlevel]
      refine (updated_vertex_fiber_on_shell D clock mass hfar hq B t hlevel).trans_eq ?_
      ring
    let base := M + V * singleForkAddressOccurrencesV4 w u
    have hbase : 0 ≤ base := add_nonneg hM (mul_nonneg hV
      (singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) u))
    have hk := Marked.addressedAppend_arity_bounds B
    have hkpos : 0 < B.arity := by omega
    have hb : (B.arity : ℝ) ≤ 4 := by exact_mod_cast hk.2
    have hb₀ : (0 : ℝ) ≤ B.arity := Nat.cast_nonneg _
    let F' (v : A.SecondChoice u) := if singleForkLegalMoveV4 D B.after v then F u v else 0
    have hF' (v : A.SecondChoice u) : |F' v| ≤ base + singleForkAddressOccurrencesV4 (fun a => V * w' a) v := by
      rw [singleForkAddressOccurrencesV4_mul]
      by_cases hv : singleForkLegalMoveV4 D B.after v
      · simp only [F', hv, ite_true]
        exact (hF u v hu hv).trans_eq (by dsimp only [base]; ring)
      · simp only [F', hv, ite_false, abs_zero]
        exact add_nonneg hbase (mul_nonneg hV (singleForkAddressOccurrencesV4_nonneg h' v))
    have hh := within_move_abs_le_with_address_weight B.after hkpos F' base hbase
      (fun a => V * w' a) ((singleForkVertexWeightV4_integral D B.after.skeleton t).1.const_mul V)
      (fun a => mul_nonneg hV (h' a)) hF'
    rw [integral_const_mul] at hh
    have hs₁ : 4 * (B.arity : ℝ)^2 + 2 * (B.arity : ℝ) + 1 ≤ 73 :=
      by nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr hb)]
    have hs₂ : 4 * (B.arity : ℝ) + 2 ≤ 18 := by linarith
    have hvw : 0 ≤ V * (∫ a, w' a ∂addressRankMeasure D B.after.skeleton) :=
      mul_nonneg hV (integral_nonneg h')
    change |withinMoveIntegral B.after (F u)| ≤ _
    rw [within_move_integral_mask B.after hkpos (F u)]
    calc
      _ ≤ _ := hh
      _ ≤ 73 * base + 18 * (V * (12 * r)) := add_le_add (mul_le_mul_of_nonneg_right hs₁ hbase)
        (mul_le_mul hs₂ (mul_le_mul_of_nonneg_left hw' hV) hvw (by norm_num))
      _ = _ := by rw [singleForkAddressOccurrencesV4_mul]; dsimp only [G, base]; ring
  let p (u : A.FirstChoice) := if singleForkLegalMoveV4 D A.base u then projected u else 0
  have hp (u : A.FirstChoice) : |p u| ≤ G + singleForkAddressOccurrencesV4 (fun a => (73 * V) * w a) u := by
    by_cases h : singleForkLegalMoveV4 D A.base u
    · simpa only [p, h, ite_true] using hInner u h
    · simp only [p, h, ite_false, abs_zero, singleForkAddressOccurrencesV4_mul]
      exact add_nonneg hG (mul_nonneg (by positivity)
        (singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) u))
  have hw : (∫ a, w a ∂addressRankMeasure D A.base.skeleton) ≤ 4 * r := by
    rw [(singleForkVertexWeightV4_integral D A.base.skeleton i).2,
      rank_vertex_fiber_mass D A.base.skeleton clock mass, hi]
    calc
      _ ≤ 1 * cdf D q := mul_le_mul_of_nonneg_right
        ((outgoing_excess_le_arity A.base.skeleton i).trans_eq (by norm_num))
        (Paper.parisiCDF_nonneg _ _)
      _ ≤ _ := by simpa only [one_mul] using far_shell_cdf_le D hfar hq
  change |withinMoveIntegral A.base projected| ≤ _
  rw [within_move_integral_mask A.base (by norm_num) projected]
  have h := within_move_abs_le_with_address_weight A.base (by norm_num) p G hG
    (fun a => (73 * V) * w a) ((singleForkVertexWeightV4_integral D A.base.skeleton i).1.const_mul _)
    (fun a => mul_nonneg (by positivity) (singleForkVertexWeightV4_nonneg D _ _ a)) hp
  rw [integral_const_mul] at h
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul] at h
  refine h.trans ?_
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 73 * V by positivity)) (show 0 ≤ (4 * (2 : ℝ) + 2) by norm_num)
  dsimp only [G] at h ⊢
  change 21 * (73 * M + 216 * V * r) +
      10 * (73 * V * ∫ a, w a ∂addressRankMeasure D A.base.skeleton)
        ≤ 1533 * M + 7456 * V * r
  linarith only [hh]

set_option maxHeartbeats 600000 in

private theorem raw_shell_bound_of_charged_scalar
    (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : sourceTestDomain D K tag)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {j m : ℕ} (hfar : 1 ≤ K.far) {q : Level} (hq : q ∈ farShell D j m K.far)
    (C : ℝ) (hC : 0 ≤ C) (S : SingleForkRealizedSourceV4 D)
    (scalar : let A := S.appends q
      ∃ i : Fin (A.base.vertices + 1), A.base.skeleton.level i = q ∧
        ∀ u v, singleForkLegalMoveV4 D A.base u → singleForkLegalMoveV4 D (u.apply A.first).after v →
          let B := u.apply A.first
          let X := A.summand u v
          atOriginalTag X.history X.first q → atOriginalTag X.history X.second q →
          |scalarSourceCumulant D X 0 1| ≤ C * ((2 : ℝ)^m)⁻¹ +
            6 * (singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.base.skeleton i) u +
              singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D B.after.skeleton (B.keep.vertex i)) v)) :
    |S.bothOriginal q| ≤
      ((D.β^4 / 8) * (1533 * C + 44736)) * ((2 : ℝ)^m)⁻¹ *
        (singleForkPrefixVariance D q + physicalThermalSquare D q) := by
  let r := ((2 : ℝ)^m)⁻¹
  have hr : 0 ≤ r := by positivity
  let V := singleForkPrefixVariance D q + physicalThermalSquare D q
  have hV : 0 ≤ V := physical_budget_nonneg D q
  let A := S.appends q
  obtain ⟨i, hi, hs⟩ := scalar
  let F (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
    let X := A.summand u v
    if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0
  have hAbs := charged_two_append_bound D clock mass hfar hq A i hi F (C * r * V) (6 * V)
    (by positivity) (by positivity) (by
      intro u v hu hv
      dsimp only
      let X := A.summand u v
      let B := u.apply A.first
      let n₀ := singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.base.skeleton i) u
      let n₁ := singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D B.after.skeleton (B.keep.vertex i)) v
      have hn₀ : 0 ≤ n₀ := singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) _
      have hn₁ : 0 ≤ n₁ := singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) _
      change |if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0| ≤
        C * r * V + (6 * V) * (n₀ + n₁)
      by_cases ht : singleForkTaggedV4 q X
      · rw [ite_eq_left ht, singleForkRawTestV4, abs_mul]
        have hd₁ : X.first.1 ≠ X.first.2 :=
          fun he => B.distinct ((v.apply (A.second u)).keep.spin_injective he)
        have hd₂ : X.second.1 ≠ X.second.2 := (v.apply (A.second u)).distinct
        have hp := physicalSourceMoment_abs_le_of_same_level endpoint hD clock.1.1 X 0 1 q
          hd₁ hd₂ ht.1.1 ht.2.1
        calc
          _ ≤ (C * r + 6 * (n₀ + n₁)) * V :=
            mul_le_mul (hs u v hu hv ht.1 ht.2) hp (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [ite_eq_right ht, abs_zero]
        positivity)
  change |sourcePrefactor D false * A.integral F| ≤ _
  rw [abs_mul]
  exact (mul_le_mul (sourcePrefactor_bound D) hAbs (abs_nonneg _) (by positivity)).trans_eq
    (by ring)
private theorem original_vertex_level {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) :
    ∃ i : Fin (A.val.base.vertices + 1), A.val.base.skeleton.level i = q ∧
      A.val.base.contraction.point [.advance] = (i, q) := by
  obtain ⟨M, _, _, _, hpoint⟩ := A.property.2.1
  obtain ⟨_, htree⟩ := A.property.1
  have hdepth : fieldNodeDepth A.val.base.original.tree [.advance] = some 1 := by
    rw [htree]
    rfl
  have htime := (A.val.base.contraction.location _ _ hdepth).2
  rw [hpoint, htree] at htime
  change A.val.base.skeleton.level M.vertex = q at htime
  exact ⟨M.vertex, htime, hpoint.trans (by rw [htime])⟩

private theorem vertexOccurrences_eq_nat (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (u : WithinMove v k) :
    ∃ n : ℕ, singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D T i) u = n := by
  have hw (a : AddressChoice v) : ∃ n : ℕ, singleForkVertexWeightV4 D T i a = n := by
    unfold singleForkVertexWeightV4
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  cases u with
  | oldPair _ _ _ => exact ⟨0, by simp [singleForkAddressOccurrencesV4]⟩
  | oldFresh _ a => exact hw a
  | separate a b =>
    obtain ⟨n, hn⟩ := hw a
    obtain ⟨m, hm⟩ := hw b
    exact ⟨n+m, by simp [singleForkAddressOccurrencesV4, hn, hm]⟩
  | same a => exact hw a
  | branch a _ => exact hw a

def SingleForkOddBlocksOnShellV4 {D : Trial} (S : SingleForkRealizedSourceV4 D)
    (q : Level) (L : ℝ) : Prop :=
  let A := S.appends q
  ∀ i : Fin (A.base.vertices + 1), A.base.contraction.point [.advance] = (i, q) →
    ∀ u v, singleForkLegalMoveV4 D A.base u → singleForkLegalMoveV4 D (u.apply A.first).after v →
      let B := u.apply A.first
      let X := A.summand u v
      atOriginalTag X.history X.first q → atOriginalTag X.history X.second q →
      singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.base.skeleton i) u +
        singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D B.after.skeleton (B.keep.vertex i)) v = 0 →
      (∀ b : Fin 3, |scalarPairMoment D X 0 1 {b}| ≤ L * (varianceMap D q : ℝ)) ∧
      |scalarPairMoment D X 0 1 {0, 1, 2}| ≤ L * (varianceMap D q : ℝ)

private theorem raw_shell_bound_of_odd_blocks
    (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : sourceTestDomain D K tag)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {j m : ℕ} (hfar : 1 ≤ K.far) {q : Level} (hq : q ∈ farShell D j m K.far)
    (L : ℝ) (hL : 0 ≤ L) (S : SingleForkRealizedSourceV4 D)
    (hOdd : SingleForkOddBlocksOnShellV4 S q L) :
    |S.bothOriginal q| ≤
      ((D.β^4 / 8) * (1533 * (12 * L) + 44736)) * ((2 : ℝ)^m)⁻¹ *
        (singleForkPrefixVariance D q + physicalThermalSquare D q) := by
  apply raw_shell_bound_of_charged_scalar endpoint hD clock mass hfar hq (12*L) (by positivity) S
  let A := S.appends q
  obtain ⟨i, hi, hpoint⟩ := original_vertex_level (Marked.singleForkRealizedAppendsV4 q S.choices S.realized)
  refine ⟨i, hi, ?_⟩
  intro u v hu hv
  dsimp only
  intro h₁ h₂
  let B := u.apply A.first
  let X := A.summand u v
  let a := singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.base.skeleton i) u
  let b := singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D B.after.skeleton (B.keep.vertex i)) v
  change |scalarSourceCumulant D X 0 1| ≤ 12 * L * ((2 : ℝ)^m)⁻¹ + 6 * (a+b)
  by_cases h : a+b = 0
  · obtain ⟨hSingle, hTriple⟩ := hOdd i hpoint u v hu hv h₁ h₂ h
    have hs := scalar_cumulant_abs_le_of_odd_blocks D clock mass X 0 1
      (L * (varianceMap D q : ℝ)) (mul_nonneg hL (varianceMap D q).property.1) hSingle hTriple
    have hf : (varianceMap D q : ℝ) ≤ 2 * ((2 : ℝ)^m)⁻¹ := hq.2.2.2.2.2.2.le
    rw [h, mul_zero, add_zero]
    exact hs.trans (by
      calc
        _ ≤ 6 * (L * (2 * ((2 : ℝ)^m)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hL) (by norm_num)
        _ = _ := by ring)
  · obtain ⟨n, hn⟩ := vertexOccurrences_eq_nat D A.base.skeleton i u
    obtain ⟨k, hk⟩ := vertexOccurrences_eq_nat D B.after.skeleton (B.keep.vertex i) v
    have hp : 1 ≤ a+b := by
      change a = (n : ℝ) at hn
      change b = (k : ℝ) at hk
      rw [hn, hk, ← Nat.cast_add] at h ⊢
      have hh : n+k ≠ 0 := by
        intro hh
        apply h
        simp [hh]
      exact_mod_cast (by omega : 1 ≤ n+k)
    have hm (b : Finset (Fin 3)) : |scalarPairMoment D X 0 1 b| ≤ 1 :=
      scalar_moment_abs_le_one D clock mass X 0 1 b
    have hc := scalar_cumulant_abs_le_of_odd_blocks D clock mass X 0 1 1 zero_le_one
      (fun l => hm {l}) (hm {0, 1, 2})
    exact hc.trans (by
      have hh := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 6)
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hL)
        (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m))])

private theorem measurable_far_shell (D : Trial) (j m : ℕ) (far : ℝ)
    (hCDF : Measurable (fun q : Level => cdf D q)) (hMap : Measurable (varianceMap D)) :
    MeasurableSet (farShell D j m far) := by
  have hval : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  have h₁ := hval.comp hMap
  unfold farShell cdfBand
  dsimp only
  refine MeasurableSet.inter ?_ ?_
  · refine (MeasurableSet.const _).inter ((measurableSet_le measurable_const hCDF).inter ?_)
    exact (measurableSet_lt hCDF measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hCDF measurable_const))
  · exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const hval).inter
      ((measurableSet_lt hval measurable_const).inter
        ((measurableSet_lt measurable_const h₁).inter
          ((measurableSet_le measurable_const h₁).inter (measurableSet_lt h₁ measurable_const)))))

def SingleForkRawOddBlocksV4Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ f L : ℝ, 1 ≤ f ∧ 0 ≤ L ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → f ≤ K.far → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D) (j m : ℕ), 1 ≤ m →
        ∀ q ∈ farShell D j m K.far, q ∈ freeSupport D → SingleForkOddBlocksOnShellV4 S q L

def SingleForkRawExteriorV4Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary → SectionFive D K tag →
    ∀ (S : SingleForkRealizedSourceV4 D),
      AEStronglyMeasurable S.bothOriginal ((freeMeasure D).restrict physicalInterior)

def SingleForkFarShellRawParityV4Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ f C : ℝ, 1 ≤ f ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → f ≤ K.far → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D) (j m : ℕ), 1 ≤ m →
        let η := (freeMeasure D).restrict (farShell D j m K.far)
        AEStronglyMeasurable S.bothOriginal η ∧
        ∀ᵐ q ∂η, |S.bothOriginal q| ≤ C * ((2 : ℝ)^m)⁻¹ *
          (singleForkPrefixVariance D q + physicalThermalSquare D q)

theorem singleForkFarShellRawParityV4_of_odd_blocks
    (endpoint : PhysicalSourceEndpointStatement) (transport : VarianceMapTransportStatement)
    (odd : SingleForkRawOddBlocksV4Statement) (exterior : SingleForkRawExteriorV4Statement) :
    SingleForkFarShellRawParityV4Statement := by
  intro β hβ
  obtain ⟨f, L, hf, hL, N₀, hlocal⟩ := odd β hβ
  have hβpos : 0 < β := by linarith
  refine ⟨f, (β^4 / 8) * (1533 * (12 * L) + 44736), hf, by positivity, N₀, ?_⟩
  intro D K tag heq hN hfar htag hD S j m hm
  have hBoth : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := transport D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h
    | middle => exact h
  obtain ⟨clock, mass⟩ := hBoth
  have hMap : Measurable (varianceMap D) := by
    obtain ⟨e, he⟩ := clock.2.2.2.1
    rw [(funext he).symm]
    exact e.continuous.measurable
  have hShell := measurable_far_shell D j m K.far mass.2.2.2.1.measurable hMap
  have hSubset : farShell D j m K.far ⊆ physicalInterior := by
    rintro q ⟨_, _, hq, hq', _⟩
    exact ⟨hq, hq'⟩
  refine ⟨(exterior D K tag htag hD S).mono_measure (Measure.restrict_mono hSubset le_rfl), ?_⟩
  have hsupp : ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D := Measure.support_mem_ae
  filter_upwards [ae_restrict_mem hShell, ae_mono Measure.restrict_le_self hsupp] with q hq hs
  have hdom : sourceTestDomain D K tag := ⟨hD.1, hD.2.1, hD⟩
  have h := raw_shell_bound_of_odd_blocks endpoint hdom clock mass (hf.trans hfar) hq
    L hL S (hlocal D K tag heq hN hfar htag hD S j m hm q hq hs)
  rwa [← heq] at h

end SKUpper
