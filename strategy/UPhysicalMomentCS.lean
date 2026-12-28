module
public import UPhysicalSourceEndpoint
public import UActualMoments
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.Marked.GenealogyObservations
public import QuantitativePaper.VectorConditionalReplicaMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup SKUpper
open scoped BigOperators ENNReal NNReal Classical

namespace SKSharp
noncomputable section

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

theorem replica_centered_square (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ z, (overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) ^ 2 ∂replicaLaw D q) =
      varianceIntegrand D q + physicalThermalSquare D q := by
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
  have eAA : (∫ z, A z ^ 2 ∂P) = varianceIntegrand D q := by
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

theorem physicalSourceMoment_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (left right : Fin k) (h₁ : X.first.1 ≠ X.first.2) (h₂ : X.second.1 ≠ X.second.2) :
    let p := pairMeet X.history.original X.first
    let q := pairMeet X.history.original X.second
    |physicalSourceMoment D X left right (fun _ => 1)| ≤
      Real.sqrt (varianceIntegrand D p + physicalThermalSquare D p) *
      Real.sqrt (varianceIntegrand D q + physicalThermalSquare D q) := by
  let G := X.history.original
  let Ω := ObservedTreeSample D.N X.arity 3
  let P : Measure Ω := physicalSummandLaw D X left right
  obtain ⟨_,hspins,hpairs⟩ := actualPhysicalSourceEndpoint D hN hρ hClock X.arity G 0
  let read (ab : Fin X.arity × Fin X.arity) (z : Ω) := (z.2.1 ab.1, z.2.1 ab.2)
  have mread (ab : Fin X.arity × Fin X.arity) : Measurable (read ab) :=
    ((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply ab.2).comp measurable_snd.fst)
  have mpair (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2) :
      P.map (read ab) = (replicaLaw D (pairMeet G ab)).map Prod.snd := by
    rw [show P.map (read ab) = (physicalSpinsLaw D G).map (fun σ => (σ ab.1, σ ab.2))
      from summand_spin_pair_law X left right ab, ← hspins, hpairs _ _ hne]
    rfl
  let _ (p : Level) : IsProbabilityMeasure (replicaLaw D p) :=
    vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have hpMap : IsProbabilityMeasure (P.map (read X.first)) := by
    rw [mpair _ h₁]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (mread X.first).aemeasurable).1 hpMap
  let F (p : Level) : Configuration D.N × Configuration D.N → ℝ :=
    fun x => overlap D.N x.1 x.2 - expectedSelfOverlap D p
  have mF (p : Level) : Measurable (F p) := measurable_of_finite (F p)
  have hF (p : Level) (x : Configuration D.N × Configuration D.N) : |F p x| ≤ 2 := by
    have hO := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize x.1 x.2)
    have hE : 0 ≤ expectedSelfOverlap D p ∧ expectedSelfOverlap D p ≤ 1 :=
      vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
    rw [abs_le]
    dsimp only [F]
    constructor <;> linarith [hO.1, hO.2, hE.1, hE.2]
  let f (ab : Fin X.arity × Fin X.arity) (z : Ω) := F (pairMeet G ab) (read ab z)
  have mf (ab : Fin X.arity × Fin X.arity) : Measurable (f ab) :=
    (mF _).comp (mread ab)
  have iSq (ab : Fin X.arity × Fin X.arity) : Integrable (fun z => (f ab z)^2) P :=
    integrable_of_real_abs_le ((mf ab).pow_const 2) (M := (2 : ℝ)^2) (fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF _ _) _)
  have hSq (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2) :
      (∫ z, f ab z ^ 2 ∂P) =
        varianceIntegrand D (pairMeet G ab) + physicalThermalSquare D (pairMeet G ab) := by
    let g := fun x => F (pairMeet G ab) x ^ 2
    have hg : Measurable g := (mF _).pow_const 2
    change (∫ z, g (read ab z) ∂P) = _
    rw [← integral_map (f := g) (mread ab).aemeasurable hg.aestronglyMeasurable,
      mpair ab hne, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
    exact replica_centered_square D hρ _
  have hL2 (ab : Fin X.arity × Fin X.arity) :
      MemLp (fun z => |f ab z|) 2 P :=
    (memLp_two_iff_integrable_sq (mf ab).abs.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using iSq ab)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (f := fun z => |f X.first z|) (g := fun z => |f X.second z|)
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => abs_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hL2 X.first)
    (by simpa only [ENNReal.ofReal_ofNat] using hL2 X.second)
  simp only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow,hSq X.first h₁,hSq X.second h₂] at h
  have hRead : physicalSourceMoment D X left right (fun _ => 1) =
      ∫ z, f X.first z * f X.second z ∂P := by
    simp only [physicalSourceMoment,physicalRawPair,P,one_mul]
    rfl
  dsimp only
  rw [hRead]
  exact abs_integral_le_integral_abs.trans (by simpa only [abs_mul] using h)

end
end SKSharp
