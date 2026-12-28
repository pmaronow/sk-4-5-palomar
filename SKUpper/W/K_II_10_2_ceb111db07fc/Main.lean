module
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.FinitePinnedPosterior
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.PinnedGradientEnergyParts
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators Convolution
namespace SKUpper

set_option maxHeartbeats 360000

private theorem exists_measurable_anchoredPinTest {L : Type} [MeasurableSpace L]
    {μ : Measure L} {a : ℝ≥0} {Ψ : L × (ℝ × ℝ) → ℝ} (h : AnchoredPinTest μ a Ψ) :
    ∃ Ψ₀ : L × (ℝ × ℝ) → ℝ, Measurable Ψ₀ ∧ AnchoredPinTest μ a Ψ₀ ∧
      (∀ p, Ψ₀ (p, (0, 0)) = 0) ∧
      ∀ᵐ p ∂μ, ∀ x y : ℝ, Ψ₀ (p, (x, y)) = Ψ (p, (x, y)) - Ψ (p, (0, 0)) := by
  classical
  let f (p : L) (x y : ℝ) := Ψ (p, (x, y)) - Ψ (p, (0, 0))
  let g (r : ℚ × ℚ) := (h.2.2 r.1 r.2).mk (fun p => f p r.1 r.2)
  have hg (r : ℚ × ℚ) : Measurable (g r) := (h.2.2 r.1 r.2).measurable_mk
  have heq : ∀ᵐ p ∂μ, ∀ r : ℚ × ℚ, f p r.1 r.2 = g r p :=
    ae_all_iff.2 fun r => (h.2.2 r.1 r.2).ae_eq_mk
  let bad := {p | ¬ ∀ r : ℚ × ℚ, f p r.1 r.2 = g r p}
  let good := (toMeasurable μ bad)ᶜ
  have hgood : MeasurableSet good := (measurableSet_toMeasurable _ _).compl
  have hae : ∀ᵐ p ∂μ, p ∈ good := by
    rw [ae_iff]
    simpa only [good, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq, measure_toMeasurable]
      using (ae_iff.mp heq : μ bad = 0)
  have hmatch {p : L} (hp : p ∈ good) (r : ℚ × ℚ) : f p r.1 r.2 = g r p := by
    by_contra hn
    exact hp (subset_toMeasurable μ bad (fun h' => hn (h' r)))
  let Ψ₀ : L × (ℝ × ℝ) → ℝ := fun t => if t.1 ∈ good then f t.1 t.2.1 t.2.2 else 0
  have hx (p : L) (y : ℝ) : LipschitzWith a (fun x => Ψ₀ (p, (x, y))) := by
    by_cases hp : p ∈ good
    · apply LipschitzWith.of_dist_le_mul
      intro x x'
      simpa only [Ψ₀, hp, ite_true, f, dist_sub_right] using (h.1 p y).dist_le_mul x x'
    · simpa only [Ψ₀, hp, ite_false] using (LipschitzWith.const' (K := a) (α := ℝ) (0 : ℝ))
  have hy (p : L) (x : ℝ) : LipschitzWith a (fun y => Ψ₀ (p, (x, y))) := by
    by_cases hp : p ∈ good
    · apply LipschitzWith.of_dist_le_mul
      intro y y'
      simpa only [Ψ₀, hp, ite_true, f, dist_sub_right] using (h.2.1 p x).dist_le_mul y y'
    · simpa only [Ψ₀, hp, ite_false] using (LipschitzWith.const' (K := a) (α := ℝ) (0 : ℝ))
  have hc (p : L) : Continuous (fun t : ℝ × ℝ => Ψ₀ (p, t)) :=
    continuous_prod_of_continuous_lipschitzWith _ a (fun x => (hy p x).continuous) (hx p)
  have hmrat (r : ℚ × ℚ) : Measurable (fun p => Ψ₀ (p, (↑r.1, ↑r.2))) := by
    convert (hg r).indicator hgood using 1
    funext p
    by_cases hp : p ∈ good
    · simp [Ψ₀, hp, hmatch hp r]
    · simp [Ψ₀, hp]
  have hmsec (t : ℝ × ℝ) : Measurable (fun p => Ψ₀ (p, t)) := by
    obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t.1
    obtain ⟨v, _, _, hv⟩ := Real.exists_seq_rat_strictMono_tendsto t.2
    apply measurable_of_tendsto_metrizable (f := fun n p => Ψ₀ (p, (↑(u n), ↑(v n))))
      (fun n => hmrat (u n, v n))
    rw [tendsto_pi_nhds]
    exact fun p => ((hc p).tendsto t).comp (hu.prodMk_nhds hv)
  have hm : Measurable Ψ₀ :=
    (measurable_uncurry_of_continuous_of_measurable hc hmsec).comp measurable_swap
  have hz (p : L) : Ψ₀ (p, (0, 0)) = 0 := by
    by_cases hp : p ∈ good <;> simp [Ψ₀, hp, f]
  refine ⟨Ψ₀, hm, ⟨hx, hy, ?_⟩, hz, hae.mono ?_⟩
  · intro x y
    simp_rw [hz, sub_zero]
    exact (hmsec _).aemeasurable
  · intro p hp x y
    simp only [Ψ₀, hp, ite_true, f]

private theorem totalVariation_toSignedMeasure {L : Type} [MeasurableSpace L] (μ : Measure L)
    [IsFiniteMeasure μ] : μ.toSignedMeasure.totalVariation = μ := by
  let J : JordanDecomposition L := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hJ : μ.toSignedMeasure.toJordanDecomposition = J :=
    SignedMeasure.toJordanDecomposition_eq (by simp [J, JordanDecomposition.toSignedMeasure])
  simp [SignedMeasure.totalVariation, hJ, J]

private theorem twoSlot_traceBound (hUnary : PinnedGradientEnergyUnaryGradientPriceStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : ℝ≥0) (μ ν : Measure Level)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≪ freeMeasure D) (hν : ν ≪ freeMeasure D)
    (hLp : MemLp (fun q => (μ.rnDeriv (freeMeasure D) q).toReal +
      (ν.rnDeriv (freeMeasure D) q).toReal) 2 (freeMeasure D)) :
    ∀ K tag, SectionFive D K tag →
    (4 * (a : ℝ)^2 / (D.N : ℝ)^2) *
        (∫ q, ((μ.rnDeriv (freeMeasure D) q).toReal + (ν.rnDeriv (freeMeasure D) q).toReal)^2 *
          plantedPinTrace D q ∂freeMeasure D) ≤
    (16 * (a : ℝ)^2 / clockMass D.N D.β D.ρ) *
        ∫ q, ((μ.rnDeriv (freeMeasure D) q).toReal + (ν.rnDeriv (freeMeasure D) q).toReal)^2 /
          cdf D q ∂freeMeasure D := by
  let Λ := (μ + ν).toSignedMeasure
  have hΛ : Λ.totalVariation.map id = μ + ν := by rw [Measure.map_id, totalVariation_toSignedMeasure]
  have hslots : ∀ slot ∈ ([id] : List (Level → Level)),
      Measurable slot ∧ Λ.totalVariation.map slot ≪ freeMeasure D := by
    intro slot hs
    simp only [List.mem_singleton] at hs
    subst slot
    rw [hΛ]
    exact ⟨measurable_id, hμ.add_left hν⟩
  have hzero : AnchoredPinTest Λ.totalVariation a (fun _ => 0) :=
    ⟨fun _ _ => LipschitzWith.const' _, fun _ _ => LipschitzWith.const' _,
      fun _ _ => by simp⟩
  have heq : (fun q => ((Λ.totalVariation.map id).rnDeriv (freeMeasure D) q).toReal)
      =ᵐ[freeMeasure D] (fun q => (μ.rnDeriv (freeMeasure D) q).toReal +
        (ν.rnDeriv (freeMeasure D) q).toReal) := by
    rw [hΛ]
    let : IsFiniteMeasure (freeMeasure D) :=
      QuantitativeFollowup.parisiFreeMeasure_finite _ _
    filter_upwards [Measure.rnDeriv_add' μ ν (freeMeasure D), μ.rnDeriv_ne_top (freeMeasure D),
      ν.rnDeriv_ne_top (freeMeasure D)] with q he hm hn
    exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_add hm hn)
  have hLp' := MemLp.ae_eq heq.symm hLp
  obtain ⟨_, _, _, _, _, _, htrace⟩ :=
    hUnary D hN ht Λ a (fun _ => 0) hzero hslots (by simpa using hLp')
  intro K tag htag
  have hbound := htrace K tag htag
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbound
  convert hbound using 2 <;> apply integral_congr_ae <;>
    filter_upwards [heq] with q hq <;> rw [hq]

private theorem mixed_gradient_pairing
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : E × H → ℝ) (hP : ContDiff ℝ 2 P) (z v : E) (e : H) :
    inner ℝ (fderiv ℝ (fun t => gradient (fun x => P (x, t)) z) 0 e) v =
      inner ℝ (fderiv ℝ (fun x => gradient (fun t => P (x, t)) 0) z v) e := by
  let L := ContinuousLinearMap.inl ℝ E H
  let R := ContinuousLinearMap.inr ℝ E H
  let CL := (ContinuousLinearMap.compL ℝ E (E × H) ℝ).flip L
  let CR := (ContinuousLinearMap.compL ℝ H (E × H) ℝ).flip R
  let DL := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let DR := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fderiv ℝ (fderiv ℝ P) (z, 0)
  have h₁ := hP.differentiable (by norm_num)
  have h₂ := (hP.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hl : (fun t => gradient (fun x => P (x,t)) z) =
      fun t => (DL.comp CL) (fderiv ℝ P (z,t)) := by
    funext t
    have hf : fderiv ℝ (fun x => P (x,t)) z = CL (fderiv ℝ P (z,t)) :=
      ((h₁ (z,t)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)).fderiv
    rw [gradient, hf]
    rfl
  have hr : (fun x => gradient (fun t => P (x,t)) 0) =
      fun x => (DR.comp CR) (fderiv ℝ P (x,0)) := by
    funext x
    have hf : fderiv ℝ (fun t => P (x,t)) 0 = CR (fderiv ℝ P (x,0)) :=
      ((h₁ (x,0)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).fderiv
    rw [gradient, hf]
    rfl
  have hdl := ((DL.comp CL).hasFDerivAt.comp 0
    ((h₂ (z,0)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right z 0))).fderiv
  have hdr := ((DR.comp CR).hasFDerivAt.comp z
    ((h₂ (z,0)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z (0 : H)))).fderiv
  simp only [Function.comp_def] at hdl hdr
  rw [hl, hr, hdl, hdr]
  change inner ℝ (DL (CL (D (0,e)))) v = inner ℝ (DR (CR (D (v,0)))) e
  rw [show inner ℝ (DL (CL (D (0,e)))) v = D (0,e) (v,0) from
    InnerProductSpace.toDual_symm_apply,
    show inner ℝ (DR (CR (D (v,0)))) e = D (v,0) (0,e) from
    InnerProductSpace.toDual_symm_apply]
  exact (hP.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

private def liftedPinState {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (i : Fin (k+2)) :
    VectorGaussianSpace N k →L[ℝ] VectorParameter N :=
  vectorEuclideanStateLinear G.scheme G.β (1-G.ρ) i.succ.val + Real.sqrt ε •
    ((0 : VectorGaussianSpace N k →L[ℝ] (Couplings N × ℝ)).prod
      ((ContinuousLinearMap.proj (0 : Fin (k+2))).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (vectorEuclideanCoordinatesLinear N k))))

private theorem liftedPinState_apply {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :
    liftedPinState G ε i z = ((vectorEuclideanCoordinates N k z).1, G.field ε i z) := by
  have hi : Fin.ofNat (k+3) i.succ.val = i.succ :=
    Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
  simp only [liftedPinState, add_apply, smul_apply,
    vectorEuclideanStateLinear_apply, hi, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    vectorEuclideanCoordinatesLinear_apply, FinitePinGrid.field]
  apply Prod.ext
  · change (vectorCoordinateHistory G.scheme G.β (1-G.ρ)
        (vectorEuclideanCoordinates N k z) i.succ).1 +
        Real.sqrt ε • (0 : Couplings N × ℝ) = (vectorEuclideanCoordinates N k z).1
    rw [vectorCoordinateHistory_disorder, smul_zero, add_zero]
  · rfl

private theorem contDiff_pinValue {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) :
    ContDiff ℝ ∞ (fun p : VectorGaussianSpace N k × Field N => G.value ε i p.1 p.2) := by
  let L := (liftedPinState G ε i).coprod (ContinuousLinearMap.inr ℝ (Couplings N × ℝ) (Field N))
  let f (p : VectorParameter N) := vectorRecursion G.scheme G.β (1-G.ρ) p.1 (k+1-i.val) p.2
  have he : (fun p : VectorGaussianSpace N k × Field N => G.value ε i p.1 p.2) = f ∘ L := by
    funext p
    simp [f, L, ContinuousLinearMap.coprod_apply, liftedPinState_apply, FinitePinGrid.value]
  rw [he]
  exact (contDiff_vectorRecursion_joint G.scheme G.β (1-G.ρ) _).comp L.contDiff

private def finitePinMean {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) : Field N :=
  vectorMagnetization G.scheme G.β (1-G.ρ) (liftedPinState G ε i z).1 (k+1-i.val)
    (liftedPinState G ε i z).2

private theorem finitePinMean_eq_gradient {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :
    finitePinMean G ε i z = gradient (G.value ε i z) 0 := by
  rw [finitePinMean, liftedPinState_apply, vectorMagnetization_eq_gradient]
  unfold gradient FinitePinGrid.value
  rw [fderiv_comp_add_left, add_zero]

private def finitePinArgument {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (i : Fin (k+2)) (c : ℝ) (z : VectorGaussianSpace N k) : ℝ :=
  2 * normalizedSpinScore (finitePinMean G ε i z) σ - c

private theorem boundedJets_finitePinArgument {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (i : Fin (k+2)) (c : ℝ) :
    BoundedJets (finitePinArgument G ε σ i c) := by
  let v (l : Fin N) (z : VectorGaussianSpace N k) := finitePinMean G ε i z l
  have hv (l : Fin N) : BoundedJets (v l) :=
    (boundedJets_vectorMagnetization_component G.scheme G.β (1-G.ρ) (k+1-i.val) l).comp_linear
      (liftedPinState G ε i)
  have hdot := boundedJets_finite_sum Finset.univ
    (fun l z => Paper.spinSign (σ l) * v l z) (fun l _ => (hv l).const_mul _)
  have hsq := boundedJets_finite_sum Finset.univ
    (fun l z => v l z * v l z) (fun l _ => (hv l).mul (hv l))
  have hh := ((hdot.add (hsq.const_mul (-1/2))).const_mul (2 / (N : ℝ))).add
    (boundedJets_const (-c))
  convert hh using 1
  funext z
  unfold finitePinArgument normalizedSpinScore fieldDot
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [v, pow_two]
  simp_rw [mul_comm (finitePinMean G ε i z _) (Paper.spinSign (σ _))]
  ring

private theorem gradient_finitePinArgument {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (i : Fin (k+2)) (c : ℝ) (z : VectorGaussianSpace N k) :
    gradient (finitePinArgument G ε σ i c) z =
      (2 / (N : ℝ)) • G.mixedHessian ε i z (spinVector σ - finitePinMean G ε i z) := by
  let m := finitePinMean G ε i
  have hm : Differentiable ℝ m := by
    apply (differentiable_piLp 2).2
    intro l
    exact ((boundedJets_vectorMagnetization_component G.scheme G.β (1-G.ρ) (k+1-i.val) l).comp_linear
      (liftedPinState G ε i)).1.differentiable (by simp)
  have hscore : finitePinArgument G ε σ i c = fun x =>
      2 * normalizedMeanScore m (spinVector σ) N x - c :=
    funext fun x => by simp only [finitePinArgument, normalizedSpinScore, normalizedMeanScore,
      fieldDot_eq_inner, m]
  have hd : Differentiable ℝ (normalizedMeanScore m (spinVector σ) N) := by
    unfold normalizedMeanScore
    have hinner : Differentiable ℝ (fun x => inner ℝ (m x) (spinVector σ)) :=
      hm.inner ℝ (differentiable_const (spinVector σ))
    have hnorm : Differentiable ℝ (fun x => ‖m x‖ ^ 2 / 2) :=
      fun x => by simpa only [div_eq_mul_inv, Pi.pow_apply] using
        ((hm x).hasFDerivAt.norm_sq.differentiableAt).mul_const ((2 : ℝ)⁻¹)
    have hsub : Differentiable ℝ (fun x => inner ℝ (m x) (spinVector σ) - ‖m x‖ ^ 2 / 2) :=
      hinner.sub hnorm
    simpa only [div_eq_mul_inv] using hsub.mul_const ((N : ℝ)⁻¹)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, real_inner_smul_left, hscore, fderiv_sub_const,
    fderiv_const_mul (hd z) _, smul_apply, smul_eq_mul,
    fderiv_normalizedMeanScore _ _ _ hm]
  change _ = _ * inner ℝ (G.mixedHessian ε i z (spinVector σ - m z)) v
  have hmix := mixed_gradient_pairing _ ((contDiff_pinValue G ε i).of_le (by simp)) z v
    (spinVector σ - m z)
  change inner ℝ (G.mixedHessian ε i z (spinVector σ - m z)) v =
    inner ℝ (fderiv ℝ (fun x => gradient (G.value ε i x) 0) z v) (spinVector σ - m z) at hmix
  rw [hmix, ← funext (finitePinMean_eq_gradient G ε i)]
  ring

private theorem gradient_comp_finite
    {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E → I → ℝ) (Φ : (I → ℝ) → ℝ) (z : E)
    (hA : ∀ i, DifferentiableAt ℝ (fun u => A u i) z)
    (hΦ : DifferentiableAt ℝ Φ (A z)) :
    gradient (Φ ∘ A) z =
      ∑ i, (fderiv ℝ Φ (A z) (Pi.single i 1)) • gradient (fun u => A u i) z := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, fderiv_comp z hΦ (differentiableAt_pi.2 hA), fderiv_pi hA,
    ContinuousLinearMap.comp_apply, sum_inner]
  let b (i : I) := fderiv ℝ (fun u => A u i) z v
  change (fderiv ℝ Φ (A z)) b = _
  have hb : (∑ i, Pi.single i (b i)) = b := by
    ext i
    simp [Pi.single_apply]
  rw [← hb, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsingle : Pi.single i (b i) = b i • (Pi.single i (1 : ℝ)) := by
    ext j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm hij)]
  rw [hsingle, map_smul, real_inner_smul_left, inner_gradient_left, smul_eq_mul]
  exact mul_comm _ _

private theorem finitePinGrid_freeMass_nonneg {N k : ℕ} (G : FinitePinGrid N k)
    (i : Fin (k+2)) : 0 ≤ G.freeMass i := by
  unfold FinitePinGrid.freeMass
  by_cases h₀ : i = 0
  · subst i
    simpa using sub_nonneg.mpr G.floorLeRoot
  by_cases hi : i.val = k+1
  · simp [h₀, hi, G.scheme.m_top]
  · simp only [ite_eq_right h₀, ite_eq_right hi, sub_nonneg]
    exact G.scheme.m_mono i.val (by omega)

private theorem finitePinGrid_fieldHessian_eq {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :
    G.fieldHessian ε i z =
      vectorFieldHessian G.scheme G.β (1-G.ρ) (liftedPinState G ε i z).1
        (k+1-i.val) (liftedPinState G ε i z).2 := by
  rw [liftedPinState_apply]
  unfold FinitePinGrid.fieldHessian vectorFieldHessian hessianOperator
  let U := vectorRecursion G.scheme G.β (1-G.ρ) (vectorEuclideanCoordinates N k z).1 (k+1-i.val)
  let x := G.field ε i z
  change _ ∘L fderiv ℝ (fderiv ℝ (fun e => U (x+e))) 0 = _ ∘L fderiv ℝ (fderiv ℝ U) x
  have h₁ : fderiv ℝ (fun e => U (x+e)) = fun e => fderiv ℝ U (x+e) :=
    funext fun _ => fderiv_comp_add_left x
  rw [h₁, fderiv_comp_add_left x, add_zero]

private def pinResidualEnergy {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (σ : Configuration N) (z : VectorGaussianSpace N k) : ℝ :=
  let r := spinVector σ - finitePinMean G ε i z
  inner ℝ r (G.fieldHessian ε i z r)

private theorem pinResidualEnergy_nonneg {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (σ : Configuration N) (z : VectorGaussianSpace N k) :
    0 ≤ pinResidualEnergy G ε i σ z := by
  unfold pinResidualEnergy
  rw [finitePinGrid_fieldHessian_eq]
  exact vectorFieldHessian_quadratic_nonneg _ _ _ _ _ _ _

private theorem finitePin_inverseEnergy_le {N k : ℕ}
    (h : FinitePinnedPosteriorBlockHessianCutoffStatement) (hN : 0 < N)
    (G : FinitePinGrid N k) (ε : ℝ) (hε : 0 < ε) (σ : Configuration N)
    (c ρ : Fin (k+2) → ℝ) (a : ℝ≥0) (hρ : ∀ i, 0 ≤ ρ i)
    (Φ : (Fin (k+2) → ℝ) → ℝ) (hΦ : Differentiable ℝ Φ)
    (hpartial : ∀ x i, |fderiv ℝ Φ x (Pi.single i 1)| ≤ G.freeMass i * (a : ℝ) * ρ i)
    (z : VectorGaussianSpace N k) :
    G.inverseEnergy ε σ (fun u => Φ (fun i => finitePinArgument G ε σ i (c i) u)) z ≤
      (4 * (a : ℝ)^2 / (N : ℝ)^2) *
        ∑ i, G.freeMass i * (ρ i)^2 * pinResidualEnergy G ε i σ z := by
  let A (u : VectorGaussianSpace N k) (i : Fin (k+2)) := finitePinArgument G ε σ i (c i) u
  let d (i : Fin (k+2)) := fderiv ℝ Φ (A z) (Pi.single i 1)
  let r (i : Fin (k+2)) := spinVector σ - finitePinMean G ε i z
  let f (i : Fin (k+2)) : ℝ := d i / G.freeMass i * (2 / (N : ℝ))
  let e (i : Fin (k+2)) := f i • r i
  have hA (i : Fin (k+2)) : DifferentiableAt ℝ (fun u => A u i) z :=
    ((boundedJets_finitePinArgument G ε σ i (c i)).1.differentiable (by simp)) z
  have hg : gradient (Φ ∘ A) z = ∑ i, G.freeMass i • G.mixedHessian ε i z (e i) := by
    rw [gradient_comp_finite A Φ z hA (hΦ _)]
    apply Finset.sum_congr rfl
    intro i _
    change d i • gradient (finitePinArgument G ε σ i (c i)) z = _
    rw [gradient_finitePinArgument]
    simp only [e, map_smul, smul_smul, f]
    congr 1
    by_cases hi : G.freeMass i = 0
    · have hd : d i = 0 := abs_eq_zero.mp (by
        have hb := hpartial (A z) i
        simp only [hi, zero_mul] at hb
        exact le_antisymm hb (abs_nonneg _))
      simp [hi, hd]
    · field_simp
  have hcoeff (i : Fin (k+2)) : |f i| ≤ (a : ℝ) * ρ i * (2 / (N : ℝ)) := by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    rw [show f i = _ from rfl, abs_mul, abs_div,
      abs_of_nonneg (finitePinGrid_freeMass_nonneg G i), abs_of_pos (div_pos two_pos hN')]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases hi : G.freeMass i = 0
    · simp only [hi, div_zero]
      exact mul_nonneg a.coe_nonneg (hρ i)
    · exact (div_le_iff₀ (lt_of_le_of_ne (finitePinGrid_freeMass_nonneg G i) (Ne.symm hi))).2
        (by simpa only [d, mul_assoc, mul_comm (G.freeMass i)] using hpartial (A z) i)
  refine ((h N k G hN).2.1 ε hε σ (Φ ∘ A) z e hg).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : inner ℝ (e i) (G.fieldHessian ε i z (e i)) =
      (f i)^2 * pinResidualEnergy G ε i σ z := by
    simp only [e, map_smul, real_inner_smul_left, real_inner_smul_right, pinResidualEnergy, r]
    ring
  rw [he]
  have hsq : (f i)^2 ≤ (4 * (a : ℝ)^2 / (N : ℝ)^2) * (ρ i)^2 := by
    calc
      (f i)^2 = |f i| ^ 2 := (sq_abs _).symm
      _ ≤ ((a : ℝ) * ρ i * (2 / (N : ℝ)))^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hcoeff i) _
      _ = _ := by ring
  calc
    G.freeMass i * ((f i)^2 * pinResidualEnergy G ε i σ z)
      ≤ G.freeMass i * (((4 * (a : ℝ)^2 / (N : ℝ)^2) * (ρ i)^2) * pinResidualEnergy G ε i σ z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq
          (pinResidualEnergy_nonneg G ε i σ z)) (finitePinGrid_freeMass_nonneg G i)
    _ = _ := by ring

private theorem finitePinArgument_bound {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (i : Fin (k+2)) (c : ℝ) (z : VectorGaussianSpace N k) :
    |finitePinArgument G ε σ i c z| ≤ 3 + |c| := by
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have h := normalizedSpinScore_bound (finitePinMean G ε i z) σ
    (fun l => vectorMagnetization_component_bound _ _ _ _ _ _ l)
  linarith

private theorem finitePinArgument_gauge {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (η σ : Configuration N) (i : Fin (k+2)) (c : ℝ) (z : VectorGaussianSpace N k) :
    finitePinArgument G ε σ i c (vectorGaussianGauge η z) =
      finitePinArgument G ε (spinGauge η σ) i c z := by
  have hstate : liftedPinState G ε i (vectorGaussianGauge η z) =
      stateGauge η (liftedPinState G ε i z) := by
    rw [liftedPinState_apply, liftedPinState_apply]
    dsimp only [FinitePinGrid.field, stateGauge]
    rw [vectorEuclideanHistory_gauge, vectorEuclideanCoordinates_gauge]
    simp only [stateGauge, map_add, map_smul]
  have hm : finitePinMean G ε i (vectorGaussianGauge η z) =
      fieldGauge η (finitePinMean G ε i z) := by
    unfold finitePinMean
    rw [hstate]
    exact vectorMagnetization_gauge _ _ _ _ _ _ _
  have hn (x : Field N) : ‖fieldGauge η x‖ = ‖x‖ :=
    (FourPapersCommon.coordinateSignEquiv _ (abs_spinSign η)).norm_map x
  simp only [finitePinArgument, normalizedSpinScore, hm, fieldDot_gauge, hn]

private theorem pinResidualEnergy_eq {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (σ : Configuration N) (z : VectorGaussianSpace N k) :
    pinResidualEnergy G ε i σ z =
      vectorSpinHessianEnergy G.scheme G.β (1-G.ρ) (k+1-i.val) σ (liftedPinState G ε i z) := by
  unfold pinResidualEnergy
  rw [finitePinGrid_fieldHessian_eq]
  rfl

private theorem continuous_liftedPinState_parameter {N k : ℕ} (G : FinitePinGrid N k)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :
    Continuous (fun ε : ℝ => liftedPinState G ε i z) := by
  simp only [liftedPinState, add_apply, smul_apply]
  exact continuous_const.add (Real.continuous_sqrt.smul continuous_const)

private theorem continuous_finitePinArgument_parameter {N k : ℕ} (G : FinitePinGrid N k)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) (σ : Configuration N) (c : ℝ) :
    Continuous (fun ε : ℝ => finitePinArgument G ε σ i c z) := by
  unfold finitePinArgument finitePinMean
  have hm := (contDiff_vectorMagnetization_joint G.scheme G.β (1-G.ρ) (k+1-i.val)).continuous.comp
    (continuous_liftedPinState_parameter G i z)
  exact (continuous_const.mul ((continuous_normalizedSpinScore σ).comp hm)).sub continuous_const

private theorem finitePin_variance_smooth {N k : ℕ}
    (h : FinitePinnedPosteriorStatement) (hN : 0 < N) (G : FinitePinGrid N k)
    (c ρ : Fin (k+2) → ℝ) (a : ℝ≥0) (hρ : ∀ i, 0 ≤ ρ i)
    (Φ : (Fin (k+2) → ℝ) → ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    (hpartial : ∀ x i, |fderiv ℝ Φ x (Pi.single i 1)| ≤ G.freeMass i * (a : ℝ) * ρ i) :
    variance (fun p => Φ (fun i => finitePinArgument G 0 p.2 i (c i) p.1)) (G.markedLaw 0) ≤
      (4 * (a : ℝ)^2 / (N : ℝ)^2) *
        ∑ i, G.freeMass i * (ρ i)^2 *
          ∫ p, pinResidualEnergy G 0 i p.2 p.1 ∂G.markedLaw 0 := by
  classical
  let A (ε : ℝ) (σ : Configuration N) (z : VectorGaussianSpace N k) (i : Fin (k+2)) :=
    finitePinArgument G ε σ i (c i) z
  let F (ε : ℝ) (p : VectorGaussianSpace N k × Configuration N) := Φ (A ε p.2 p.1)
  let E (ε : ℝ) (p : VectorGaussianSpace N k × Configuration N) :=
    (4 * (a : ℝ)^2 / (N : ℝ)^2) * ∑ i, G.freeMass i * (ρ i)^2 * pinResidualEnergy G ε i p.2 p.1
  let P := G.markedLaw
  have hA (ε : ℝ) (σ : Configuration N) : ContDiff ℝ ∞ (A ε σ) :=
    contDiff_pi.2 fun i => (boundedJets_finitePinArgument G ε σ i (c i)).1
  have hF (ε : ℝ) (σ : Configuration N) : ContDiff ℝ ∞ (fun z => F ε (z,σ)) :=
    hΦ.comp (hA ε σ)
  have hFm (ε : ℝ) : Measurable (F ε) :=
    measurable_from_prod_countable_left fun σ => (hF ε σ).continuous.measurable
  let K := Set.pi Set.univ (fun i : Fin (k+2) => Icc (-(3+|c i|)) (3+|c i|))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hAK ε σ z : A ε σ z ∈ K :=
    fun i _ => abs_le.mp (finitePinArgument_bound G ε σ i (c i) z)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  have hFB ε p : |F ε p| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB (A ε p.2 p.1) (hAK ε p.2 p.1)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (hΦ.fderiv_right (m := 0) (by simp)).continuous.continuousOn
  have hSmooth (ε : ℝ) : BoundedSmoothPinTest (fun z σ => F ε (z,σ)) := by
    choose b hb hb' using fun (σ : Configuration N) (i : Fin (k+2)) =>
      (boundedJets_finitePinArgument G ε σ i (c i)).2 1
    let C := ∑ σ, ∑ i, b σ i
    have hC : 0 ≤ C := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => hb σ i
    have hAb σ z : ‖fderiv ℝ (A ε σ) z‖ ≤ C := by
      have hd (i : Fin (k+2)) : DifferentiableAt ℝ (fun w => A ε σ w i) z :=
        ((boundedJets_finitePinArgument G ε σ i (c i)).1.differentiable (by simp)) z
      rw [fderiv_pi hd]
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro u
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      change ‖fderiv ℝ (fun w => A ε σ w i) z u‖ ≤ C * ‖u‖
      have hbi : ‖fderiv ℝ (fun w => A ε σ w i) z‖ ≤ b σ i := by
        rw [← norm_iteratedFDeriv_one]
        exact hb' σ i z
      have hle : b σ i ≤ C :=
        (Finset.single_le_sum (fun j _ => hb σ j) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (fun τ _ => Finset.sum_nonneg fun j _ => hb τ j) (Finset.mem_univ σ))
      exact ((fderiv ℝ (fun w => A ε σ w i) z).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hbi.trans hle) (norm_nonneg _))
    refine ⟨hF ε, max B (D*C), fun z σ => ⟨(hFB ε _).trans (le_max_left _ _), ?_⟩⟩
    change ‖fderiv ℝ (Φ ∘ A ε σ) z‖ ≤ _
    rw [fderiv_comp z (hΦ.differentiable (by simp) _) ((hA ε σ).differentiable (by simp) z)]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hD _ (hAK ε σ z)) (hAb σ z) (norm_nonneg _)
        ((norm_nonneg _).trans (hD _ (hAK ε σ z))))).trans (le_max_right _ _)
  have hGauge ε : PinGaugeInvariant (fun z σ => F ε (z,σ)) := by
    intro η σ z
    change Φ (A ε σ (vectorGaussianGauge η z)) = Φ (A ε (spinGauge η σ) z)
    congr 1
    exact funext fun i => finitePinArgument_gauge G ε η σ i (c i) z
  have hR ε i σ : Continuous (pinResidualEnergy G ε i σ) := by
    change Continuous (fun z => pinResidualEnergy G ε i σ z)
    simp_rw [pinResidualEnergy_eq]
    exact (continuous_vectorSpinHessianEnergy _ _ _ _ _).comp (liftedPinState G ε i).continuous
  choose b hb hRb using fun i : Fin (k+2) =>
    exists_vectorSpinHessianEnergy_bound (n := N) G.scheme G.β (1-G.ρ) (k+1-i.val)
  have hEb ε p : |E ε p| ≤ (4 * (a : ℝ)^2 / (N : ℝ)^2) *
        ∑ i, G.freeMass i * (ρ i)^2 * b i := by
    have hpos : 0 ≤ E ε p := by
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (finitePinGrid_freeMass_nonneg G i) (sq_nonneg _))
        (pinResidualEnergy_nonneg G ε i p.2 p.1)
    rw [abs_of_nonneg hpos]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rw [pinResidualEnergy_eq]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hRb i _ _))
      (mul_nonneg (finitePinGrid_freeMass_nonneg G i) (sq_nonneg _))
  have hEm ε : Measurable (E ε) := by
    apply measurable_from_prod_countable_left
    exact fun σ => (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (hR ε i σ))).measurable
  have hFc (p : VectorGaussianSpace N k × Configuration N) : Continuous (fun ε => F ε p) :=
    hΦ.continuous.comp (continuous_pi fun i => continuous_finitePinArgument_parameter G i p.1 p.2 (c i))
  have hEc (p : VectorGaussianSpace N k × Configuration N) : Continuous (fun ε => E ε p) := by
    simp only [E, pinResidualEnergy_eq]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_vectorSpinHessianEnergy _ _ _ _ _).comp (continuous_liftedPinState_parameter G i p.1)))
  have hP ε (hε : 0 ≤ ε) : IsProbabilityMeasure (P ε) := (h.1 N k G hN ε hε).2.1
  have hLp ε (hε : 0 ≤ ε) : MemLp (F ε) 2 (P ε) := by
    let := hP ε hε
    exact MemLp.of_bound (hFm ε).aestronglyMeasurable B
      (.of_forall fun p => by simpa only [Real.norm_eq_abs] using hFB ε p)
  have hlim (j : ℕ) :
      Tendsto (fun ε => ∫ p, (F ε p)^j ∂P ε) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, (F 0 p)^j ∂P 0)) :=
    (h.2 N k G hN).2.2 (fun ε p => (F ε p)^j) (fun ε => (hFm ε).pow_const _) ⟨B^j,
      fun ε _ p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hFB ε p) _⟩
      (fun p => ((hFc p).continuousAt.tendsto.pow j).mono_left nhdsWithin_le_nhds)
  have hlimV : Tendsto (fun ε => variance (F ε) (P ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (variance (F 0) (P 0))) := by
    let := hP 0 le_rfl
    simp only [variance_eq_sub (hLp 0 le_rfl), Pi.pow_apply]
    have hlim' := (hlim 2).sub ((hlim 1).pow 2)
    simp only [pow_one] at hlim'
    apply hlim'.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε he
    have hε : 0 ≤ ε := le_of_lt (mem_Ioi.mp he)
    let := hP ε hε
    simp only [variance_eq_sub (hLp ε hε), Pi.pow_apply]
  have hlimE : Tendsto (fun ε => ∫ p, E ε p ∂P ε) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, E 0 p ∂P 0)) :=
    (h.2 N k G hN).2.2 E hEm ⟨_, fun ε _ p => hEb ε p⟩
      (fun p => (hEc p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hV : variance (F 0) (P 0) ≤ ∫ p, E 0 p ∂P 0 := by
    apply le_of_tendsto_of_tendsto hlimV hlimE
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε he
    have hε : 0 < ε := mem_Ioi.mp he
    let := hP ε hε.le
    apply (((h.2 N k G hN).1 ε hε.le _ (hSmooth ε)).2 (hGauge ε)).trans
    by_cases hi : Integrable (fun p : VectorGaussianSpace N k × Configuration N =>
        G.inverseEnergy ε p.2 (fun z => F ε (z,p.2)) p.1) (P ε)
    · apply integral_mono hi
      · apply Integrable.of_bound (hEm ε).aestronglyMeasurable
        exact .of_forall fun p => by rw [Real.norm_eq_abs]; exact hEb ε p
      · exact fun p => finitePin_inverseEnergy_le h.2 hN G ε hε p.2 c ρ a hρ Φ
          (hΦ.differentiable (by simp)) hpartial p.1
    · rw [integral_undef hi]
      exact integral_nonneg fun p => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => mul_nonneg
          (mul_nonneg (finitePinGrid_freeMass_nonneg G i) (sq_nonneg _))
          (pinResidualEnergy_nonneg G ε i p.2 p.1))
  refine hV.trans_eq ?_
  let := hP 0 le_rfl
  have hRi (i : Fin (k+2)) : Integrable (fun p => pinResidualEnergy G 0 i p.2 p.1) (P 0) := by
    apply Integrable.of_bound (C := b i)
    · exact (measurable_from_prod_countable_left fun σ => (hR 0 i σ).measurable).aestronglyMeasurable
    · exact .of_forall fun p => by rw [Real.norm_eq_abs, pinResidualEnergy_eq]; exact hRb i _ _
  dsimp only [E]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hRi i).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

private theorem smooth_pinTest_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (C : ℝ≥0) (hf : LipschitzWith C f)
    (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hshift : ∀ x i t, |f (x + t • Pi.single i 1) - f x| ≤ L i * |t|)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : (ι → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, dist (g x) (f x) ≤ C * δ) ∧
      ∀ x i, |fderiv ℝ g x (Pi.single i 1)| ≤ L i := by
  let φ : ContDiffBump (0 : ι → ℝ) := ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
  let ψ := φ.normed volume
  let g := ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hg : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.continuous.locallyIntegrable
  refine ⟨g, hg, fun x => ?_, ?_⟩
  · apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    exact (hf.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le C.coe_nonneg)
  have hi (x : ι → ℝ) : Integrable (fun y => ψ y * f (x-y)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact φ.continuous_normed.mul (hf.continuous.comp (continuous_const.sub continuous_id))
    · exact φ.hasCompactSupport_normed.mul_right
  have hgs (x : ι → ℝ) (i : ι) (t : ℝ) :
      |g (x+t • Pi.single i 1)-g x| ≤ L i * |t| := by
    let v : ι → ℝ := t • Pi.single i 1
    change |(∫ y, ψ y * f (x+v-y)) - (∫ y, ψ y * f (x-y))| ≤ _
    rw [← integral_sub (hi (x+v)) (hi x), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ y, ψ y * (L i * |t|) := by
        apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        refine .of_forall fun y => ?_
        have hn : 0 ≤ ψ y := φ.nonneg_normed y
        simp only [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
        rw [show x+v-y = (x-y)+v by abel]
        exact mul_le_mul_of_nonneg_left (hshift (x-y) i t) hn
      _ = _ := by rw [integral_mul_const, show (∫ y, ψ y) = 1 from φ.integral_normed, one_mul]
  intro x i
  let e : ι → ℝ := Pi.single i 1
  have hpath : HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hd : HasDerivAt (fun t : ℝ => g (x+t • e)) (fderiv ℝ g x e) 0 := by
    apply HasFDerivAt.comp_hasDerivAt_of_eq _ ((hg.differentiable (by simp) x).hasFDerivAt) hpath
    simp
  rw [← hd.deriv, ← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (hL i)
  filter_upwards with t
  simpa only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hgs x i t

private theorem finitePin_variance {N k : ℕ}
    (h : FinitePinnedPosteriorStatement) (hN : 0 < N) (G : FinitePinGrid N k)
    (c ρ : Fin (k+2) → ℝ) (a C : ℝ≥0) (hρ : ∀ i, 0 ≤ ρ i)
    (Φ : (Fin (k+2) → ℝ) → ℝ) (hΦ : LipschitzWith C Φ)
    (hshift : ∀ x i t, |Φ (x+t • Pi.single i 1)-Φ x| ≤ G.freeMass i * (a : ℝ) * ρ i * |t|) :
    variance (fun p => Φ (fun i => finitePinArgument G 0 p.2 i (c i) p.1)) (G.markedLaw 0) ≤
      (4 * (a : ℝ)^2 / (N : ℝ)^2) *
        ∑ i, G.freeMass i * (ρ i)^2 *
          ∫ p, pinResidualEnergy G 0 i p.2 p.1 ∂G.markedLaw 0 := by
  let B := fun p : VectorGaussianSpace N k × Configuration N => fun i =>
    finitePinArgument G 0 p.2 i (c i) p.1
  have hm : Measurable B := measurable_from_prod_countable_left fun σ =>
    (continuous_pi fun i => (boundedJets_finitePinArgument G 0 σ i (c i)).1.continuous).measurable
  let Q (n : ℕ) := (1 : ℝ) / ((n:ℝ)+1)
  have hQ : Tendsto Q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hfs hfu hfd using fun n : ℕ => smooth_pinTest_approx Φ C hΦ
    (fun i => G.freeMass i * (a : ℝ) * ρ i)
    (fun i => mul_nonneg (mul_nonneg (finitePinGrid_freeMass_nonneg G i) a.coe_nonneg) (hρ i))
    hshift (Q n) (by dsimp [Q]; positivity)
  let K := Set.pi Set.univ (fun i : Fin (k+2) => Icc (-(3+|c i|)) (3+|c i|))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  have hbound p : ‖Φ (B p)‖ ≤ D :=
    hD _ (fun i _ => abs_le.mp (finitePinArgument_bound G 0 p.2 i (c i) p.1))
  have hB n p : ‖f n (B p)‖ ≤ D + C := by
    have hh := hfu n (B p)
    rw [dist_eq_norm] at hh
    have hQ₁ : Q n ≤ 1 := by dsimp [Q]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    calc
      _ ≤ ‖f n (B p)-Φ (B p)‖ + ‖Φ (B p)‖ := norm_le_norm_sub_add _ _
      _ ≤ (C : ℝ) + D := add_le_add
        (hh.trans (by simpa using mul_le_mul_of_nonneg_left hQ₁ C.coe_nonneg)) (hbound p)
      _ = _ := add_comm _ _
  have ht p : Tendsto (fun n => f n (B p)) atTop (𝓝 (Φ (B p))) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => hfu n (B p))
    simpa only [mul_zero] using hQ.const_mul (C : ℝ)
  let := (h.1 N k G hN 0 le_rfl).2.1
  have hv := FourPapersCommon.tendsto_variance_of_uniform_bound (G.markedLaw 0)
    (fun n => f n ∘ B) (Φ ∘ B)
    (fun n => (hfs n).continuous.measurable.comp hm) (hΦ.continuous.measurable.comp hm)
    (D + C) ((norm_nonneg _).trans (hB 0 (0,fun _ => false))) hB
    (fun p => (hbound p).trans (le_add_of_nonneg_right C.coe_nonneg)) (.of_forall ht)
  exact le_of_tendsto_of_tendsto' hv tendsto_const_nhds fun n =>
    finitePin_variance_smooth h hN G c ρ a hρ (f n) (hfs n) (hfd n)

private def dyadicPinMesh : RetainedMesh (∅ : Set Level) where
  round j := Paper.parisiGridRound (vectorDyadicIndex j)
  measurable j := Paper.measurable_parisiGridRound (vectorDyadicIndex j)
  monotone j := by
    intro x y hxy
    let n := vectorDyadicIndex j
    change (Nat.ceil ((n+1 : ℕ)*(x : ℝ)) : ℝ)/(n+1 : ℕ) ≤
      (Nat.ceil ((n+1 : ℕ)*(y : ℝ)) : ℝ)/(n+1 : ℕ)
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left hxy (by positivity))))
      (by positivity)
  finite j := Paper.finite_range_parisiGridRound (vectorDyadicIndex j)
  zero j := parisiGridRound_zero (vectorDyadicIndex j)
  one j := by
    apply Subtype.ext
    let n := vectorDyadicIndex j
    change (Nat.ceil ((n+1 : ℕ)*(1 : ℝ)) : ℝ)/(n+1 : ℕ) = 1
    rw [mul_one, Nat.ceil_natCast, div_self (by positivity)]
  retain _ _ h := False.elim h
  uniform ε hε := by
    have hlim : Tendsto (fun j => (1 : ℝ) / ((vectorDyadicIndex j : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_vectorDyadicIndex
    filter_upwards [hlim.eventually_lt_const hε] with j hj q
    rw [abs_of_nonneg (sub_nonneg.mpr (Paper.le_parisiGridRound _ _))]
    exact (Paper.parisiGridRound_sub_lt_mesh _ _).le.trans (by simpa using hj.le)

private theorem dyadicPinMesh_nested : NestedRightRounding dyadicPinMesh := by
  refine ⟨fun n q => Paper.le_parisiGridRound _ _, ?_, ?_⟩
  · intro n q
    exact FourPapersCommon.parisiGridRound_refines _ _ 1 (by norm_num) (one_mul _).symm q
  · intro n q
    apply FourPapersCommon.parisiGridRound_refines _ _ 2 (by norm_num)
    simp [vectorDyadicIndex_add_one, pow_succ, mul_comm]

private def dyadicPinGrid (D : Trial) (ht : 0 < D.ρ) (j : ℕ) :
    FinitePinGrid D.N (vectorDyadicIndex j+1) where
  scheme := Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j)
  β := D.β
  ρ := D.ρ
  s := D.s
  rootAtZero := Paper.parisiGridSchemeOverlap_one (vectorDyadicIndex j)
  betaPositive := D.positiveBeta
  fieldTime := ⟨ht, D.timeRange.2⟩
  floor := ⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩
  floorLeRoot := parisiGridRSBScheme_floor D.profile.val D.s D.profile.property (vectorDyadicIndex j)

private theorem finitePinGrid_level_coe {N k : ℕ} (G : FinitePinGrid N k)
    (i : Fin (k+2)) : (G.level i : ℝ) = G.scheme.q (i.val+1) := by
  unfold FinitePinGrid.level
  rw [projIcc_of_mem]
  exact ⟨G.scheme.q_nonneg (by omega), G.scheme.q_le_one (by omega)⟩

private theorem finitePinGrid_freeMass_last {N k : ℕ} (G : FinitePinGrid N k) :
    G.freeMass (Fin.last (k+1)) = 0 := by
  have hne : Fin.last (k+1) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  simp [FinitePinGrid.freeMass, hne, G.scheme.m_top]

private theorem finitePinGrid_measure_split {N k : ℕ} (G : FinitePinGrid N k) :
    (Paper.parisiSchemeMeasure G.scheme : Measure Level) =
      ENNReal.ofReal G.s • Measure.dirac (0 : Level) +
      ∑ i, ENNReal.ofReal (G.freeMass i) • Measure.dirac (G.level i) := by
  classical
  have hatom (i : Fin (k+1)) : G.level i.castSucc = Paper.parisiSchemeAtom G.scheme i :=
    Subtype.ext (finitePinGrid_level_coe G i.castSucc)
  have hz : G.level 0 = 0 := Subtype.ext (by rw [finitePinGrid_level_coe]; exact G.rootAtZero)
  have hmass (i : Fin k) :
      G.freeMass i.succ.castSucc = G.scheme.m (i.val+2) - G.scheme.m (i.val+1) := by
    have hne : i.succ.castSucc ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
    have hlt : i.val+1 ≠ k+1 := by omega
    simp only [FinitePinGrid.freeMass, ite_eq_right hne, Fin.val_castSucc, Fin.val_succ, ite_eq_right hlt]
  have hzMass : G.freeMass (0 : Fin (k+1)).castSucc = G.scheme.m 1 - G.s := by
    rw [Fin.castSucc_zero]
    simp [FinitePinGrid.freeMass]
  have hsplit : ENNReal.ofReal (G.scheme.m 1) =
      ENNReal.ofReal G.s + ENNReal.ofReal (G.scheme.m 1 - G.s) := by
    rw [← ENNReal.ofReal_add G.floor.1.le (sub_nonneg.mpr G.floorLeRoot)]
    congr 1
    ring
  change Paper.parisiSchemeRawMeasure G.scheme = _
  rw [Fin.sum_univ_castSucc (f := fun i => ENNReal.ofReal (G.freeMass i) • Measure.dirac (G.level i))]
  simp only [finitePinGrid_freeMass_last, ENNReal.ofReal_zero, zero_smul, add_zero]
  unfold Paper.parisiSchemeRawMeasure
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hmass, hzMass, hatom, Fin.val_succ, Fin.val_zero, zero_add, G.scheme.m_zero, sub_zero]
  have hza : Paper.parisiSchemeAtom G.scheme 0 = 0 := Subtype.ext G.rootAtZero
  rw [hza, hsplit, add_smul, add_assoc]

private theorem dyadicPinGrid_profile {D : Trial} (ht : 0 < D.ρ) (j : ℕ) :
    (pinRoundedTrial D dyadicPinMesh j).profile.val =
      Paper.parisiSchemeMeasure (dyadicPinGrid D ht j).scheme :=
  (FRSB.parisiSchemeMeasure_grid_eq D.profile.val (vectorDyadicIndex j)).symm

private theorem dyadicPinGrid_profileMatches {D : Trial} (ht : 0 < D.ρ) (j : ℕ) :
    (dyadicPinGrid D ht j).profileMatches (pinRoundedTrial D dyadicPinMesh j) := by
  classical
  let G := dyadicPinGrid D ht j
  refine ⟨rfl, rfl, rfl, fun r => ?_⟩
  let A : Set Level := {q | (q : ℝ) ≤ r}
  have hA : MeasurableSet A := (isClosed_le continuous_subtype_val continuous_const).measurableSet
  change ((↑(pinRoundedTrial D dyadicPinMesh j).profile.val : Measure Level) A).toReal =
    (if 0 ≤ r then G.s else 0) + ∑ i, if (G.level i : ℝ) ≤ r then G.freeMass i else 0
  rw [dyadicPinGrid_profile ht j, finitePinGrid_measure_split]
  change ((ENNReal.ofReal G.s • Measure.dirac (0 : Level) +
      ∑ i, ENNReal.ofReal (G.freeMass i) • Measure.dirac (G.level i)) A).toReal = _
  simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA, A, Set.mem_ofPred_eq, Set.indicator_apply, Pi.one_apply]
  have htop (q : Level) (a : ℝ) :
      ENNReal.ofReal a * (if (q : ℝ) ≤ r then 1 else 0) ≠ (∞ : ℝ≥0∞) := by
    split_ifs <;> simp
  rw [ENNReal.toReal_add (htop 0 G.s) (ENNReal.sum_ne_top.mpr fun i _ => htop _ _),
    ENNReal.toReal_sum (fun i _ => htop _ _)]
  have hterm (q : Level) (a : ℝ) (ha : 0 ≤ a) :
      (ENNReal.ofReal a * (if (q : ℝ) ≤ r then 1 else 0)).toReal =
        if (q : ℝ) ≤ r then a else 0 := by
    split_ifs <;> simp [ENNReal.toReal_ofReal ha]
  rw [hterm 0 G.s G.floor.1.le]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hterm _ _ (finitePinGrid_freeMass_nonneg G i)

private theorem dyadicPinGrid_freeMeasure {D : Trial} (ht : 0 < D.ρ) (j : ℕ) :
    freeMeasure (pinRoundedTrial D dyadicPinMesh j) =
      ∑ i, ENNReal.ofReal ((dyadicPinGrid D ht j).freeMass i) •
        Measure.dirac ((dyadicPinGrid D ht j).level i) := by
  let Dn := pinRoundedTrial D dyadicPinMesh j
  have hDn : Dn.s ∈ Icc (0 : ℝ) 1 :=
    ⟨Dn.floorRange.1.le, Dn.floorRange.2.trans (by norm_num)⟩
  let : IsFiniteMeasure (ENNReal.ofReal Dn.s • Measure.dirac zeroOverlap) := ⟨by
    simp [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_lt_top]⟩
  unfold freeMeasure
  rw [parisiFreeMeasure_eq_sub _ _ hDn Dn.profile.property, dyadicPinGrid_profile ht j,
    finitePinGrid_measure_split, add_comm]
  exact Measure.add_sub_cancel (μ := _) (ν := ENNReal.ofReal Dn.s • Measure.dirac zeroOverlap)

private def physicalPinState (D : Trial) (q : Level) (z : Sample D) : VectorParameter D.N :=
  (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)

private def physicalPinEnergy (D : Trial) (q : Level) (z : Sample D) (σ : Configuration D.N) : ℝ :=
  let r := spinVector σ - spinMean D q z.1
  inner ℝ r (vectorMeasureHessian D.profile.val D.β (oldTime D) q
    (physicalPinState D q z).1 (physicalPinState D q z).2 r)

private theorem physicalPinEnergy_nonneg (D : Trial) (q : Level) (z : Sample D) (σ : Configuration D.N) :
    0 ≤ physicalPinEnergy D q z σ := by
  unfold physicalPinEnergy
  exact vectorMeasureHessianQuadratic_nonneg _ _ _ _ _ _ _

private theorem physicalPinEnergy_bound (D : Trial) (q : Level) (z : Sample D) (σ : Configuration D.N) :
    |physicalPinEnergy D q z σ| ≤ (2 * Real.sqrt (D.N : ℝ)) *
      ((D.N : ℝ) * (2 * Real.sqrt (D.N : ℝ))) := by
  let r := spinVector σ - spinMean D q z.1
  let H := vectorMeasureHessian D.profile.val D.β (oldTime D) q
    (physicalPinState D q z).1 (physicalPinState D q z).2
  have hr : ‖r‖ ≤ 2 * Real.sqrt (D.N : ℝ) := by
    dsimp only [r]
    apply (norm_sub_le _ _).trans
    rw [norm_spinVector]
    have hb := norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q
      (physicalPinState D q z).1 (physicalPinState D q z).2
    change ‖spinMean D q z.1‖ ≤ _ at hb
    linarith
  have hH : ‖H‖ ≤ D.N := norm_vectorMeasureHessian_le _ _ _ (oldTimeBound D) _ _ _
  change |inner ℝ r (H r)| ≤ _
  apply (abs_real_inner_le_norm _ _).trans
  exact mul_le_mul hr (((H.le_opNorm r).trans
      (mul_le_mul hH hr (norm_nonneg _) (Nat.cast_nonneg _))))
    (norm_nonneg _) (by positivity)

private theorem physicalPinState_past (D : Trial) (q : Level) :
    Measurable[brownianPast D q] (physicalPinState D q) := by
  let t := (q : ℝ).toNNReal
  have h := (stronglyMeasurable_initialVectorDisorder D.N t).measurable.prodMk
    ((stronglyAdapted_vectorMeasureState (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) t).measurable)
  exact h.comp (comap_measurable Prod.fst)

private theorem measurable_residualEnergy {N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (M : Ω → Field N) (H : Ω → (Field N →L[ℝ] Field N))
    (hM : Measurable M) (hH : Measurable H) :
    Measurable (fun p : Ω × Configuration N =>
      let r := spinVector p.2 - M p.1
      inner ℝ r (H p.1 r)) := by
  apply measurable_from_prod_countable_left
  intro σ
  let r (x : Ω) := spinVector σ - M x
  have hr : Measurable r := measurable_const.sub hM
  have happ : Continuous (fun p : (Field N →L[ℝ] Field N) × Field N => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hHr : Measurable (fun x => H x (r x)) := happ.measurable.comp (hH.prodMk hr)
  exact Measurable.inner (𝕜 := ℝ) hr hHr

private theorem physicalPinEnergy_past (D : Trial) (q : Level) :
    @Measurable (Sample D × Configuration D.N) ℝ
      ((brownianPast D q).prod inferInstance) inferInstance
      (fun p => physicalPinEnergy D q p.1 p.2) := by
  let m := brownianPast D q
  let M : Sample D → Field D.N := fun z => spinMean D q z.1
  let H : Sample D → (Field D.N →L[ℝ] Field D.N) := fun z =>
    vectorMeasureHessianProcess D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1
  have hfst : @Measurable (Sample D) (VectorDisorderBrownianSample D.N) m
      (vectorBrownianFiltration D.N (q : ℝ).toNNReal) Prod.fst := comap_measurable _
  have hM : Measurable[m] M :=
    (adapted_vectorMeasureSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp hfst
  have hH : Measurable[m] H :=
    (adapted_vectorMeasureHessianProcess D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp hfst
  exact @measurable_residualEnergy D.N (Sample D) m M H hM hH

private theorem physicalPinEnergy_measurable (D : Trial) (q : Level) :
    Measurable (fun z : Sample D => physicalPinEnergy D q z z.2) := by
  let ambient : MeasurableSpace (Sample D) := inferInstance
  let m := brownianPast D q
  let P : Sample D → Sample D × Configuration D.N := fun z => (z, z.2)
  have hm : m ≤ ambient := vectorSpinPast_le D.N _
  have hs : @Measurable (Sample D) (Configuration D.N) ambient inferInstance Prod.snd :=
    @measurable_snd (VectorDisorderBrownianSample D.N) (Configuration D.N) inferInstance inferInstance
  have hP : @Measurable _ _ ambient (m.prod inferInstance) P :=
    (measurable_id'' hm).prodMk hs
  change @Measurable (Sample D) ℝ ambient inferInstance
    ((fun p : Sample D × Configuration D.N => physicalPinEnergy D q p.1 p.2) ∘ P)
  intro s hs
  exact hP (physicalPinEnergy_past D q hs)

private theorem integral_spinResidual_matrix {N : ℕ} (μ : Measure (Configuration N))
    [IsProbabilityMeasure μ] (m : Field N) (H : Matrix (Fin N) (Fin N) ℝ)
    (hm : ∀ i, ∫ σ, Paper.spinSign (σ i) ∂μ = m i) :
    (∫ σ, ∑ i, ∑ j, H i j * (Paper.spinSign (σ i)-m i) * (Paper.spinSign (σ j)-m j) ∂μ) =
      Matrix.trace (H * (Matrix.of fun i j => (∑ σ, Paper.spinSign (σ i) * Paper.spinSign (σ j) * μ.real {σ}) -
        m i * m j : Matrix (Fin N) (Fin N) ℝ)) := by
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_assoc, integral_const_mul]
  have hrew (σ : Configuration N) :
      (Paper.spinSign (σ i)-m i) * (Paper.spinSign (σ j)-m j) =
      (Paper.spinSign (σ j)*Paper.spinSign (σ i) - m j * Paper.spinSign (σ i)) -
        m i * Paper.spinSign (σ j) + m i * m j := by ring
  simp_rw [hrew]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite]
  simp only [integral_const_mul, hm, integral_const, probReal_univ, one_smul]
  have h₂ : (∫ σ, Paper.spinSign (σ j) * Paper.spinSign (σ i) ∂μ) =
      ∑ σ, Paper.spinSign (σ j) * Paper.spinSign (σ i) * μ.real {σ} := by
    rw [integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [smul_eq_mul]
    ring
  rw [h₂]
  ring

private theorem plantedPinTrace_eq_residual (D : Trial) (ht : 0 < D.ρ) (q : Level) :
    plantedPinTrace D q = ∫ z, physicalPinEnergy D q z z.2 ∂physicalLaw D := by
  let ambient : MeasurableSpace (Sample D) := inferInstance
  let μ := physicalLaw D
  let m := brownianPast D q
  let : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hm : m ≤ ambient := vectorSpinPast_le D.N _
  have hF := physicalPinEnergy_past D q
  have hId : @Measurable (Sample D) (Sample D) ambient m id := measurable_id'' hm
  have hFi : Integrable (fun z => physicalPinEnergy D q z z.2) μ := by
    apply Integrable.of_bound (physicalPinEnergy_measurable D q).aestronglyMeasurable
    exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact physicalPinEnergy_bound D q z z.2
  let κ := terminalKernel D q
  have hcond : μ[(fun z => physicalPinEnergy D q z z.2) | m] =ᵐ[μ]
      fun z => ∫ σ, physicalPinEnergy D q z σ ∂κ z := by
    have h := @condExp_prod_ae_eq_integral_condDistrib
      (Sample D) (Sample D) (Configuration D.N) ℝ inferInstance inferInstance inferInstance
      inferInstance ambient μ inferInstance id Prod.snd m (fun p => physicalPinEnergy D q p.1 p.2)
      inferInstance inferInstance hId measurable_snd.aemeasurable hF.stronglyMeasurable hFi
    simpa only [κ, μ, m, brownianPast, physicalLaw, terminalKernel, vectorConditionalTerminalSpinKernel,
      MeasurableSpace.comap_id, id_eq, Kernel.comap_apply] using! h
  have heq := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val
    D.β (oldTime D) D.s (oldTimeBound D) q
  have hM (i : Fin D.N) : ∀ᵐ z ∂μ, ∫ σ, Paper.spinSign (σ i) ∂κ z = spinMean D q z.1 i :=
    (vectorConditionalTerminalSpinKernel_condExp D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q (fun σ => Paper.spinSign (σ i))).symm.trans
      (vectorMeasureSpinPathLaw_spin_condExp D.profile.val D.β (oldTime D) D.s
        D.positiveBeta.ne' (by unfold oldTime; linarith) q i)
  change plantedPinTrace D q = ∫ z, physicalPinEnergy D q z z.2 ∂μ
  rw [← integral_condExp (f := fun z => physicalPinEnergy D q z z.2) hm]
  symm
  apply integral_congr_ae
  filter_upwards [hcond, heq, ae_all_iff.2 hM] with z hz hk hmz
  rw [hz]
  let ν := κ z
  have : IsProbabilityMeasure ν := by dsimp [ν, κ, terminalKernel]; infer_instance
  have hE (σ : Configuration D.N) : physicalPinEnergy D q z σ =
      ∑ i, ∑ j, spinHessian D q z.1 i j *
        (Paper.spinSign (σ i) - spinMean D q z.1 i) * (Paper.spinSign (σ j) - spinMean D q z.1 j) := by
    simpa only [physicalPinEnergy, spinVector, PiLp.sub_apply, WithLp.ofLp_toLp, spinHessian,
      vectorMeasureHessianMatrix, physicalPinState] using
      euclidean_clm_quadratic_eq_sum
        (vectorMeasureHessian D.profile.val D.β (oldTime D) q (physicalPinState D q z).1
          (physicalPinState D q z).2) (spinVector σ - spinMean D q z.1)
  simp_rw [hE]
  rw [integral_spinResidual_matrix ν (spinMean D q z.1) (spinHessian D q z.1) hmz]
  have hC : (Matrix.of fun (i j : Fin D.N) =>
      (∑ σ, Paper.spinSign (σ i) * Paper.spinSign (σ j) * ν.real {σ}) -
      spinMean D q z.1 i * spinMean D q z.1 j) = spinCovariance D q z.1 := by
    ext i j
    simp only [Matrix.of_apply, ν, κ, terminalKernel, spinCovariance, restartSpinWeight]
    rw [hk]
  rw [hC]

private theorem dyadicPinGrid_tail {D : Trial} (ht : 0 < D.ρ) (j : ℕ)
    (i : Fin (vectorDyadicIndex j+3)) (g : Couplings D.N × ℝ) :
    let R := pinRoundedTrial D dyadicPinMesh j
    let G := dyadicPinGrid D ht j
    vectorMeasureTailPotential R.profile.val D.β (oldTime D) (G.level i) g =
      vectorRecursion G.scheme G.β (1-G.ρ) g (vectorDyadicIndex j+2-i.val) := by
  dsimp only
  change vectorMeasureTailPotential (Paper.parisiGridMeasure D.profile.val (vectorDyadicIndex j))
    D.β (oldTime D) ((dyadicPinGrid D ht j).level i) g = _
  rw [vectorMeasureTailPotential_grid_eq_finite D.profile.val j D.β (oldTime D) (oldTimeBound D)]
  rw [finitePinGrid_level_coe (dyadicPinGrid D ht j) i]
  let G := dyadicPinGrid D ht j
  change vectorTailRecursion G.scheme D.β (oldTime D) (G.scheme.q (i.val+1)) g
    ((vectorDyadicIndex j+1)+2) = vectorRecursion G.scheme D.β (oldTime D) g (vectorDyadicIndex j+2-i.val)
  rw [vectorTailRecursion_at_node G.scheme D.β (oldTime D) (i.val+1) (by omega)]
  congr 1
  omega

private theorem dyadicPinGrid_mean_hessian {D : Trial} (ht : 0 < D.ρ) (j : ℕ)
    (i : Fin (vectorDyadicIndex j+3)) (g : Couplings D.N × ℝ) (x : Field D.N) :
    let R := pinRoundedTrial D dyadicPinMesh j
    let G := dyadicPinGrid D ht j
    let q := G.level i
    vectorMeasureGradient R.profile.val D.β (oldTime D) q g x =
      vectorMagnetization G.scheme G.β (1-G.ρ) g (vectorDyadicIndex j+2-i.val) x ∧
    vectorMeasureHessian R.profile.val D.β (oldTime D) q g x =
      vectorFieldHessian G.scheme G.β (1-G.ρ) g (vectorDyadicIndex j+2-i.val) x := by
  let R := pinRoundedTrial D dyadicPinMesh j
  let G := dyadicPinGrid D ht j
  let q := G.level i
  have h := dyadicPinGrid_tail ht j i g
  refine ⟨?_, ?_⟩
  · change vectorMeasureGradient R.profile.val D.β (oldTime D) q g x = _
    rw [vectorMeasureGradient_eq_gradient _ _ _ (oldTimeBound D),
      show vectorMeasureTailPotential R.profile.val D.β (oldTime D) q g = _ from h,
      ← vectorMagnetization_eq_gradient]
  · change vectorMeasureHessian R.profile.val D.β (oldTime D) q g x = _
    rw [vectorMeasureHessian, vectorFieldHessian,
      show vectorMeasureTailPotential R.profile.val D.β (oldTime D) q g = _ from h]

set_option maxHeartbeats 800000 in
private theorem dyadicPin_variance
    (hFin : FinitePinnedPosteriorStatement) (hMark : MarkedLimitStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (j : ℕ)
    (b : Fin (vectorDyadicIndex j+3) → ℝ) (a C : ℝ≥0) (hb : ∀ i, 0 ≤ b i)
    (Φ : (Fin (vectorDyadicIndex j+3) → ℝ) → ℝ) (hΦ : LipschitzWith C Φ)
    (hshift : ∀ x i t, |Φ (x+t • Pi.single i 1)-Φ x| ≤
      (dyadicPinGrid D ht j).freeMass i * (a : ℝ) * b i * |t|) :
    let R := pinRoundedTrial D dyadicPinMesh j
    let G := dyadicPinGrid D ht j
    variance (fun z => Φ (fun i => 2 * spinScore R (G.level i) z)) (physicalLaw R) ≤
      (4 * (a : ℝ)^2 / (D.N : ℝ)^2) *
        ∑ i, G.freeMass i * (b i)^2 * plantedPinTrace R (G.level i) := by
  let R := pinRoundedTrial D dyadicPinMesh j
  let G := dyadicPinGrid D ht j
  let k := vectorDyadicIndex j+1
  let T := (Couplings D.N × ℝ) × ((Fin (k+2) → Field D.N) × Configuration D.N)
  let X (p : VectorGaussianSpace D.N k × Configuration D.N) : T :=
    ((vectorEuclideanCoordinates D.N k p.1).1, (fun i : Fin (k+2) => G.field 0 i p.1), p.2)
  let Y (z : Sample D) : T :=
    (z.1.1, (fun i : Fin (k+2) => (physicalPinState R (G.level i) z).2), z.2)
  have hX : Measurable X := by
    have hf (i : Fin (k+2)) : Measurable (fun p : VectorGaussianSpace D.N k => G.field 0 i p) := by
      simp_rw [← show ∀ p, (liftedPinState G 0 i p).2 = G.field 0 i p from
        fun p => congrArg Prod.snd (liftedPinState_apply G 0 i p)]
      exact (liftedPinState G 0 i).continuous.measurable.snd
    exact (((measurable_vectorEuclideanCoordinates D.N k).fst.comp measurable_fst)).prodMk
      (((Measurable.of_eval hf).comp measurable_fst).prodMk measurable_snd)
  have hY : Measurable Y := by
    have hf (i : Fin (k+2)) : Measurable (fun z : Sample D => (physicalPinState R (G.level i) z).2) :=
      ((physicalPinState_past R (G.level i)).mono (vectorSpinPast_le R.N _) le_rfl).snd
    exact measurable_fst.fst.prodMk ((Measurable.of_eval hf).prodMk measurable_snd)
  have hmap : (G.markedLaw 0).map X = (physicalLaw R).map Y :=
    ((hMark.2.1.1.2 R k G hN ht) (dyadicPinGrid_profileMatches ht j)).1
  let S (i : Fin (k+2)) (p : T) : ℝ :=
    2 * normalizedSpinScore (vectorMagnetization G.scheme G.β (1-G.ρ) p.1 (k+1-i.val) (p.2.1 i)) p.2.2
  let E (i : Fin (k+2)) (p : T) : ℝ :=
    vectorSpinHessianEnergy G.scheme G.β (1-G.ρ) (k+1-i.val) p.2.2 (p.1, p.2.1 i)
  have hpair (i : Fin (k+2)) : Measurable (fun p : T => (p.1, p.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have hS (i : Fin (k+2)) : Measurable (S i) := by
    have hm : Measurable (fun p : T => vectorMagnetization G.scheme G.β (1-G.ρ)
        p.1 (k+1-i.val) (p.2.1 i)) :=
      (contDiff_vectorMagnetization_joint _ _ _ _).continuous.measurable.comp (hpair i)
    have hf : Measurable (fun (r : Field D.N × Configuration D.N) => normalizedSpinScore r.1 r.2) :=
      measurable_from_prod_countable_left fun σ => (continuous_normalizedSpinScore σ).measurable
    exact measurable_const.mul (hf.comp (hm.prodMk measurable_snd.snd))
  have hE (i : Fin (k+2)) : Measurable (E i) := by
    let F (r : VectorParameter D.N × Configuration D.N) :=
      vectorSpinHessianEnergy G.scheme G.β (1-G.ρ) (k+1-i.val) r.2 r.1
    let K (p : T) : VectorParameter D.N × Configuration D.N :=
      ((p.1, p.2.1 i), p.2.2)
    have hf : Measurable F :=
      measurable_from_prod_countable_left fun σ => (continuous_vectorSpinHessianEnergy _ _ _ _ σ).measurable
    have hk : Measurable K := (hpair i).prodMk measurable_snd.snd
    change Measurable (F ∘ K)
    exact hf.comp hk
  have hSX (p : VectorGaussianSpace D.N k × Configuration D.N) (i : Fin (k+2)) :
      S i (X p) = finitePinArgument G 0 p.2 i 0 p.1 := by
    simp only [S, X, finitePinArgument, finitePinMean, liftedPinState_apply, sub_zero] <;> rfl
  have hEX (p : VectorGaussianSpace D.N k × Configuration D.N) (i : Fin (k+2)) :
      E i (X p) = pinResidualEnergy G 0 i p.2 p.1 := by
    simp only [E, X, pinResidualEnergy_eq, liftedPinState_apply] <;> rfl
  have hSY (z : Sample D) (i : Fin (k+2)) : S i (Y z) = 2 * spinScore R (G.level i) z := by
    have hh := dyadicPinGrid_mean_hessian ht j i z.1.1 ((physicalPinState R (G.level i) z).2)
    exact congrArg (fun v => 2 * normalizedSpinScore v z.2) hh.1.symm
  have hEY (z : Sample D) (i : Fin (k+2)) :
      E i (Y z) = physicalPinEnergy R (G.level i) z z.2 := by
    have hh := dyadicPinGrid_mean_hessian ht j i z.1.1 ((physicalPinState R (G.level i) z).2)
    exact congrArg₂ (fun v (H : Field D.N →L[ℝ] Field D.N) =>
      inner ℝ (spinVector z.2 - v) (H (spinVector z.2 - v))) hh.1.symm hh.2.symm
  have hV := finitePin_variance hFin (by omega) G (fun _ => 0) b a C hb Φ hΦ hshift
  let VF (p : T) := Φ (fun i => S i p)
  have hVF : Measurable VF :=
    hΦ.continuous.measurable.comp (Measurable.of_eval hS)
  have hvar : variance (fun p => Φ (fun i => S i (X p))) (G.markedLaw 0) =
      variance (fun z => Φ (fun i => S i (Y z))) (physicalLaw R) := by
    change variance (VF ∘ X) (G.markedLaw 0) = variance (VF ∘ Y) (physicalLaw R)
    calc
      _ = variance VF ((G.markedLaw 0).map X) := (variance_map hVF.aemeasurable hX.aemeasurable).symm
      _ = variance VF ((physicalLaw R).map Y) := congrArg (variance VF) hmap
      _ = _ := variance_map hVF.aemeasurable hY.aemeasurable
  have hi (i : Fin (k+2)) : (∫ p, E i (X p) ∂G.markedLaw 0) = ∫ z, E i (Y z) ∂physicalLaw R := by
    calc
      _ = ∫ p, E i p ∂(G.markedLaw 0).map X :=
        (integral_map hX.aemeasurable (hE i).aestronglyMeasurable).symm
      _ = ∫ p, E i p ∂(physicalLaw R).map Y := congrArg (fun P => ∫ p, E i p ∂P) hmap
      _ = _ := integral_map hY.aemeasurable (hE i).aestronglyMeasurable
  simp_rw [hSX, hSY] at hvar
  rw [hvar] at hV
  have hTrace (i : Fin (k+2)) : (∫ p, pinResidualEnergy G 0 i p.2 p.1 ∂G.markedLaw 0) =
      plantedPinTrace R (G.level i) := by
    calc
      _ = ∫ p, E i (X p) ∂G.markedLaw 0 :=
        integral_congr_ae (.of_forall fun p => (hEX p i).symm)
      _ = ∫ z : Sample D, E i (Y z) ∂physicalLaw R := hi i
      _ = ∫ z : Sample D, physicalPinEnergy R (G.level i) z z.2 ∂physicalLaw R :=
        integral_congr_ae (.of_forall fun z => hEY z i)
      _ = _ := (plantedPinTrace_eq_residual R ht (G.level i)).symm
  simp only [hTrace] at hV
  change variance (fun z : Sample D => Φ (fun i => 2 * spinScore R (G.level i) z))
    (physicalLaw R) ≤ (4 * (a : ℝ)^2 / (D.N : ℝ)^2) *
      ∑ i, G.freeMass i * (b i)^2 * plantedPinTrace R (G.level i)
  exact hV

private theorem pinTest_abs_sub {L : Type} [MeasurableSpace L]
    {μ : Measure L} {a : ℝ≥0} {Ψ : L × (ℝ × ℝ) → ℝ} (h : AnchoredPinTest μ a Ψ)
    (p : L) (x y : ℝ × ℝ) :
    |Ψ (p,x) - Ψ (p,y)| ≤ (a : ℝ) * (|x.1-y.1| + |x.2-y.2|) := by
  have h₁ := (h.1 p x.2).dist_le_mul x.1 y.1
  have h₂ := (h.2.1 p y.1).dist_le_mul x.2 y.2
  simp only [Real.dist_eq] at h₁ h₂
  calc
    _ ≤ |Ψ (p,x) - Ψ (p,(y.1,x.2))| + |Ψ (p,(y.1,x.2)) - Ψ (p,y)| :=
      abs_sub_le _ _ _
    _ ≤ (a : ℝ) * |x.1-y.1| + (a : ℝ) * |x.2-y.2| := add_le_add h₁ h₂
    _ = _ := (mul_add _ _ _).symm

private theorem signedIntegral_sub_eq {L : Type} [MeasurableSpace L]
    (Λ : SignedMeasure L) {f g : L → ℝ}
    (hf : Integrable f Λ.totalVariation) (hg : Integrable g Λ.totalVariation) :
    signedIntegral Λ (fun p => f p-g p) = signedIntegral Λ f - signedIntegral Λ g := by
  have hf' := integrable_add_measure.mp hf
  have hg' := integrable_add_measure.mp hg
  simp only [signedIntegral, integral_sub hf'.1 hg'.1, integral_sub hf'.2 hg'.2]
  ring

private theorem abs_signedIntegral_le {L : Type} [MeasurableSpace L] (Λ : SignedMeasure L)
    {f g : L → ℝ} (hf : Integrable f Λ.totalVariation) (hg : Integrable g Λ.totalVariation)
    (h : ∀ p, |f p| ≤ g p) : |signedIntegral Λ f| ≤ ∫ p, g p ∂Λ.totalVariation := by
  have hf' := integrable_add_measure.mp hf
  unfold signedIntegral
  calc
    _ ≤ |∫ p, f p ∂Λ.toJordanDecomposition.posPart| +
        |∫ p, f p ∂Λ.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ (∫ p, |f p| ∂Λ.toJordanDecomposition.posPart) +
        ∫ p, |f p| ∂Λ.toJordanDecomposition.negPart := by
      simp only [← Real.norm_eq_abs]
      exact add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ = ∫ p, |f p| ∂Λ.totalVariation := (integral_add_measure hf'.1.abs hf'.2.abs).symm
    _ ≤ _ := integral_mono hf.abs hg h

private def gridPinTest {ι : Type*} (Λ : SignedMeasure (Level × Level))
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) (κ : Level → ι) (m : Level → ℝ) (x : ι → ℝ) : ℝ :=
  signedIntegral Λ (fun p => Ψ (p, (x (κ p.1) - m p.1, x (κ p.2) - m p.2)))

private theorem gridPinTest_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (Λ : SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) (hmΨ : Measurable Ψ)
    (hΨ : AnchoredPinTest Λ.totalVariation a Ψ) (hz : ∀ p, Ψ (p,(0,0)) = 0)
    (κ : Level → ι) (hκ : Measurable κ)
    (m : Level → ℝ) (hm : Measurable m) (B : ℝ) (hB : ∀ q, |m q| ≤ B) :
    let Φ := gridPinTest Λ Ψ κ m
    LipschitzWith (2 * a * (Λ.totalVariation.real Set.univ).toNNReal) Φ ∧
    ∀ x i t, |Φ (x+t • Pi.single i 1)-Φ x| ≤
      (a : ℝ) * ((((Λ.totalVariation.map Prod.fst).map κ).real {i}) +
        (((Λ.totalVariation.map Prod.snd).map κ).real {i})) * |t| := by
  let A (x : ι → ℝ) (p : Level × Level) :=
    Ψ (p, (x (κ p.1) - m p.1, x (κ p.2) - m p.2))
  let μ := Λ.totalVariation
  have hA (x : ι → ℝ) : Measurable (A x) :=
    hmΨ.comp (measurable_id.prodMk
      (((measurable_of_finite x).comp (hκ.comp measurable_fst)).sub (hm.comp measurable_fst) |>.prodMk
        (((measurable_of_finite x).comp (hκ.comp measurable_snd)).sub (hm.comp measurable_snd))))
  have hAint (x : ι → ℝ) : Integrable (A x) μ := by
    apply Integrable.of_bound (hA x).aestronglyMeasurable (C := (a : ℝ) * (2*(‖x‖+B)))
    refine .of_forall fun p => ?_
    have h := pinTest_abs_sub hΨ p (x (κ p.1)-m p.1, x (κ p.2)-m p.2) (0,0)
    simp only [hz, sub_zero] at h
    rw [Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ a.coe_nonneg)
    have hk (q : Level) : |x (κ q) - m q| ≤ ‖x‖+B :=
      (abs_sub _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x (κ q))) (hB q))
    linarith [hk p.1, hk p.2]
  have hdiff (x y : ι → ℝ) (p : Level × Level) :
      |A x p-A y p| ≤ (a : ℝ) * (|x (κ p.1)-y (κ p.1)| + |x (κ p.2)-y (κ p.2)|) := by
    have h := pinTest_abs_sub hΨ p (x (κ p.1)-m p.1,x (κ p.2)-m p.2)
      (y (κ p.1)-m p.1,y (κ p.2)-m p.2)
    simpa only [A, sub_sub_sub_cancel_right] using h
  have hint (x y : ι → ℝ) (g : Level × Level → ℝ) (hg : Integrable g μ)
      (h : ∀ p, |A x p-A y p| ≤ g p) :
      |gridPinTest Λ Ψ κ m x-gridPinTest Λ Ψ κ m y| ≤ ∫ p, g p ∂μ := by
    rw [gridPinTest, gridPinTest, ← signedIntegral_sub_eq Λ (hAint x) (hAint y)]
    exact abs_signedIntegral_le Λ ((hAint x).sub (hAint y)) hg h
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, dist_eq_norm]
    refine (hint x y (fun _ => (a : ℝ) * (2*‖x-y‖)) (integrable_const _) (fun p => ?_)).trans_eq ?_
    · refine (hdiff x y p).trans (mul_le_mul_of_nonneg_left ?_ a.coe_nonneg)
      have h' (q : Level) : |x (κ q)-y (κ q)| ≤ ‖x-y‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) (κ q)
      linarith [h' p.1, h' p.2]
    · simp only [integral_const, smul_eq_mul, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.coe_toNNReal _ measureReal_nonneg]
      ring
  · intro x i t
    let s := {p : Level × Level | κ p.1 = i}
    let u := {p : Level × Level | κ p.2 = i}
    have hs : MeasurableSet s := (hκ.comp measurable_fst) (measurableSet_singleton i)
    have hu : MeasurableSet u := (hκ.comp measurable_snd) (measurableSet_singleton i)
    let c := (a : ℝ)*|t|
    let S := s.indicator (fun _ => c)
    let U := u.indicator (fun _ => c)
    have hSi : Integrable S μ := (integrable_const _).indicator hs
    have hUi : Integrable U μ := (integrable_const _).indicator hu
    refine (hint (x+t • Pi.single i 1) x (S+U) (hSi.add hUi) (fun p => ?_)).trans_eq ?_
    · refine (hdiff _ _ p).trans_eq ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Pi.add_apply, S, U,
        c, s, u, Set.indicator_apply, Set.mem_ofPred_eq, Pi.single_apply]
      split_ifs <;> simp [mul_add]
    · change (∫ p, S p + U p ∂μ) = _
      rw [integral_add hSi hUi]
      rw [integral_indicator hs, integral_indicator hu, setIntegral_const, setIntegral_const]
      have hm₁ : (((μ.map Prod.fst).map κ).real {i}) = μ.real s := by
        simp only [measureReal_def, Measure.map_map hκ measurable_fst,
          Measure.map_apply (hκ.comp measurable_fst) (measurableSet_singleton i), s, preimage,
          Set.mem_singleton_iff] <;> rfl
      have hm₂ : (((μ.map Prod.snd).map κ).real {i}) = μ.real u := by
        simp only [measureReal_def, Measure.map_map hκ measurable_snd,
          Measure.map_apply (hκ.comp measurable_snd) (measurableSet_singleton i), u, preimage,
          Set.mem_singleton_iff] <;> rfl
      rw [hm₁, hm₂]
      simp only [smul_eq_mul, c]
      ring

private def dyadicPinIndex (j : ℕ) (q : Level) : Fin (vectorDyadicIndex j+3) :=
  (Paper.parisiGridIndex (vectorDyadicIndex j) q).castSucc

private theorem dyadicPinIndex_measurable (j : ℕ) :
    @Measurable Level _ _ ⊤ (dyadicPinIndex j) := by
  letI : MeasurableSpace (Fin (vectorDyadicIndex j+3)) := ⊤
  letI : MeasurableSingletonClass (Fin (vectorDyadicIndex j+3)) := ⟨by simp⟩
  apply measurable_to_countable'
  intro i
  have hceil : Measurable (fun q : Level => Nat.ceil ((vectorDyadicIndex j+1 : ℕ)*(q : ℝ))) :=
    (measurable_const.mul measurable_subtype_coe).nat_ceil
  convert hceil (measurableSet_singleton i.val) using 1
  ext q
  exact Fin.val_inj.symm

private theorem dyadicPinGrid_level_cast {D : Trial} (ht : 0 < D.ρ) (j : ℕ)
    (i : Fin (vectorDyadicIndex j+2)) :
    (dyadicPinGrid D ht j).level i.castSucc = Paper.parisiGridPoint (vectorDyadicIndex j) i := by
  apply Subtype.ext
  rw [finitePinGrid_level_coe]
  change ((min (i.val+1-1) (vectorDyadicIndex j+1) : ℕ) : ℝ) / (vectorDyadicIndex j+1 : ℕ) = _
  rw [Nat.add_sub_cancel, min_eq_left (by omega)]
  rfl

private theorem dyadicPinGrid_level_index {D : Trial} (ht : 0 < D.ρ) (j : ℕ) (q : Level) :
    (dyadicPinGrid D ht j).level (dyadicPinIndex j q) = dyadicPinMesh.round j q :=
  dyadicPinGrid_level_cast ht j _

private theorem dyadicPinGrid_freeMass_cell (hMark : MarkedLimitStatement) {D : Trial}
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (j : ℕ) (i : Fin (vectorDyadicIndex j+3)) :
    (dyadicPinGrid D ht j).freeMass i =
      (freeMeasure D).real {q | dyadicPinIndex j q = i} := by
  classical
  let G := dyadicPinGrid D ht j
  let R := pinRoundedTrial D dyadicPinMesh j
  let k := vectorDyadicIndex j+1
  have hm : freeMeasure R = (freeMeasure D).map (dyadicPinMesh.round j) :=
    (hMark.1.2 D hN ht ∅ dyadicPinMesh dyadicPinMesh_nested).1 j
  have hinj : Function.Injective (fun l : Fin (k+1) => G.level l.castSucc) := by
    intro x y h
    change (dyadicPinGrid D ht j).level x.castSucc = (dyadicPinGrid D ht j).level y.castSucc at h
    rw [dyadicPinGrid_level_cast ht j x, dyadicPinGrid_level_cast ht j y] at h
    have h' := congrArg (fun q : Level => (q : ℝ)) h
    change (x.val : ℝ)/(vectorDyadicIndex j+1 : ℕ) = (y.val : ℝ)/(vectorDyadicIndex j+1 : ℕ) at h'
    have he := (div_left_inj' (by positivity : ((vectorDyadicIndex j+1 : ℕ) : ℝ) ≠ 0)).mp h'
    exact Fin.ext (by exact_mod_cast he)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [finitePinGrid_freeMass_last]
    have hset : {q : Level | dyadicPinIndex j q = Fin.last (k+1)} = ∅ := by
      ext q
      exact iff_false_intro (Fin.castSucc_ne_last _)
    rw [hset, measureReal_empty]
  · have hcell : {q : Level | dyadicPinIndex j q = i.castSucc} =
        (dyadicPinMesh.round j) ⁻¹' {G.level i.castSucc} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        ← dyadicPinGrid_level_index ht]
      exact ⟨fun he => congrArg G.level he, fun he => congrArg Fin.castSucc (hinj he)⟩
    rw [hcell, measureReal_def, ← Measure.map_apply (dyadicPinMesh.measurable j) (measurableSet_singleton _),
      ← hm, dyadicPinGrid_freeMeasure ht j,
      Fin.sum_univ_castSucc (f := fun l => ENNReal.ofReal (G.freeMass l) • Measure.dirac (G.level l))]
    simp only [finitePinGrid_freeMass_last, ENNReal.ofReal_zero, zero_smul, add_zero,
      Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply'
        _ (measurableSet_singleton _), Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    simp_rw [hinj.eq_iff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      ENNReal.toReal_ofReal (finitePinGrid_freeMass_nonneg G i.castSucc)]

private theorem restrict_integral_rnDensity {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ μ₁ μ₂ : Measure Level} [IsFiniteMeasure μ] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁ ≪ μ) (h₂ : μ₂ ≪ μ) {κ : Level → ι} (hκ : Measurable κ) (i : ι) :
    (∫ q in {q | κ q = i}, (μ₁.rnDeriv μ q).toReal + (μ₂.rnDeriv μ q).toReal ∂μ) =
      (μ₁.map κ).real {i} + (μ₂.map κ).real {i} := by
  have hi₁ := Measure.integrable_toReal_rnDeriv (μ := μ₁) (ν := μ)
  have hi₂ := Measure.integrable_toReal_rnDeriv (μ := μ₂) (ν := μ)
  rw [integral_add hi₁.integrableOn hi₂.integrableOn,
    Measure.setIntegral_toReal_rnDeriv h₁ _, Measure.setIntegral_toReal_rnDeriv h₂ _]
  simp only [measureReal_def, Measure.map_apply hκ (measurableSet_singleton i), Set.preimage,
    Set.mem_singleton_iff]

private theorem cellAverage_sq_mul_le {L : Type*} [MeasurableSpace L]
    {μ : Measure L} [IsFiniteMeasure μ] (f : L → ℝ) (hLp : MemLp f 2 μ)
    (s : Set L) (b : ℝ) (hb : ∫ q in s, f q ∂μ = μ.real s * b) :
    μ.real s * b^2 ≤ ∫ q in s, (f q)^2 ∂μ := by
  have hf := (hLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn (s := s)
  have hff := (hLp.integrable_sq).integrableOn (s := s)
  have h : 0 ≤ ∫ q in s, (f q-b)^2 ∂μ := integral_nonneg (fun q => sq_nonneg _)
  have h₁ := integral_add (hff.sub (hf.const_mul 2 |>.mul_const b)) (integrable_const (b^2))
  have h₂ := integral_sub hff (hf.const_mul 2 |>.mul_const b)
  simp only [Pi.sub_apply] at h₁
  simp_rw [sub_sq] at h
  rw [h₁, h₂,
    integral_mul_const, integral_const_mul, hb, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul] at h
  linarith

private theorem integral_eq_sum_cells {L I : Type*} [MeasurableSpace L] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] {μ : Measure L}
    {κ : L → I} (hκ : Measurable κ) {g : L → ℝ} (hg : Integrable g μ) :
    (∫ q, g q ∂μ) = ∑ i, ∫ q in {q | κ q = i}, g q ∂μ := by
  classical
  let A (i : I) := {q | κ q = i}
  have hA (i : I) : MeasurableSet (A i) := hκ (measurableSet_singleton i)
  have he (i : I) : (∫ q in A i, g q ∂μ) = ∫ q, (A i).indicator g q ∂μ :=
    (integral_indicator (hA i)).symm
  change _ = ∑ i, ∫ q in A i, g q ∂μ
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hg.indicator (hA i))]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  symm
  change (∑ i, (A i).indicator g q) = g q
  rw [Finset.sum_eq_single_of_mem (κ q) (Finset.mem_univ _)]
  · simp [A]
  · intro b _ hb
    exact Set.indicator_of_notMem (s := A b) (a := q) (Ne.symm hb) g

set_option maxHeartbeats 1000000 in
private theorem dyadicTwoSlot_variance
    (hFin : FinitePinnedPosteriorStatement) (hMark : MarkedLimitStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (Λ : SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) (hmΨ : Measurable Ψ)
    (hΨ : AnchoredPinTest Λ.totalVariation a Ψ) (hz : ∀ p, Ψ (p,(0,0)) = 0)
    (m : Level → ℝ) (hm : Measurable m) (B : ℝ) (hB : ∀ q, |m q| ≤ B)
    (h₁ : Λ.totalVariation.map Prod.fst ≪ freeMeasure D)
    (h₂ : Λ.totalVariation.map Prod.snd ≪ freeMeasure D)
    (ρ : Level → ℝ)
    (hρ : ρ = fun q => ((Λ.totalVariation.map Prod.fst).rnDeriv (freeMeasure D) q).toReal +
      ((Λ.totalVariation.map Prod.snd).rnDeriv (freeMeasure D) q).toReal)
    (hLp : MemLp ρ 2 (freeMeasure D)) (j : ℕ) :
    let R := pinRoundedTrial D dyadicPinMesh j
    variance (fun z => signedIntegral Λ (fun p =>
      Ψ (p,(2 * spinScore R (dyadicPinMesh.round j p.1) z - m p.1,
        2 * spinScore R (dyadicPinMesh.round j p.2) z - m p.2)))) (physicalLaw R) ≤
      (4 * (a : ℝ)^2 / (D.N : ℝ)^2) *
        ∫ q, (ρ q)^2 * plantedPinTrace R (dyadicPinMesh.round j q) ∂freeMeasure D := by
  classical
  let R := pinRoundedTrial D dyadicPinMesh j
  let G := dyadicPinGrid D ht j
  let I := Fin (vectorDyadicIndex j+3)
  let μ := freeMeasure D
  let μ₁ := Λ.totalVariation.map Prod.fst
  let μ₂ := Λ.totalVariation.map Prod.snd
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSingletonClass I := ⟨by simp⟩
  let : IsFiniteMeasure μ := parisiFreeMeasure_finite _ _
  let A (i : I) := {q | dyadicPinIndex j q = i}
  let u (i : I) := (μ₁.map (dyadicPinIndex j)).real {i} + (μ₂.map (dyadicPinIndex j)).real {i}
  let b (i : I) := u i / G.freeMass i
  have hκ : Measurable (dyadicPinIndex j) := dyadicPinIndex_measurable j
  have hMass (i : I) : G.freeMass i = μ.real (A i) := dyadicPinGrid_freeMass_cell hMark hN ht j i
  have hu (i : I) : ∫ q in A i, ρ q ∂μ = u i := by
    rw [hρ]
    exact restrict_integral_rnDensity h₁ h₂ hκ i
  have hb (i : I) : 0 ≤ b i :=
    div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (finitePinGrid_freeMass_nonneg G i)
  have he (i : I) : G.freeMass i * b i = u i := by
    by_cases hi : G.freeMass i = 0
    · rw [hi, zero_mul, ← hu]
      have hm0 : μ (A i) = 0 := by
        have halg := (hMass i).symm.trans hi
        exact ((ENNReal.toReal_eq_zero_iff _).mp halg).resolve_right (measure_ne_top _ _)
      rw [Measure.restrict_eq_zero.mpr hm0, integral_zero_measure]
    · dsimp only [b]
      field_simp
  have hJ (i : I) : G.freeMass i * (b i)^2 ≤ ∫ q in A i, (ρ q)^2 ∂μ := by
    rw [hMass]
    apply cellAverage_sq_mul_le ρ hLp
    rw [← hMass, he, hu]
  have hA (i : I) : MeasurableSet (A i) := hκ (measurableSet_singleton i)
  let Φ := gridPinTest Λ Ψ (dyadicPinIndex j) m
  obtain ⟨hΦ, hshift⟩ := gridPinTest_lipschitz Λ a Ψ hmΨ hΨ hz (dyadicPinIndex j) hκ m hm B hB
  have hV := dyadicPin_variance hFin hMark D hN ht j b a _ hb Φ hΦ
    (by
      intro x i t
      refine (hshift x i t).trans_eq ?_
      change (a : ℝ) * u i * |t| = _
      rw [← he i]
      ring)
  have hn (i : I) : 0 ≤ plantedPinTrace R (G.level i) := by
    rw [plantedPinTrace_eq_residual R ht]
    exact integral_nonneg fun z => physicalPinEnergy_nonneg R _ z z.2
  let T (i : I) := plantedPinTrace R (G.level i)
  let f (q : Level) := (ρ q)^2 * T (dyadicPinIndex j q)
  have hfin : Integrable f μ := by
    apply (hLp.integrable_sq.const_mul (∑ i, |T i|)).mono'
      (hLp.integrable_sq.aestronglyMeasurable.mul ((measurable_of_finite T).comp hκ).aestronglyMeasurable)
    filter_upwards with q
    change ‖(ρ q)^2 * T (dyadicPinIndex j q)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => abs_nonneg (T i)) (Finset.mem_univ _)) (sq_nonneg _)
  have hbudget : (∑ i, G.freeMass i * (b i)^2 * T i) ≤ ∫ q, f q ∂μ := by
    rw [integral_eq_sum_cells hκ hfin]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ (∫ q in A i, (ρ q)^2 ∂μ) * T i := mul_le_mul_of_nonneg_right (hJ i) (hn i)
      _ = ∫ q in A i, f q ∂μ := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (hA i)] with q hq
        dsimp only [f]
        rw [show dyadicPinIndex j q = i from hq]
  calc
    _ ≤ (4 * (a : ℝ)^2 / (D.N : ℝ)^2) * ∑ i, G.freeMass i * (b i)^2 * T i := by
      simpa only [Φ, gridPinTest, dyadicPinGrid_level_index ht] using hV
    _ ≤ (4 * (a : ℝ)^2 / (D.N : ℝ)^2) * ∫ q, f q ∂μ :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact .of_forall fun q => congrArg (fun p => (ρ q)^2 * plantedPinTrace R p)
        (dyadicPinGrid_level_index ht j q)

private theorem pinGibbsWeight_measurable (n : ℕ) (β t : ℝ) (σ : Configuration n) :
    Measurable (fun p : VectorState n => terminalWeight (vectorTerminalExponent n β t p.1 p.2) σ) := by
  have h (τ : Configuration n) := measurable_vectorTerminalExponent_state n β t τ
  exact ((h σ).exp).div (Finset.measurable_sum _ fun τ _ => (h τ).exp)

private theorem pinMarkedSample_measurable (D : Trial) : Measurable (pinMarkedSample D) := by
  classical
  let I := Fin (Fintype.card (Configuration D.N))
  let e := Fintype.equivFin (Configuration D.N)
  let X (w : PinReference D.N) := vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) 1 w.1
  let v (i : I) (w : PinReference D.N) := pinGibbsWeight D w.1.1 (X w) (e.symm i)
  let U (j : I) (w : PinReference D.N) := ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), v i w
  let b (w : PinReference D.N) := Finset.univ.filter (fun j => w.2 < U j w)
  have hX : Measurable X :=
    (((stronglyAdapted_vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D) 1).measurable).mono ((vectorBrownianFiltration D.N).le _) le_rfl).comp measurable_fst
  have hv (i : I) : Measurable (v i) := by
    let Q : PinReference D.N → VectorState D.N := fun w => (w.1.1, X w)
    have hQ : Measurable Q := measurable_fst.fst.prodMk hX
    let W (p : VectorState D.N) := terminalWeight (vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2) (e.symm i)
    have hW : Measurable W := pinGibbsWeight_measurable D.N D.β (oldTime D) (e.symm i)
    change Measurable (W ∘ Q)
    exact hW.comp hQ
  have hU (j : I) : Measurable (U j) := Finset.measurable_sum _ fun i _ => hv i
  letI : MeasurableSpace (Finset I) := ⊤
  letI : MeasurableSingletonClass (Finset I) := ⟨by simp⟩
  have hb : Measurable b := by
    apply measurable_to_countable'
    intro s
    have he : b ⁻¹' {s} = ⋂ i : I, if i ∈ s then {w | w.2 < U i w} else {w | ¬ w.2 < U i w} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      rw [Finset.ext_iff]
      simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun i => by by_cases hi : i ∈ s <;> simp [hi]
    rw [he]
    exact MeasurableSet.iInter fun i => by
      split_ifs <;> [exact measurableSet_lt measurable_snd (hU i);
        exact (measurableSet_lt measurable_snd (hU i)).compl]
  let f (s : Finset I) := if hs : s.Nonempty then e.symm (s.min' hs) else (fun _ => false)
  have hF : Measurable (fun w => f (b w)) := (measurable_of_finite f).comp hb
  change Measurable (fun w : PinReference D.N => (w.1, f (b w)))
  exact measurable_fst.prodMk hF

private theorem pinOldDensity_measurable (D : Trial) : Measurable (pinOldDensity D) :=
  (measurable_vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp
    measurable_fst.fst

private theorem pinOldDensity_pos (D : Trial) (w : PinReference D.N) : 0 < pinOldDensity D w := by
  unfold pinOldDensity vectorMeasureOuterWeight
  exact div_pos (Real.exp_pos _) (vectorMeasureOuterPartition_pos _ _ _ _ (oldTimeBound D))

private theorem physicalLaw_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability _ _ _ _ _

private theorem marked_reference_integral (hMark : MarkedLimitStatement) (D : Trial)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (F : Sample D → ℝ) (hF : Measurable F) :
    (∫ z, F z ∂physicalLaw D) = ∫ w, pinOldDensity D w * F (pinMarkedSample D w) ∂pinReferenceLaw D.N := by
  rw [← (hMark.2.2 D hN ht).1,
    integral_map (pinMarkedSample_measurable D).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (pinOldDensity_measurable D).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (pinOldDensity_pos D _).le, smul_eq_mul]

private theorem pinOldDensity_integrable (hMark : MarkedLimitStatement) (D : Trial)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Integrable (pinOldDensity D) (pinReferenceLaw D.N) := by
  let f (w : PinReference D.N) := ENNReal.ofReal (pinOldDensity D w)
  let P := (pinReferenceLaw D.N).withDensity f
  have hP : IsProbabilityMeasure P := by
    rw [← Measure.isProbabilityMeasure_map_iff (pinMarkedSample_measurable D).aemeasurable,
      (hMark.2.2 D hN ht).1]
    exact physicalLaw_probability D
  have hfin : ∫⁻ w, f w ∂pinReferenceLaw D.N ≠ (∞ : ℝ≥0∞) := by
    have h : P univ = ∫⁻ w, f w ∂pinReferenceLaw D.N := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← h, hP.measure_univ]
    exact ENNReal.one_ne_top
  simpa only [f, ENNReal.toReal_ofReal (pinOldDensity_pos D _).le] using
    integrable_toReal_of_lintegral_ne_top (pinOldDensity_measurable D).ennreal_ofReal.aemeasurable hfin

private theorem tendsto_weightedIntegral_of_inMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Wn : ℕ → X → ℝ) (W : X → ℝ) (hW : Integrable W μ)
    (hWn : ∀ n, Integrable (Wn n) μ)
    (hL1 : Tendsto (fun n => ∫ x, |Wn n x - W x| ∂μ) atTop (𝓝 0))
    (Fn : ℕ → X → ℝ) (F : X → ℝ) (hFn : ∀ n, AEMeasurable (Fn n) μ)
    (C : ℝ) (hC : ∀ n x, |Fn n x| ≤ C)
    (hlim : TendstoInMeasure μ Fn atTop F) :
    Tendsto (fun n => ∫ x, Wn n x * Fn n x ∂μ) atTop (𝓝 (∫ x, W x * F x ∂μ)) := by
  have hmain : Tendsto (fun n => ∫ x, W x * Fn n x ∂μ) atTop (𝓝 (∫ x, W x * F x ∂μ)) := by
    apply tendsto_of_subseq_tendsto
    intro n hn
    obtain ⟨j, _, hj⟩ := (hlim.comp hn).exists_seq_tendsto_ae
    refine ⟨j, tendsto_integral_of_dominated_convergence (fun x => |W x| * C) ?_ (hW.abs.mul_const C) ?_ ?_⟩
    · exact fun i => hW.aestronglyMeasurable.mul (hFn (n (j i))).aestronglyMeasurable
    · exact fun i => .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)
    · exact hj.mono fun x hx => hx.const_mul _
  have hi (n : ℕ) (V : X → ℝ) (hV : Integrable V μ) : Integrable (fun x => V x * Fn n x) μ := by
    apply (hV.abs.mul_const C).mono' (hV.aestronglyMeasurable.mul (hFn n).aestronglyMeasurable)
    refine .of_forall fun x => ?_
    change ‖V x * Fn n x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)
  have hd : Tendsto (fun n => (∫ x, Wn n x * Fn n x ∂μ) - ∫ x, W x * Fn n x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => (∫ x, |Wn n x - W x| ∂μ) * C)
    · intro n
      rw [← integral_sub (hi n _ (hWn n)) (hi n W hW), ← integral_mul_const]
      refine norm_integral_le_of_norm_le (((hWn n).sub hW).abs.mul_const C) (.of_forall fun x => ?_)
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)
    · simpa only [zero_mul] using hL1.mul_const C
  simpa only [sub_add_cancel, zero_add] using hd.add hmain

private theorem markedTrace_tendsto (hMark : MarkedLimitStatement) (D : Trial)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    Tendsto (fun j => plantedPinTrace (pinRoundedTrial D dyadicPinMesh j) (dyadicPinMesh.round j q))
      atTop (𝓝 (plantedPinTrace D q)) := by
  let C := (2*Real.sqrt (D.N : ℝ)) * ((D.N : ℝ)*(2*Real.sqrt (D.N : ℝ)))
  let Q (σ : Configuration D.N) (o : PinObservables D.N) :=
    ∑ i, ∑ j, o.2.2.1 i j * (Paper.spinSign (σ i)-o.2.1 i) * (Paper.spinSign (σ j)-o.2.1 j)
  let F : Configuration D.N × (Fin 1 → PinObservables D.N) → ℝ :=
    fun p => max (-C) (min C (Q p.1 (p.2 0)))
  have hF (σ : Configuration D.N) : Continuous (fun x => F (σ,x)) := by
    unfold F Q
    refine continuous_const.max (continuous_const.min (continuous_finsetSum _ fun i _ => ?_))
    exact continuous_finsetSum _ fun j _ => by fun_prop
  have hmF : Measurable F := measurable_from_prod_countable_right (fun σ => (hF σ).measurable)
  have hb (p) : |F p| ≤ C := abs_le.mpr (by
    dsimp [F]
    have hC : 0 ≤ C := by positivity
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hEval (A : Trial) (p : Level) (z : Sample A) :
      max (-(2*Real.sqrt (A.N : ℝ) * (A.N * (2*Real.sqrt (A.N : ℝ)))))
        (min (2*Real.sqrt (A.N : ℝ) * (A.N * (2*Real.sqrt (A.N : ℝ))))
          (∑ i, ∑ j, spinHessian A p z.1 i j * (Paper.spinSign (z.2 i)-spinMean A p z.1 i) *
            (Paper.spinSign (z.2 j)-spinMean A p z.1 j))) = physicalPinEnergy A p z z.2 := by
    have he := euclidean_clm_quadratic_eq_sum
      (vectorMeasureHessian A.profile.val A.β (oldTime A) p (physicalPinState A p z).1
        (physicalPinState A p z).2) (spinVector z.2 - spinMean A p z.1)
    have he' : physicalPinEnergy A p z z.2 =
        ∑ i, ∑ j, spinHessian A p z.1 i j * (Paper.spinSign (z.2 i)-spinMean A p z.1 i) *
          (Paper.spinSign (z.2 j)-spinMean A p z.1 j) := by
      simpa only [physicalPinEnergy, physicalPinState, spinHessian, vectorMeasureHessianMatrix,
        PiLp.sub_apply, spinVector, WithLp.ofLp_toLp] using he
    rw [← he']
    obtain ⟨hl, hu⟩ := abs_le.mp (physicalPinEnergy_bound A p z z.2)
    rw [min_eq_right hu, max_eq_right hl]
  have hM := (hMark.2.2 D hN ht).2 ∅ dyadicPinMesh dyadicPinMesh_nested
  have h := hM.2 1 (fun _ => q) F hmF hF ⟨C,hb⟩
  have hrel (A : Trial) (hN' : 2 ≤ A.N) (ht' : 0 < A.ρ) (p : Level) :
      plantedPinTrace A p =
        ∫ w, pinOldDensity A w * physicalPinEnergy A p (pinMarkedSample A w) (pinMarkedSample A w).2
          ∂pinReferenceLaw A.N := by
    rw [plantedPinTrace_eq_residual A ht',
      marked_reference_integral hMark A hN' ht' _ (physicalPinEnergy_measurable A p)]
  let R := pinRoundedTrial D dyadicPinMesh
  have he₁ (n : ℕ) (w : PinReference D.N) :
      F ((pinMarkedSample (R n) w).2, fun _ => pinObservables (R n) (dyadicPinMesh.round n q) w.1) =
        physicalPinEnergy (R n) (dyadicPinMesh.round n q) (pinMarkedSample (R n) w)
          (pinMarkedSample (R n) w).2 :=
    hEval (R n) (dyadicPinMesh.round n q) (pinMarkedSample (R n) w)
  have he₂ (w : PinReference D.N) :
      F ((pinMarkedSample D w).2, fun _ => pinObservables D q w.1) =
        physicalPinEnergy D q (pinMarkedSample D w) (pinMarkedSample D w).2 :=
    hEval D q (pinMarkedSample D w)
  have hRN (n : ℕ) :
      (∫ w : PinReference D.N, pinOldDensity (R n) w *
        F ((pinMarkedSample (R n) w).2, fun _ => pinObservables (R n) (dyadicPinMesh.round n q) w.1)
          ∂pinReferenceLaw D.N) = plantedPinTrace (R n) (dyadicPinMesh.round n q) := by
    refine (integral_congr_ae (.of_forall fun w => congrArg ((pinOldDensity (R n) w) * ·) (he₁ n w))).trans ?_
    exact (hrel (R n) hN ht (dyadicPinMesh.round n q)).symm
  have hRD :
      (∫ w : PinReference D.N, pinOldDensity D w *
        F ((pinMarkedSample D w).2, fun _ => pinObservables D q w.1) ∂pinReferenceLaw D.N) =
        plantedPinTrace D q := by
    refine (integral_congr_ae (.of_forall fun w => congrArg ((pinOldDensity D w) * ·) (he₂ w))).trans ?_
    exact (hrel D hN ht q).symm
  rw [← hRD]
  exact h.congr' (.of_forall hRN)

private theorem markedTrace_integral_tendsto (hMark : MarkedLimitStatement) (D : Trial)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (ρ : Level → ℝ) (hLp : MemLp ρ 2 (freeMeasure D)) :
    Tendsto (fun j => ∫ q, (ρ q)^2 *
      plantedPinTrace (pinRoundedTrial D dyadicPinMesh j) (dyadicPinMesh.round j q) ∂freeMeasure D)
      atTop (𝓝 (∫ q, (ρ q)^2 * plantedPinTrace D q ∂freeMeasure D)) := by
  let C := (2*Real.sqrt (D.N : ℝ)) * ((D.N : ℝ)*(2*Real.sqrt (D.N : ℝ)))
  have hB (A : Trial) (hp : 0 < A.ρ) (q : Level) :
      |plantedPinTrace A q| ≤ (2*Real.sqrt (A.N : ℝ)) * ((A.N : ℝ)*(2*Real.sqrt (A.N : ℝ))) := by
    let := physicalLaw_probability A
    rw [plantedPinTrace_eq_residual A hp, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (.of_forall (fun z => by
      rw [Real.norm_eq_abs]
      exact physicalPinEnergy_bound A q z z.2))).trans_eq (by simp)
  apply tendsto_integral_of_dominated_convergence (fun q => (ρ q)^2 * C)
  · intro j
    letI : MeasurableSpace (Fin (vectorDyadicIndex j+3)) := ⊤
    letI : MeasurableSingletonClass (Fin (vectorDyadicIndex j+3)) := ⟨by simp⟩
    have hm : Measurable (fun i => plantedPinTrace (pinRoundedTrial D dyadicPinMesh j)
        ((dyadicPinGrid D ht j).level i)) := measurable_of_finite _
    exact hLp.integrable_sq.aestronglyMeasurable.mul (by
      simpa only [Function.comp_def, dyadicPinGrid_level_index ht] using
        (hm.comp (dyadicPinIndex_measurable j)).aestronglyMeasurable)
  · exact hLp.integrable_sq.mul_const C
  · exact fun j => .of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ρ q))]
      exact mul_le_mul_of_nonneg_left (hB (pinRoundedTrial D dyadicPinMesh j) ht _) (sq_nonneg _)
  · exact .of_forall fun q => (markedTrace_tendsto hMark D hN ht q).const_mul _

private def physicalTwoSlotTest (D : Trial) (r : Level → Level) (m : Level → ℝ)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ)
    (p : Level × Level) (z : Sample D) : ℝ :=
  Ψ (p,(2 * spinScore D (r p.1) z - m p.1, 2 * spinScore D (r p.2) z - m p.2))

private theorem physicalTwoSlotTest_measurable (D : Trial) {r : Level → Level} (hr : Measurable r)
    {m : Level → ℝ} (hm : Measurable m) {Ψ : (Level × Level) × (ℝ × ℝ) → ℝ}
    (hΨ : Measurable Ψ) : Measurable (Function.uncurry (physicalTwoSlotTest D r m Ψ)) := by
  have hs (slot : Level × Level → Level) (hslot : Measurable slot) :
      Measurable (fun t : (Level × Level) × Sample D =>
        2 * spinScore D (r (slot t.1)) t.2 - m (slot t.1)) :=
    (measurable_const.mul ((measurable_uncurry_vectorMeasureOverlapScore
      D.profile.val D.β (oldTime D) (oldTimeBound D)).comp
        ((hr.comp (hslot.comp measurable_fst)).prodMk measurable_snd))).sub
      (hm.comp (hslot.comp measurable_fst))
  exact hΨ.comp (measurable_fst.prodMk ((hs Prod.fst measurable_fst).prodMk (hs Prod.snd measurable_snd)))

private theorem physicalTwoSlotTest_bound (D : Trial) (r : Level → Level)
    {m : Level → ℝ} (B : ℝ) (hB : ∀ q, |m q| ≤ B)
    {Λ : SignedMeasure (Level × Level)} {a : ℝ≥0}
    {Ψ : (Level × Level) × (ℝ × ℝ) → ℝ} (hΨ : AnchoredPinTest Λ.totalVariation a Ψ)
    (hz : ∀ p, Ψ (p,(0,0)) = 0) (p : Level × Level) (z : Sample D) :
    |physicalTwoSlotTest D r m Ψ p z| ≤ (a : ℝ) * (2*(3+B)) := by
  have h := pinTest_abs_sub hΨ p
    (2 * spinScore D (r p.1) z - m p.1, 2 * spinScore D (r p.2) z - m p.2) (0,0)
  simp only [hz, sub_zero] at h
  apply h.trans (mul_le_mul_of_nonneg_left ?_ a.coe_nonneg)
  have hb (q : Level) : |2 * spinScore D (r q) z - m q| ≤ 3+B := by
    refine (abs_sub _ _).trans (add_le_add ?_ (hB q))
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have hs := vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) (r q) z
    change |spinScore D (r q) z| ≤ _ at hs
    linarith
  linarith [hb p.1, hb p.2]

private theorem twoSlot_integral_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Λ : SignedMeasure (Level × Level)) (A : Level × Level → Ω → ℝ)
    (hm : Measurable (Function.uncurry A)) : Measurable (fun z => signedIntegral Λ (fun p => A p z)) := by
  have h := (hm.comp measurable_swap).stronglyMeasurable
  exact (h.integral_prod_right' (ν := Λ.toJordanDecomposition.posPart)).measurable.sub
    (h.integral_prod_right' (ν := Λ.toJordanDecomposition.negPart)).measurable

private theorem normalizedSpinScore_sub_le {N : ℕ} (hN : 0 < N) (σ : Configuration N)
    (x y : Field N) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (δ : ℝ) (hδ : ∀ i, |x i-y i| ≤ δ) :
    |normalizedSpinScore x σ - normalizedSpinScore y σ| ≤ 2*δ := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold normalizedSpinScore
  rw [← sub_div, abs_div, abs_of_pos hn, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply (div_le_iff₀ hn).2
  have he : fieldDot x σ - (∑ i, x i ^ 2)/2 - (fieldDot y σ - (∑ i, y i ^ 2)/2) =
      ∑ i, (x i-y i) * (Paper.spinSign (σ i) - (x i+y i)/2) := by
    have h (v : Field N) : fieldDot v σ - (∑ i, v i^2)/2 =
        ∑ i, (v i * Paper.spinSign (σ i) - v i^2/2) := by
      rw [fieldDot, Finset.sum_sub_distrib, Finset.sum_div]
    rw [h, h, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin N, δ * 2 := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      apply mul_le_mul (hδ i) _ (abs_nonneg _) ((abs_nonneg _).trans (hδ i))
      have hs := abs_sub (Paper.spinSign (σ i)) ((x i+y i)/2)
      rw [Paper.abs_spinSign, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hs
      linarith [abs_add_le (x i) (y i), hx i, hy i]
    _ = _ := by simp <;> ring

private theorem pinObservables_component_dist_le {N : ℕ} (x y : PinObservables N) (i : Fin N) :
    dist (x.2.1 i) (y.2.1 i) ≤ dist x y := by
  rw [Prod.dist_eq]
  exact le_max_of_le_right (le_max_of_le_left (dist_le_pi_dist x.2.1 y.2.1 i))

private theorem markedTwoSlot_variance_tendsto (hMark : MarkedLimitStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (Λ : SignedMeasure (Level × Level)) (a : ℝ≥0) (m : Level → ℝ) (hm : Measurable m)
    (B : ℝ) (hB : ∀ q, |m q| ≤ B)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) (hΨm : Measurable Ψ)
    (hΨ : AnchoredPinTest Λ.totalVariation a Ψ) (hz : ∀ p, Ψ (p,(0,0)) = 0) :
    let R := pinRoundedTrial D dyadicPinMesh
    Tendsto (fun j => variance
      (fun z => signedIntegral Λ (fun p => physicalTwoSlotTest (R j) (dyadicPinMesh.round j) m Ψ p z))
      (physicalLaw (R j))) atTop (𝓝 (variance
        (fun z => signedIntegral Λ (fun p => physicalTwoSlotTest D id m Ψ p z)) (physicalLaw D))) := by
  let R := pinRoundedTrial D dyadicPinMesh
  let μ := pinReferenceLaw D.N
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((vectorDisorderBrownianMeasure D.N).prod (volume.restrict (Icc (0 : ℝ) 1)))
    infer_instance
  let T (A : Trial) (r : Level → Level) (z : Sample A) :=
    signedIntegral Λ (fun p => physicalTwoSlotTest A r m Ψ p z)
  let Yn (j : ℕ) (w : PinReference D.N) := T (R j) (dyadicPinMesh.round j) (pinMarkedSample (R j) w)
  let Y (w : PinReference D.N) := T D id (pinMarkedSample D w)
  let M := (a : ℝ)*(2*(3+B))*Λ.totalVariation.real univ
  have htm (A : Trial) {r : Level → Level} (hr : Measurable r) : Measurable (T A r) :=
    twoSlot_integral_measurable Λ _ (physicalTwoSlotTest_measurable A hr hm hΨm)
  have hInt (A : Trial) {r : Level → Level} (hr : Measurable r) (z : Sample A) :
      Integrable (fun p => physicalTwoSlotTest A r m Ψ p z) Λ.totalVariation :=
    Integrable.of_bound ((physicalTwoSlotTest_measurable A hr hm hΨm).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
        (.of_forall fun p => by rw [Real.norm_eq_abs]; exact physicalTwoSlotTest_bound A r B hB hΨ hz p z)
  have htb (A : Trial) {r : Level → Level} (hr : Measurable r) (z : Sample A) : |T A r z| ≤ M := by
    exact (abs_signedIntegral_le Λ (hInt A hr z) (integrable_const _)
      (fun p => physicalTwoSlotTest_bound A r B hB hΨ hz p z)).trans_eq (by
        rw [integral_const, smul_eq_mul, mul_comm])
  have hYnm (j : ℕ) : Measurable (Yn j) := (htm _ (dyadicPinMesh.measurable j)).comp (pinMarkedSample_measurable _)
  have hA := (hMark.1.2 D hN ht ∅ dyadicPinMesh dyadicPinMesh_nested).2.2.2.2
  have hspin := ((hMark.2.2 D hN ht).2 ∅ dyadicPinMesh dyadicPinMesh_nested).1
  have hconv : TendstoInMeasure μ Yn atTop Y := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    let C := (a : ℝ)*8*Λ.totalVariation.real univ
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let δ := ε / (C+1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hδC : C*δ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    let S (j : ℕ) := {w : PinReference D.N | (pinMarkedSample (R j) w).2 ≠ (pinMarkedSample D w).2}
    let U (j : ℕ) := {w : PinReference D.N | ∃ q : Level, δ < dist
      (pinObservables (R j) (dyadicPinMesh.round j q) w.1) (pinObservables D q w.1)}
    have hbnd j : μ {w | ε ≤ dist (Yn j w) (Y w)} ≤ μ (S j) + μ (U j) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro w hw
      by_contra hw'
      have hss : (pinMarkedSample (R j) w).2 = (pinMarkedSample D w).2 := by
        by_contra he
        exact hw' (Or.inl he)
      have hdd (q : Level) : dist (pinObservables (R j) (dyadicPinMesh.round j q) w.1)
          (pinObservables D q w.1) ≤ δ := le_of_not_gt (fun he => hw' (Or.inr ⟨q,he⟩))
      have hs (q : Level) : |spinScore (R j) (dyadicPinMesh.round j q) (pinMarkedSample (R j) w) -
          spinScore D q (pinMarkedSample D w)| ≤ 2*δ := by
        unfold spinScore vectorMeasureOverlapScore
        rw [hss]
        apply normalizedSpinScore_sub_le (show 0 < D.N by omega)
        · exact fun i => vectorMeasureSpinMean_component_bound _ _ _ _ _ _ i
        · exact fun i => vectorMeasureSpinMean_component_bound _ _ _ _ _ _ i
        · intro i
          let x : PinObservables D.N := pinObservables (R j) (dyadicPinMesh.round j q) w.1
          let y : PinObservables D.N := pinObservables D q w.1
          change |x.2.1 i - y.2.1 i| ≤ δ
          rw [← Real.dist_eq]
          exact (pinObservables_component_dist_le x y i).trans (hdd q)
      have hpoint p :
          |physicalTwoSlotTest (R j) (dyadicPinMesh.round j) m Ψ p (pinMarkedSample (R j) w) -
            physicalTwoSlotTest D id m Ψ p (pinMarkedSample D w)| ≤ (a : ℝ)*8*δ := by
        dsimp only [physicalTwoSlotTest, id_eq]
        refine (pinTest_abs_sub hΨ p _ _).trans ?_
        simp only [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        rw [mul_assoc (a : ℝ) 8 δ]
        apply mul_le_mul_of_nonneg_left _ a.coe_nonneg
        linarith [hs p.1, hs p.2]
      have hi := hInt (R j) (dyadicPinMesh.measurable j) (pinMarkedSample (R j) w)
      have hi' := hInt D measurable_id (pinMarkedSample D w)
      have hdiff : dist (Yn j w) (Y w) ≤ C*δ := by
        simp only [Real.dist_eq, Yn, Y, T, ← signedIntegral_sub_eq Λ hi hi']
        exact (abs_signedIntegral_le Λ (hi.sub hi') (integrable_const _) hpoint).trans_eq (by
          simp only [integral_const, smul_eq_mul, C]; ring)
      exact (not_lt_of_ge hw) (hdiff.trans_lt hδC)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_add] using hspin.add ((hA δ hδ).2))
      (.of_forall fun _ => zero_le) (.of_forall hbnd)
  have hWn (j : ℕ) := pinOldDensity_integrable hMark (R j) hN ht
  have hW := pinOldDensity_integrable hMark D hN ht
  have hL1 := (hMark.1.2 D hN ht ∅ dyadicPinMesh dyadicPinMesh_nested).2.2.2.1
  have hmass (A : Trial) {r : Level → Level} (hr : Measurable r) :
      MemLp (T A r) 2 (physicalLaw A) := by
    let := physicalLaw_probability A
    exact MemLp.of_bound (htm A hr).aestronglyMeasurable M
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact htb A hr z)
  have hmom (j : ℕ) :
      Tendsto (fun n => ∫ z, (T (R n) (dyadicPinMesh.round n) z)^j ∂physicalLaw (R n)) atTop
        (𝓝 (∫ z, (T D id z)^j ∂physicalLaw D)) := by
    have h₁ (n : ℕ) := marked_reference_integral hMark (R n) hN ht
      (fun z => (T (R n) (dyadicPinMesh.round n) z)^j) ((htm _ (dyadicPinMesh.measurable n)).pow_const _)
    simp_rw [h₁]
    rw [marked_reference_integral hMark D hN ht (fun z => (T D id z)^j) ((htm D measurable_id).pow_const _)]
    apply tendsto_weightedIntegral_of_inMeasure μ _ _ hW hWn hL1
      (fun n w => (Yn n w)^j) (fun w => (Y w)^j) (fun n => ((hYnm n).pow_const _).aemeasurable) (M^j)
    · intro n w
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (htb _ (dyadicPinMesh.measurable n) _) _
    · apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ((hYnm n).pow_const _).aestronglyMeasurable)).2
      intro ns hns
      obtain ⟨ms,hms,hl⟩ := (hconv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      exact ⟨ms,hms, hl.mono (fun w hw => hw.pow _)⟩
  have hVr (n : ℕ) := @variance_eq_sub _ _ (physicalLaw (R n)) (physicalLaw_probability _) _
    (hmass (R n) (dyadicPinMesh.measurable n))
  have hVl := @variance_eq_sub _ _ (physicalLaw D) (physicalLaw_probability _) _
    (hmass D measurable_id)
  change Tendsto (fun n => variance (T (R n) (dyadicPinMesh.round n)) (physicalLaw (R n)))
    atTop (𝓝 (variance (T D id) (physicalLaw D)))
  simp only [hVr, hVl, Pi.pow_apply]
  simpa only [pow_one] using ((hmom 2).sub ((hmom 1).pow 2))

private theorem centeredTwoSlot_square_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Λ : SignedMeasure (Level × Level))
    (A : Level × Level → Ω → ℝ) (hm : Measurable (Function.uncurry A))
    (C : ℝ) (hC : ∀ p z, |A p z| ≤ C) :
    (∫ z, (signedIntegral Λ (fun p => A p z - ∫ w, A p w ∂P))^2 ∂P) =
      variance (fun z => signedIntegral Λ (fun p => A p z)) P := by
  let μ := Λ.totalVariation
  let m (p : Level × Level) := ∫ w, A p w ∂P
  have hA (z : Ω) : Integrable (fun p => A p z) μ :=
    Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p z)
  have hm' : Integrable m μ := by
    apply Integrable.of_bound (hm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable C
    refine .of_forall fun p => ?_
    exact (norm_integral_le_of_norm_le_const (.of_forall (fun z => by rw [Real.norm_eq_abs]; exact hC p z))).trans_eq (by simp)
  have hi (ν : Measure (Level × Level)) [IsFiniteMeasure ν] : Integrable (Function.uncurry A) (ν.prod P) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p.1 p.2)
  have hmeas := twoSlot_integral_measurable Λ A hm
  have heq : signedIntegral Λ m = ∫ z, signedIntegral Λ (fun p => A p z) ∂P := by
    let J := Λ.toJordanDecomposition
    have h (ν : Measure (Level × Level)) [IsFiniteMeasure ν] : Integrable (fun z => ∫ p, A p z ∂ν) P :=
      (hi ν).integral_prod_right
    unfold signedIntegral
    rw [integral_sub (h J.posPart) (h J.negPart),
      ← integral_integral_swap (hi J.posPart), ← integral_integral_swap (hi J.negPart)]
  rw [variance_eq_integral hmeas.aemeasurable]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change (signedIntegral Λ (fun p => A p z - m p))^2 =
    (signedIntegral Λ (fun p => A p z) - ∫ w, signedIntegral Λ (fun p => A p w) ∂P)^2
  rw [← heq, signedIntegral_sub_eq Λ (hA z) hm']

public theorem pinnedGradientEnergyTwoSlotGradientPrice_of_deps :
    SKUpper.SupportTraceStatement → SKUpper.FinitePinnedPosteriorStatement →
    SKUpper.MarkedLimitStatement → SKUpper.PinnedGradientEnergyUnaryGradientPriceStatement →
    SKUpper.PinnedGradientEnergyTwoSlotGradientPriceStatement := by
  intro _ hFin hMark hUnary D hN ht Λ a Ψ hΨ hslots
  let μ₁ := Λ.totalVariation.map Prod.fst
  let μ₂ := Λ.totalVariation.map Prod.snd
  let ρ (q : Level) := (μ₁.rnDeriv (freeMeasure D) q).toReal + (μ₂.rnDeriv (freeMeasure D) q).toReal
  have h₁ : μ₁ ≪ freeMeasure D := (hslots Prod.fst (by simp)).2
  have h₂ : μ₂ ≪ freeMeasure D := (hslots Prod.snd (by simp)).2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  intro hLp
  obtain ⟨Ψ₀, hmΨ, hΨ₀, hz, hcongr⟩ := exists_measurable_anchoredPinTest hΨ
  refine ⟨Ψ₀, hmΨ, hΨ₀, hz, hcongr, ?_, ?_⟩
  · let m := expectedSelfOverlap D
    have hm : Measurable m :=
      (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
    have hB (q : Level) : |m q| ≤ 1 := by
      obtain ⟨h₀,h₁⟩ := vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
      change 0 ≤ m q at h₀
      change m q ≤ 1 at h₁
      rwa [abs_of_nonneg h₀]
    let A := physicalTwoSlotTest D id m Ψ₀
    let := physicalLaw_probability D
    have hV := markedTwoSlot_variance_tendsto hMark D hN ht Λ a m hm 1 hB Ψ₀ hmΨ hΨ₀ hz
    have hT := (markedTrace_integral_tendsto hMark D hN ht ρ hLp).const_mul (4 * (a : ℝ)^2 / (D.N : ℝ)^2)
    change (∫ z, (signedIntegral Λ (fun p => A p z - ∫ w, A p w ∂physicalLaw D))^2 ∂physicalLaw D) ≤
      (4 * (a : ℝ)^2 / (D.N : ℝ)^2) * ∫ q, (ρ q)^2 * plantedPinTrace D q ∂freeMeasure D
    rw [centeredTwoSlot_square_eq_variance (physicalLaw D) Λ A
      (physicalTwoSlotTest_measurable D measurable_id hm hmΨ) _
      (physicalTwoSlotTest_bound D id 1 hB hΨ₀ hz)]
    exact le_of_tendsto_of_tendsto' hV hT (dyadicTwoSlot_variance hFin hMark D hN ht Λ a Ψ₀
      hmΨ hΨ₀ hz m hm 1 hB h₁ h₂ ρ rfl hLp)
  · exact twoSlot_traceBound hUnary D hN ht a μ₁ μ₂ h₁ h₂ hLp

end SKUpper
