module
public import SKUpper.Native.RowDictionary
public import SKUpper.Native.AffineRestartMesh
public import SKUpper.Native.RestartLikelihood
public import SKUpper.Marked.Continuation
public import SKUpper.Marked.Endpoint
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import SKUpper.Definitions.Local.III.ProjectionReceivers
public import QuantitativeFollowup.AnisotropicFiniteMeasureAgreement
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel
public import QuantitativeFollowup.AnisotropicObservationSemigroup
public import QuantitativeFollowup.StandardSKOffDiagonalRecursion
public import QuantitativePaper.VectorBrownianIncrements

@[expose] public section
noncomputable section

open FourPapersCommon MeasureTheory Set ProbabilityTheory Filter QuantitativePaper QuantitativeFollowup SpinGlass.Targets
open scoped BigOperators NNReal Topology

set_option maxHeartbeats 1200000

namespace SKUpper.Marked

def physicalAnisotropicDisorder {n : ℕ} (g : Couplings n) : AnisotropicDisorder n :=
  WithLp.toLp 2 (fun e => if h : e.val.1 < e.val.2 then g ⟨e.val, h⟩ else 0)

theorem physicalAnisotropicDisorder_compression {n : ℕ} (g : Couplings n) :
    standardSKOffDiagonalCompression (physicalAnisotropicDisorder g) = (g, 0) := by
  apply Prod.ext
  · funext e
    change (if h : e.val.1 < e.val.2 then g ⟨e.val, h⟩ else 0) = g e
    exact dite_eq_left e.property
  · rfl

private theorem physicalRowEnergy_eq_vector (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ)
    (σ : Configuration D.N) :
    rowEnergy (physicalRow D) g x σ =
      vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x) σ := by
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hcoef : Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) =
      D.β * Real.sqrt (oldTime D) / Real.sqrt (D.N : ℝ) := by
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) ht), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq D.positiveBeta.le]
  change (∑ i, x i * Paper.spinSign (σ i)) + (∑ e : Edge D.N,
    (Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) * g e + 0) *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) = _
  simp only [hcoef, add_zero, vectorTerminalExponent, energy, Paper.skHamiltonian, zero_mul,
    fieldDot]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

private theorem map_physicalBrownian_increment (n : ℕ) (v : ℝ≥0) :
    (vectorBrownianMeasure n).map (vectorBrownian v) = fieldIncrementLaw n v := by
  let f := fun w : Paper.BrownianSample => Paper.canonicalBrownian v w
  have hm : Measurable f := Paper.measurable_canonicalBrownian v
  have hf : Paper.canonicalBrownianMeasure.map f = gaussianReal 0 v := by
    simpa [f] using (FRSB.hasLaw_scaledBrownian 1 v).map_eq
  have hp := Measure.pi_map_pi
    (μ := fun _ : Fin n => Paper.canonicalBrownianMeasure)
    (f := fun _ => f) (fun _ => hm.aemeasurable)
  simp only [hf] at hp
  rw [fieldIncrementLaw_eq_pi]
  change (Measure.pi (fun _ : Fin n => Paper.canonicalBrownianMeasure)).map
    (WithLp.toLp 2 ∘ (fun (w : VectorBrownianSample n) i => f (w i))) = _
  rw [← hp]
  have hg : Measurable (fun (w : VectorBrownianSample n) (i : Fin n) => f (w i)) :=
    Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  exact (Measure.map_map (WithLp.measurable_toLp 2 _) hg).symm

private theorem physicalRowHeat_eq_vector (D : Trial) (a b : Level) (hab : a ≤ b)
    (x : Fin D.N → ℝ) (m : ℝ) (f : Field D.N → ℝ) (hf : Continuous f) :
    (if m = 0 then
      ∫ w, f (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)) ∂vectorBrownianMeasure D.N
    else
      Real.log (∫ w, Real.exp (m * f (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)))
        ∂vectorBrownianMeasure D.N) / m) =
    vectorColeHopfStep (fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))) m f (WithLp.toLp 2 x) := by
  let c := fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (sub_nonneg.mpr hab)
  have hfield (w : VectorBrownianSample D.N) :
      WithLp.toLp 2 (edgeField (physicalRow D) a x w b) =
        WithLp.toLp 2 x + vectorBrownian c.toNNReal w := by
    ext i
    change x i + Paper.canonicalBrownian
      (fieldSpeed D.β D.ρ * (b : ℝ) - fieldSpeed D.β D.ρ * (a : ℝ)).toNNReal (w i) =
      x i + Paper.canonicalBrownian c.toNNReal (w i)
    rw [show fieldSpeed D.β D.ρ * (b : ℝ) - fieldSpeed D.β D.ρ * (a : ℝ) = c by
      dsimp [c]; ring]
  have hintegral (F : Field D.N → ℝ) (hF : Continuous F) :
      (∫ w, F (WithLp.toLp 2 x + vectorBrownian c.toNNReal w) ∂vectorBrownianMeasure D.N) =
        ∫ y, F (fieldShift c (WithLp.toLp 2 x) y) ∂fieldGaussian D.N := by
    let G := fun y : Field D.N => F (WithLp.toLp 2 x + y)
    have hG : Continuous G := hF.comp (continuous_const.add continuous_id)
    rw [← integral_map (measurable_vectorBrownian c.toNNReal).aemeasurable
      hG.aestronglyMeasurable, map_physicalBrownian_increment, fieldIncrementLaw,
      integral_map (by fun_prop : Measurable
        (fun y : Field D.N => Real.sqrt (c.toNNReal : ℝ) • y)).aemeasurable
        hG.aestronglyMeasurable]
    simp only [G, fieldShift, Real.coe_toNNReal c hc]
  simp_rw [hfield]
  unfold vectorColeHopfStep vectorStepPartition
  by_cases hm : m = 0
  · simp only [ite_eq_left hm]
    exact hintegral f hf
  · simp only [ite_eq_right hm]
    rw [hintegral (fun y => Real.exp (m * f y)) (Real.continuous_exp.comp (continuous_const.mul hf))]

private theorem physicalGrid_order (a : Level) (k j : ℕ) :
    rowGridLevel a k (j + 1) ≤ rowGridLevel a k j := by
  unfold rowGridLevel
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ j) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem physicalGridPotential_eq_vectorScheme (D : Trial) (g : Couplings D.N) (a : Level)
    (k j l : ℕ) (s : RSBScheme l) (hj : j ≤ k) (hk : k ≤ l + 1)
    (hq : ∀ i ≤ k, s.q (l + 1 - i) = (rowGridLevel a k i : ℝ))
    (hm : ∀ i < k, s.m (l - i) = Paper.parisiCDF D.profile.val (rowGridLevel a k (i + 1)))
    (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g a k j x =
      vectorRecursion s D.β (oldTime D) (g, 0) (j + 1) (WithLp.toLp 2 x) := by
  induction j generalizing x with
  | zero =>
    have ht : s.q (l + 1) = 1 := by simpa [rowGridLevel] using hq 0 (Nat.zero_le k)
    simp only [gridPotential, vectorRecursion, Nat.sub_zero, s.q_top, ht, sub_self, mul_zero,
      vectorColeHopfStep_zero_variance, vectorTerminalPotential, terminalPotential, terminalPartition,
      physicalRowEnergy_eq_vector]
  | succ j ih =>
    let u := rowGridLevel a k (j + 1)
    let v := rowGridLevel a k j
    let mass := Paper.parisiCDF D.profile.val u
    let F := vectorRecursion s D.β (oldTime D) (g, 0) (j + 1)
    have hF : Continuous F := (vectorRecursion_lipschitz s D.β (oldTime D) (g, 0) (j + 1)).continuous
    have hrec : gridPotential (physicalRow D) g a k (j + 1) x =
        (let f := fun w => gridPotential (physicalRow D) g a k j
          (edgeField (physicalRow D) u x w v)
         if mass = 0 then ∫ w, f w ∂vectorBrownianMeasure D.N
         else Real.log (∫ w, Real.exp (mass * f w) ∂vectorBrownianMeasure D.N) / mass) := rfl
    rw [hrec]
    simp_rw [ih (Nat.le_of_succ_le hj)]
    rw [physicalRowHeat_eq_vector D u v (physicalGrid_order a k j) x mass F hF]
    rw [show j + 1 + 1 = (j + 1) + 1 by rfl, vectorRecursion]
    have high : s.q (l + 2 - (j + 1)) = (v : ℝ) := by
      rw [show l + 2 - (j + 1) = l + 1 - j by omega]
      exact hq j (Nat.le_of_succ_le hj)
    have low : s.q (l + 1 - (j + 1)) = (u : ℝ) := hq (j + 1) hj
    rw [high, low, show l + 1 - (j + 1) = l - j by omega, hm j hj]
    congr 1
    unfold fieldSpeed oldTime
    ring

private theorem physicalGridPotential_eq_nativeScheme (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (a : Level) (k l : ℕ) (s : RSBScheme l)
    (hk : k ≠ 0) (hsize : k ≤ l + 1)
    (hq : ∀ i ≤ k, s.q (l + 1 - i) = (rowGridLevel a k i : ℝ))
    (hm : ∀ i < k, s.m (l - i) = Paper.parisiCDF D.profile.val (rowGridLevel a k (i + 1)))
    (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g a k k x =
      anisotropicMeasureTailPotential
        (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne'
          (by unfold oldTime; linarith))
        (Paper.parisiSchemeMeasure s) a
        (anisotropicParameterPoint (physicalAnisotropicDisorder g) (WithLp.toLp 2 x)) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let R := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let P := anisotropicParameterPoint (physicalAnisotropicDisorder g) (WithLp.toLp 2 x)
  have ha : rowGridLevel a k k = a := by
    unfold rowGridLevel
    have hk₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [mul_div_cancel_right₀ _ hk₀, sub_sub_cancel]
    exact projIcc_of_mem _ a.property
  have hnode : s.q (l + 2 - (k + 1)) = (a : ℝ) := by
    rw [show l + 2 - (k + 1) = l + 1 - k by omega, hq k le_rfl, ha]
  change _ = anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure s) a P
  rw [physicalGridPotential_eq_vectorScheme D g a k k l s le_rfl hsize hq hm,
    anisotropicMeasureTailPotential_scheme_eq_finite,
    anisotropicTailRecursion_constant_suffix R s a (k + 1) (by omega) hnode.le (by omega) le_rfl,
    anisotropicTailRecursion_prefix_of_le R s a (by omega) hnode.ge]
  rw [standardSKOffDiagonalFinitePotential s D.β (oldTime D) D.positiveBeta.ne' ht
    (k + 1) (by omega), physicalAnisotropicDisorder_compression]

theorem physicalRowPotential_eq_nativeV3 (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (a : Level) (x : Fin D.N → ℝ) :
    rowPotential (physicalRow D) g a x =
      anisotropicMeasureTailPotential
        (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne'
          (by unfold oldTime; linarith))
        D.profile.val a
        (anisotropicParameterPoint (physicalAnisotropicDisorder g) (WithLp.toLp 2 x)) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let R := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let P := anisotropicParameterPoint (physicalAnisotropicDisorder g) (WithLp.toLp 2 x)
  have hk (j : ℕ) : 0 < (2 : ℕ)^j := pow_pos (by decide) j
  have hK : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  let s (j : ℕ) := affineRestartScheme D.profile.val a (2^j) (hk j)
  have hweak := tendsto_affineRestartScheme D.profile.val a _ hK hk
  have hCDF := (FRSB.tendsto_parisiCDFDistance_of_tendsto hweak).const_mul
    (anisotropicProfileStabilityConstant R)
  have hlim : Tendsto (fun j => anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure (s j)) a P)
      atTop (𝓝 (anisotropicMeasureTailPotential R D.profile.val a P)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [mul_zero] using hCDF)
    intro j
    simpa only [Real.norm_eq_abs] using anisotropicMeasureTailPotential_CDFDistance_abs_sub_le R
      (Paper.parisiSchemeMeasure (s j)) D.profile.val a P
  have hgrid (j : ℕ) : gridPotential (physicalRow D) g a (2^j) (2^j) x =
      anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure (s j)) a P :=
    physicalGridPotential_eq_nativeScheme D hρ g a (2^j) (2 * 2^j) (s j) (hk j).ne' (by omega)
      (affineRestartScheme_tail_node D.profile.val a (2^j) (hk j))
      (affineRestartScheme_tail_mass D.profile.val a (2^j) (hk j)) x
  unfold rowPotential
  simp_rw [hgrid]
  exact hlim.limUnder_eq

private theorem physicalRowGibbs_eq_native (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (y : Field D.N) :
    rowGibbs (physicalRow D) g (WithLp.ofLp y) =
      anisotropicTerminalSpinKernel
        (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne'
          (by unfold oldTime; linarith))
        (anisotropicParameterPoint (physicalAnisotropicDisorder g) y) := by
  rw [standardSKOffDiagonalTerminalLaw, physicalAnisotropicDisorder_compression,
    terminalLaw_eq_count_withDensity]
  unfold rowGibbs
  simp_rw [physicalRowEnergy_eq_vector]
  rfl

theorem physicalRowEndpoint_bind_gibbs_eq_receivingSpinKernel (D : Trial) (hρ : 0 < D.ρ)
    (hR : AdmissibleRow (physicalRow D)) (q : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    (edgeEndpoint (physicalRow D) g q 1 x).bind (rowGibbs (physicalRow D) g) =
      receivingSpinKernel D q g x := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let R := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let μ := D.profile.val
  let old := physicalAnisotropicDisorder g
  let entry := anisotropicInverseNoiseMap R (WithLp.toLp 2 x)
  let source : AnisotropicObservationState D.N := (old, entry)
  let read (z : AnisotropicObservationState D.N) : Fin D.N → ℝ :=
    WithLp.ofLp (anisotropicNoiseMap R z.2)
  let advance (W : VectorWienerPath D.N) := anisotropicObservationNoiseAdvance R μ q 1 (source, W)
  have hRead : Measurable read := Measurable.of_eval fun i =>
    (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap R).measurable.comp measurable_snd)
  have hAdvance : Measurable advance :=
    (measurable_anisotropicObservationNoiseAdvance R μ q 1).comp (measurable_const.prodMk measurable_id)
  have hEntry : read source = x := by
    dsimp only [read, source, entry]
    rw [anisotropicNoiseMap_inverseNoise]
  have hClock (i : Fin D.N) (r : Level) : (physicalRow D).clock i r = R.variance i * (r : ℝ) := by
    change fieldSpeed D.β D.ρ * (r : ℝ) = ((1 - oldTime D) * D.β ^ 2) * (r : ℝ)
    unfold fieldSpeed oldTime
    ring
  have hEdge :
      edgeEndpoint (physicalRow D) g q 1 x = (anisotropicObservationTransition R μ q 1 source).map read := by
    rcases lt_or_eq_of_le (show q ≤ (1 : Level) from q.property.2) with hq | hq
    · have he := edgeEndpoint_eq_nativeTransition_map (physicalRow D) hR R hClock old g
        (physicalRowPotential_eq_nativeV3 D hρ g) q 1 hq entry
      change edgeEndpoint (physicalRow D) g q 1 (read source) = _ at he
      rw [hEntry] at he
      exact he
    · subst q
      rw [edgeEndpoint_self, anisotropicObservationTransition_same_time, Kernel.id_apply,
        Measure.map_dirac' hRead, hEntry]
  have hNative : anisotropicObservationTerminalSpinKernel R μ q source =
      receivingSpinKernel D q g x := by
    change anisotropicObservationTerminalSpinKernel R μ q (old, entry) = _
    rw [standardSKOffDiagonalEndpointSpinKernel μ D.β (oldTime D) D.positiveBeta.ne' ht q (old, entry),
      physicalAnisotropicDisorder_compression]
    rw [← standardSKOffDiagonalNoiseMap D.β (oldTime D) D.positiveBeta.ne' ht,
      show anisotropicNoiseMap R entry = WithLp.toLp 2 x by
      exact anisotropicNoiseMap_inverseNoise R _]
    rfl
  rw [← hNative]
  ext A hA
  have hGibbs : Measurable (rowGibbs (physicalRow D) g) := by
    simpa only [Function.comp_def, rowGibbsKernel_apply] using
      (rowGibbsKernel (physicalRow D)).measurable.comp
        (measurable_const.prodMk measurable_id : Measurable (fun y : Fin D.N → ℝ => (g, y)))
  have hEvent : Measurable (fun y => rowGibbs (physicalRow D) g y A) :=
    (Measure.measurable_coe hA).comp hGibbs
  have hReadEvent : Measurable (fun z => rowGibbs (physicalRow D) g (read z) A) :=
    hEvent.comp hRead
  let native := (anisotropicTerminalSpinKernel R).comap (anisotropicObservationParameter R)
    (measurable_anisotropicObservationParameter R)
  change ((edgeEndpoint (physicalRow D) g q 1 x).bind (rowGibbs (physicalRow D) g)) A =
    (native ∘ₖ anisotropicObservationTransition R μ q 1) source A
  rw [Measure.bind_apply hA hGibbs.aemeasurable, Kernel.comp_apply' _ _ _ hA, hEdge,
    lintegral_map hEvent hRead, anisotropicObservationTransition_apply]
  change (∫⁻ z, rowGibbs (physicalRow D) g (read z) A ∂(vectorWienerMeasure D.N).map advance) =
    ∫⁻ z, native z A ∂(vectorWienerMeasure D.N).map advance
  rw [lintegral_map hReadEvent hAdvance, lintegral_map (native.measurable_coe hA) hAdvance]
  apply lintegral_congr
  intro W
  change rowGibbs (physicalRow D) g (read (advance W)) A =
    anisotropicTerminalSpinKernel R (anisotropicObservationParameter R (advance W)) A
  have hpoint :
      anisotropicObservationParameter R (advance W) =
        anisotropicParameterPoint old (anisotropicNoiseMap R (advance W).2) := by
    rw [anisotropicObservationParameter, anisotropicParameterPoint_field]
    rfl
  rw [hpoint]
  exact congrArg (fun m : Measure (Configuration D.N) => m A)
    (physicalRowGibbs_eq_native D hρ g (anisotropicNoiseMap R (advance W).2))

theorem physicalRowTerminalFromV3_eq_receivingSpinKernel (D : Trial) (hρ : 0 < D.ρ)
    (q : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    rowTerminalFromV3 (physicalRow D) q (g, x) = receivingSpinKernel D q g x := by
  have hR := physicalSourceRow_admissible D
  have hq : q ≤ (1 : Level) := q.property.2
  rw [← physicalRowEndpoint_bind_gibbs_eq_receivingSpinKernel D hρ hR q g x]
  ext A hA
  have hTag : Measurable (fun y : Fin D.N → ℝ => (g, y)) :=
    measurable_const.prodMk measurable_id
  have hGibbs : Measurable (rowGibbs (physicalRow D) g) := by
    simpa only [Function.comp_def, rowGibbsKernel_apply] using
      (rowGibbsKernel (physicalRow D)).measurable.comp hTag
  rw [rowTerminalFromV3, Kernel.comp_apply' _ _ _ hA,
    rowFieldEndpointV3_apply (physicalRow D) hR q 1 hq (g, x),
    Measure.bind_apply hA hGibbs.aemeasurable,
    lintegral_map ((rowGibbsKernel (physicalRow D)).measurable_coe hA) hTag]
  simp only [rowGibbsKernel_apply]

end SKUpper.Marked
