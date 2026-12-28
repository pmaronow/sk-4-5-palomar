module
public import SKUpper.Statements.III.PhysicalSourceNativeEdgeV3
public import SKUpper.Marked.PotentialComparisonLimit
public import SKUpper.Marked.DyadicRowLimit
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import QuantitativePaper.VectorDyadicHessianPassage
public import QuantitativePaper.VectorBrownianIncrements

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper
open scoped Topology BigOperators NNReal
namespace SKUpper
namespace PhysicalSourceNativeTailProof

set_option maxHeartbeats 800000

private theorem parisiCDF_grid_point (μ : Paper.ParisiMeasure) (n : ℕ) (i : Fin (n + 2)) :
    Paper.parisiCDF (Paper.parisiGridMeasure μ n) (Paper.parisiGridPoint n i) =
      Paper.parisiCDF μ (Paper.parisiGridPoint n i) := by
  have hd : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  let S := {x : Paper.Overlap | (x : ℝ) ≤ (Paper.parisiGridPoint n i : ℝ)}
  have hpre : Paper.parisiGridRound n ⁻¹' S = S := by
    ext x
    change (Paper.parisiGridRound n x : ℝ) ≤ (Paper.parisiGridPoint n i : ℝ) ↔
      (x : ℝ) ≤ (Paper.parisiGridPoint n i : ℝ)
    refine ⟨fun h => (Paper.le_parisiGridRound n x).trans h, fun h => ?_⟩
    change (x : ℝ) ≤ (i.val : ℝ) / (n + 1 : ℕ) at h
    change ((Nat.ceil ((n + 1 : ℕ) * (x : ℝ)) : ℕ) : ℝ) / (n + 1 : ℕ) ≤
      (i.val : ℝ) / (n + 1 : ℕ)
    apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast Nat.ceil_le.mpr (show (n + 1 : ℕ) * (x : ℝ) ≤ (i.val : ℝ) by
      simpa only [mul_comm] using (le_div_iff₀ hd).mp h)
  unfold Paper.parisiCDF Paper.parisiGridMeasure
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (Paper.measurable_parisiGridRound n)
      (isClosed_le continuous_subtype_val continuous_const).measurableSet, hpre]

private theorem physicalRowEnergy_eq (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ)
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

private theorem map_vectorBrownian_fieldIncrementLaw (n : ℕ) (v : ℝ≥0) :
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

private theorem integral_vectorBrownian_eq_fieldShift {n : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (f : Field n → ℝ) (hf : Continuous f) (x : Field n) :
    (∫ w, f (x + vectorBrownian c.toNNReal w) ∂vectorBrownianMeasure n) =
      ∫ z, f (fieldShift c x z) ∂fieldGaussian n := by
  let F := fun z : Field n => f (x + z)
  have hF : Continuous F := hf.comp (continuous_const.add continuous_id)
  calc
    _ = ∫ z, F z ∂(vectorBrownianMeasure n).map (vectorBrownian c.toNNReal) :=
      (integral_map (measurable_vectorBrownian c.toNNReal).aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [map_vectorBrownian_fieldIncrementLaw, fieldIncrementLaw,
        integral_map (by fun_prop : Measurable
          (fun z : Field n => Real.sqrt (c.toNNReal : ℝ) • z)).aemeasurable
          hF.aestronglyMeasurable]
      simp only [F, fieldShift, Real.coe_toNNReal c hc]

private theorem physicalRowEdgeField_eq (D : Trial) (a b : Level) (x : Fin D.N → ℝ)
    (w : VectorBrownianSample D.N) :
    WithLp.toLp 2 (edgeField (physicalRow D) a x w b) =
      WithLp.toLp 2 x + vectorBrownian
        (fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))).toNNReal w := by
  have hvar : fieldSpeed D.β D.ρ * (b : ℝ) - fieldSpeed D.β D.ρ * (a : ℝ) =
      fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ)) := by ring
  ext i
  change x i + Paper.canonicalBrownian
        (fieldSpeed D.β D.ρ * (b : ℝ) - fieldSpeed D.β D.ρ * (a : ℝ)).toNNReal (w i) =
      x i + Paper.canonicalBrownian
        (fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))).toNNReal (w i)
  rw [hvar]

private noncomputable def rootGrid (n j : ℕ) : Level :=
  projIcc 0 1 zero_le_one (1 - (j : ℝ) / (n + 1 : ℕ))

private theorem rootGrid_val (n j : ℕ) (hj : j ≤ n + 1) :
    (rootGrid n j : ℝ) = 1 - (j : ℝ) / (n + 1 : ℕ) := by
  have hd : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hl : (j : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hj
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    (show 1 - (j : ℝ) / (n + 1 : ℕ) ∈ Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr ((div_le_one hd).mpr hl), sub_le_self _ (by positivity)⟩))

private theorem rootGrid_order (n j : ℕ) (hj : j + 1 ≤ n + 1) :
    rootGrid n (j + 1) ≤ rootGrid n j := by
  change (rootGrid n (j + 1) : ℝ) ≤ (rootGrid n j : ℝ)
  rw [rootGrid_val n (j + 1) hj, rootGrid_val n j (by omega)]
  have hc : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  exact sub_le_sub_left (div_le_div_of_nonneg_right hc (by positivity)) _

private theorem rootGrid_eq_point (n j : ℕ) (hj : j ≤ n + 1) :
    (rootGrid n j : ℝ) = (Paper.parisiGridPoint n ⟨n + 1 - j, by omega⟩ : ℝ) := by
  rw [rootGrid_val n j hj]
  change _ = ((n + 1 - j : ℕ) : ℝ) / (n + 1 : ℕ)
  have hd : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [Nat.cast_sub hj, sub_div, div_self hd.ne']

private theorem schemeOverlap_eq_point (n j : ℕ) :
    Paper.parisiGridSchemeOverlap n (n + 2 - j) =
      (Paper.parisiGridPoint n ⟨n + 1 - j, by omega⟩ : ℝ) := by
  have he : n + 2 - j - 1 = n + 1 - j := by omega
  unfold Paper.parisiGridSchemeOverlap
  rw [he, min_eq_left (Nat.sub_le _ _)]
  rfl

private theorem rootGrid_overlap (n j : ℕ) (hj : j ≤ n + 1) :
    (rootGrid n j : ℝ) = Paper.parisiGridSchemeOverlap n (n + 2 - j) :=
  (rootGrid_eq_point n j hj).trans (schemeOverlap_eq_point n j).symm

private theorem rootGrid_mass (μ : Paper.ParisiMeasure) (n j : ℕ) (hj : j ≤ n + 1) :
    Paper.parisiCDF μ (rootGrid n j) =
      (Paper.parisiGridRSBScheme μ n).m (n + 2 - j) := by
  change _ = Paper.parisiGridSchemeMass μ n (n + 2 - j)
  rw [Paper.parisiGridSchemeMass, ite_eq_right (by omega), rootGrid_eq_point n j hj,
    schemeOverlap_eq_point, parisiCDF_grid_point]

private theorem physicalRowHeat_eq (D : Trial) (a b : Level) (hab : a ≤ b)
    (x : Fin D.N → ℝ) (m : ℝ) (f : Field D.N → ℝ) (hf : Continuous f) :
    (if m = 0 then
      ∫ w, f (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)) ∂vectorBrownianMeasure D.N
    else
      Real.log (∫ w, Real.exp (m * f (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)))
        ∂vectorBrownianMeasure D.N) / m) =
    vectorColeHopfStep (fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))) m f (WithLp.toLp 2 x) := by
  let c := fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (sub_nonneg.mpr hab)
  simp_rw [physicalRowEdgeField_eq]
  unfold vectorColeHopfStep vectorStepPartition
  by_cases hm : m = 0
  · simp only [ite_eq_left hm]
    exact integral_vectorBrownian_eq_fieldShift c hc f hf _
  · simp only [ite_eq_right hm]
    rw [integral_vectorBrownian_eq_fieldShift c hc (fun z => Real.exp (m * f z))
      (Real.continuous_exp.comp (continuous_const.mul hf))]

private theorem gridPotential_root_succ (D : Trial) (g : Couplings D.N) (n j : ℕ)
    (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g 0 (n + 1) (j + 1) x =
      let a := rootGrid n (j + 1)
      let b := rootGrid n j
      let m := Paper.parisiCDF D.profile.val a
      let F := fun w => gridPotential (physicalRow D) g 0 (n + 1) j
        (edgeField (physicalRow D) a x w b)
      if m = 0 then ∫ w, F w ∂vectorBrownianMeasure D.N
      else Real.log (∫ w, Real.exp (m * F w) ∂vectorBrownianMeasure D.N) / m := by
  have hzero : ((0 : Level) : ℝ) = 0 := rfl
  simp only [gridPotential, hzero, sub_zero, one_mul, rootGrid, physicalRow]
  rfl

private theorem gridPotential_root_partial (D : Trial) (g : Couplings D.N) (n j : ℕ)
    (hj : j ≤ n + 1) (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g 0 (n + 1) j x =
      vectorRecursion (Paper.parisiGridRSBScheme D.profile.val n) D.β (oldTime D)
        (g, 0) (j + 1) (WithLp.toLp 2 x) := by
  let S := Paper.parisiGridRSBScheme D.profile.val n
  change _ = vectorRecursion S D.β (oldTime D) (g, 0) (j + 1) (WithLp.toLp 2 x)
  induction j generalizing x with
  | zero =>
      have htop : S.q (n + 3) = 1 := Paper.parisiGridSchemeOverlap_top n
      have hprev : S.q (n + 2) = 1 := Paper.parisiGridSchemeOverlap_penultimate n
      simp only [gridPotential, vectorRecursion, Nat.sub_zero, htop, hprev,
        sub_self, mul_zero, vectorColeHopfStep_zero_variance, vectorTerminalPotential,
        terminalPotential, terminalPartition, physicalRowEnergy_eq]
  | succ j ih =>
      have hj' : j ≤ n + 1 := by omega
      have hm : Continuous (vectorRecursion S D.β (oldTime D) (g, 0) (j + 1)) :=
        (vectorRecursion_lipschitz S D.β (oldTime D) (g, 0) (j + 1)).continuous
      have hindex : n + 1 + 2 - (j + 1) = n + 2 - j := by omega
      have hvar : fieldSpeed D.β D.ρ * ((rootGrid n j : ℝ) - (rootGrid n (j + 1) : ℝ)) =
          (1 - oldTime D) * (D.β^2 * (S.q (n + 1 + 2 - (j + 1)) -
            S.q (n + 1 + 1 - (j + 1)))) := by
        rw [rootGrid_overlap n j hj', rootGrid_overlap n (j + 1) hj, hindex]
        change fieldSpeed D.β D.ρ * (S.q (n + 2 - j) - S.q (n + 2 - (j + 1))) = _
        unfold fieldSpeed oldTime
        ring
      rw [gridPotential_root_succ]
      dsimp only
      simp_rw [ih hj']
      rw [physicalRowHeat_eq D _ _ (rootGrid_order n j hj) x _ _ hm, hvar,
        rootGrid_mass D.profile.val n (j + 1) hj]
      rfl

private theorem projIcc_sub_le {l r : ℝ} (hlr : l ≤ r) :
    (projIcc 0 1 zero_le_one r : ℝ) - (projIcc 0 1 zero_le_one l : ℝ) ≤ r - l := by
  have hp : (projIcc 0 1 zero_le_one l : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ) :=
    monotone_projIcc zero_le_one hlr
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg (sub_nonneg.mpr hlr)] using
      (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 from zero_le_one)).dist_le_mul r l

private theorem rowGridLevel_antitone' (a : Level) (n : ℕ) : Antitone (rowGridLevel a n) := by
  intro j k hjk
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem rowGridLevel_zero' (a : Level) (n : ℕ) : rowGridLevel a n 0 = 1 := by
  simp [rowGridLevel]

private theorem rowGridLevel_last (a : Level) {n : ℕ} (hn : 0 < n) : rowGridLevel a n n = a := by
  unfold rowGridLevel
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_sub_cancel]
  exact projIcc_val _ a

private theorem rowGridLevel_gap_le (a : Level) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (rowGridLevel a n j : ℝ) - (rowGridLevel a n (j + 1) : ℝ) ≤ 1 / (n : ℝ) := by
  let t (k : ℕ) := 1 - (1 - (a : ℝ)) * (k : ℝ) / (n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : t j - t (j + 1) = (1 - (a : ℝ)) / (n : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have ht : t (j + 1) ≤ t j := by
    apply sub_nonneg.mp
    rw [hd]
    exact div_nonneg (sub_nonneg.mpr a.property.2) hn'.le
  apply (projIcc_sub_le ht).trans
  rw [hd]
  exact div_le_div_of_nonneg_right (by linarith [a.property.1]) hn'.le

open Marked

private theorem physical_grid_increment_le (D : Trial) (a : Level) {n : ℕ}
    (hn : 0 < n) (j : ℕ) :
    rowClockIncrement (physicalRow D) (rowGridLevel a n (j + 1)) (rowGridLevel a n j) ≤
      (D.N : ℝ) * fieldSpeed D.β D.ρ * (1 / (n : ℝ)) := by
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  unfold rowClockIncrement
  simp only [physicalRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sub, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rowGridLevel_gap_le a hn j)
    (mul_nonneg (Nat.cast_nonneg _) hs)

private theorem tendsto_grid_inverse :
    Tendsto (fun j : ℕ => 1 / ((2 : ℕ)^j : ℝ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp

private theorem physical_grid_error (D : Trial)
    (g : Couplings D.N) (a : Level) {n : ℕ} (hn : 0 < n) {j : ℕ}
    (x : Fin D.N → ℝ) :
    |gridPotential (physicalRow D) g a n j x -
      rowPotential (physicalRow D) g (rowGridLevel a n j) x| ≤
      ‖rowGaussianEnergy D.N‖ ^ 2 *
        ((D.N : ℝ) * fieldSpeed D.β D.ρ * (1 / (n : ℝ))) := by
  let R := physicalRow D
  let u := rowGridLevel a n j
  let C := (D.N : ℝ) * fieldSpeed D.β D.ρ
  let K := ‖rowGaussianEnergy D.N‖ ^ 2
  have hc : ∀ i, Monotone (R.clock i) := fun i => ((physicalSourceRow_admissible D).2.2.2 i).2.1
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hlim := dyadicPotentialLimit retainedDyadicPotentialLocalUniform R
    (physicalSourceRow_admissible D) g u x
  have hBound : Tendsto (fun l : ℕ => K * (C * (1 / (n : ℝ)) + C * (1 / ((2 : ℕ)^l : ℝ))))
      atTop (𝓝 (K * (C * (1 / (n : ℝ))))) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_grid_inverse.const_mul C).const_add (C * (1 / (n : ℝ)))).const_mul K
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hlim).abs) hBound
  apply Eventually.of_forall
  intro l
  have hl : 0 < (2 : ℕ)^l := pow_pos (by decide) _
  simp only [gridPotential_eq_markedGridPotential]
  simpa only [R, K, Nat.cast_pow, Nat.cast_ofNat] using
    (markedGridPotential_compare_abs_sub_le R hc g (rowGridLevel a n)
    (rowGridLevel u (2^l)) j (2^l) (rowGridLevel_antitone' a n)
    (rowGridLevel_antitone' u (2^l)) u (rowGridLevel_zero' a n) (rowGridLevel_zero' u (2^l))
    rfl (rowGridLevel_last u hl) _ _ (mul_nonneg hC (by positivity))
    (mul_nonneg hC (by positivity))
    (fun i _ => physical_grid_increment_le D a hn i)
    (fun i _ => physical_grid_increment_le D u hl i) x)

private theorem rowGridLevel_root (n j : ℕ) :
    rowGridLevel 0 (n + 1) j = rootGrid n j := by
  unfold rowGridLevel rootGrid
  simp only [show ((0 : Level) : ℝ) = 0 from rfl, sub_zero, one_mul]

private def upwardDepth (q : Level) (j : ℕ) : ℕ :=
  vectorDyadicIndex j + 2 - vectorDyadicTimeIndex q j

private theorem upwardDepth_le (q : Level) (j : ℕ) :
    upwardDepth q j ≤ vectorDyadicIndex j + 1 := by
  unfold upwardDepth vectorDyadicTimeIndex
  omega

private theorem upwardDepth_level (μ : Paper.ParisiMeasure) (q : Level) (j : ℕ) :
    rowGridLevel 0 (vectorDyadicIndex j + 1) (upwardDepth q j) =
      Paper.parisiGridRound (vectorDyadicIndex j) q := by
  have hindex := vectorDyadicTimeIndex_le q j
  have h : vectorDyadicIndex j + 2 - upwardDepth q j = vectorDyadicTimeIndex q j := by
    unfold upwardDepth
    omega
  apply Subtype.ext
  rw [rowGridLevel_root, rootGrid_overlap _ _ (upwardDepth_le q j), h]
  exact vectorDyadicTimeIndex_node μ q j

private theorem physicalGrid_eq_native_upward (D : Trial) (g : Couplings D.N)
    (q : Level) (j : ℕ) (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g 0 (vectorDyadicIndex j + 1) (upwardDepth q j) x =
      vectorDyadicTailPotential D.profile.val D.β (oldTime D)
        (Paper.parisiGridRound (vectorDyadicIndex j) q) j (g, 0) (WithLp.toLp 2 x) := by
  have hindex := vectorDyadicTimeIndex_le q j
  have h : vectorDyadicIndex j + 3 - vectorDyadicTimeIndex q j = upwardDepth q j + 1 := by
    unfold upwardDepth
    omega
  rw [vectorDyadicTailPotential_at_upward_node, h]
  exact gridPotential_root_partial D g _ _ (upwardDepth_le q j) x

private theorem nativeUpward_tendsto (D : Trial) (g : Couplings D.N)
    (q : Level) (x : Fin D.N → ℝ) :
    Tendsto (fun j : ℕ => vectorDyadicTailPotential D.profile.val D.β (oldTime D)
       (Paper.parisiGridRound (vectorDyadicIndex j) q) j (g, 0) (WithLp.toLp 2 x))
      atTop (𝓝 (physicalNativeTail D g q x)) := by
  let a : ℕ → Paper.Overlap := fun j => Paper.parisiGridRound (vectorDyadicIndex j) q
  let P : VectorParameter D.N := ((g, 0), WithLp.toLp 2 x)
  let f (j : ℕ) (z : Paper.Overlap × VectorParameter D.N) :=
    vectorDyadicTailPotential D.profile.val D.β (oldTime D) z.1 j z.2.1 z.2.2
  let U (z : Paper.Overlap × VectorParameter D.N) :=
    vectorMeasureTailPotential D.profile.val D.β (oldTime D) z.1 z.2.1 z.2.2
  have hNodes : Tendsto a atTop (𝓝 q) :=
    (Paper.tendsto_parisiGridRound q).comp tendsto_vectorDyadicIndex
  have hz : Tendsto (fun j => (a j, P)) atTop (𝓝 (q, P)) :=
    hNodes.prodMk_nhds tendsto_const_nhds
  have hF : TendstoUniformly f U atTop :=
    tendstoUniformly_vectorDyadicTailPotential D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hU : Continuous U :=
    continuous_vectorMeasureTailPotential D.profile.val D.β (oldTime D) (oldTimeBound D)
  change Tendsto (fun j => f j (a j, P)) atTop (𝓝 (U (q, P)))
  exact hF.tendsto_comp hU.continuousAt hz

private theorem physicalUpward_error (D : Trial) (g : Couplings D.N) (q : Level)
    (j : ℕ) (x : Fin D.N → ℝ) :
    ‖gridPotential (physicalRow D) g 0 (vectorDyadicIndex j + 1) (upwardDepth q j) x -
      rowPotential (physicalRow D) g (Paper.parisiGridRound (vectorDyadicIndex j) q) x‖ ≤
        ‖rowGaussianEnergy D.N‖ ^ 2 *
          ((D.N : ℝ) * fieldSpeed D.β D.ρ * (1 / ((2 : ℕ)^j : ℝ))) := by
  rw [Real.norm_eq_abs]
  have h := physical_grid_error D g 0 (n := vectorDyadicIndex j + 1)
    (Nat.succ_pos (vectorDyadicIndex j))
    (j := upwardDepth q j) x
  rw [upwardDepth_level D.profile.val] at h
  simpa only [vectorDyadicIndex_add_one, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem physicalUpward_tendsto (D : Trial) (g : Couplings D.N)
    (q : Level) (x : Fin D.N → ℝ) :
    Tendsto (fun j : ℕ =>
       gridPotential (physicalRow D) g 0 (vectorDyadicIndex j + 1) (upwardDepth q j) x)
      atTop (𝓝 (rowPotential (physicalRow D) g q x)) := by
  let R := physicalRow D
  let a (j : ℕ) : Level := Paper.parisiGridRound (vectorDyadicIndex j) q
  let F (j : ℕ) : ℝ := gridPotential R g 0 (vectorDyadicIndex j + 1) (upwardDepth q j) x
  let U (u : Level) : ℝ := rowPotential R g u x
  have hNodes : Tendsto a atTop (𝓝 q) :=
    (Paper.tendsto_parisiGridRound q).comp tendsto_vectorDyadicIndex
  have hU : Continuous U :=
    (rowPotentialJointContinuity D.N R (physicalSourceRow_admissible D) g).comp
      (continuous_id.prodMk continuous_const)
  have hRow : Tendsto (fun j => U (a j)) atTop (𝓝 (U q)) :=
    (hU.tendsto q).comp hNodes
  have hRate : Tendsto (fun j : ℕ => ‖rowGaussianEnergy D.N‖ ^ 2 *
      ((D.N : ℝ) * fieldSpeed D.β D.ρ * (1 / ((2 : ℕ)^j : ℝ)))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_grid_inverse.const_mul ((D.N : ℝ) * fieldSpeed D.β D.ρ)).const_mul
        (‖rowGaussianEnergy D.N‖ ^ 2)
  have hError : Tendsto (fun j => F j - U (a j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => physicalUpward_error D g q j x) hRate
  change Tendsto F atTop (𝓝 (U q))
  simpa only [sub_add_cancel, zero_add] using hError.add hRow

theorem physicalRowPotential_eq_nativeTail (D : Trial) (g : Couplings D.N)
    (q : Level) (x : Fin D.N → ℝ) :
    rowPotential (physicalRow D) g q x = physicalNativeTail D g q x := by
  let F (j : ℕ) : ℝ :=
    gridPotential (physicalRow D) g 0 (vectorDyadicIndex j + 1) (upwardDepth q j) x
  have hRow : Tendsto F atTop (𝓝 (rowPotential (physicalRow D) g q x)) :=
    physicalUpward_tendsto D g q x
  have hNative : Tendsto F atTop (𝓝 (physicalNativeTail D g q x)) :=
    (nativeUpward_tendsto D g q x).congr' (Eventually.of_forall
      (fun j => (physicalGrid_eq_native_upward D g q j x).symm))
  exact tendsto_nhds_unique hRow hNative

end PhysicalSourceNativeTailProof

theorem physicalSourceNativeTailV3 : PhysicalSourceNativeTailV3Statement := by
  intro D _ _ _ g q x
  exact PhysicalSourceNativeTailProof.physicalRowPotential_eq_nativeTail D g q x

theorem physicalSourceNativeTailV3_of_rowLimit :
    RowLimitStatement → PhysicalSourceNativeTailV3Statement :=
  fun _ => physicalSourceNativeTailV3

end SKUpper
