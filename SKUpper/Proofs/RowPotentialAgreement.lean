module
public import SKUpper.Assemblies.RowPotentialAgreement
public import QuantitativePaper.VectorBrownianIncrements

public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper
open scoped BigOperators NNReal

namespace SKUpper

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

private theorem gridPotential_root_full (D : Trial) (g : Couplings D.N) (n : ℕ)
    (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g 0 (n + 1) (n + 1) x =
      vectorRecursion (Paper.parisiGridRSBScheme D.profile.val n) D.β (oldTime D)
        (g, 0) (n + 3) (WithLp.toLp 2 x) := by
  let S := Paper.parisiGridRSBScheme D.profile.val n
  change _ = vectorRecursion S D.β (oldTime D) (g, 0) (n + 3) (WithLp.toLp 2 x)
  rw [gridPotential_root_partial D g n (n + 1) le_rfl]
  have hq₁ : S.q 1 = 0 := Paper.parisiGridSchemeOverlap_one n
  have hq₀ : S.q 0 = 0 := Paper.parisiGridSchemeOverlap_zero n
  have hindex₁ : n + 1 + 2 - (n + 2) = 1 := by omega
  have hindex₀ : n + 1 + 1 - (n + 2) = 0 := by omega
  conv_rhs =>
    rw [vectorRecursion, hindex₁, hindex₀, hq₁, hq₀, sub_self, mul_zero, mul_zero,
      vectorColeHopfStep_zero_variance]

private theorem physicalRowPotential_eq_native (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    rowPotential (physicalRow D) g 0 x =
      vectorMeasurePotential D.profile.val D.β (oldTime D) (g, 0) (WithLp.toLp 2 x) := by
  unfold rowPotential vectorMeasurePotential
  apply congrArg (Filter.limUnder Filter.atTop)
  funext r
  rw [← vectorDyadicIndex_add_one r]
  exact gridPotential_root_full D g (vectorDyadicIndex r) x

theorem rowPotentialAgreement : RowPotentialAgreementStatement := by
  intro D g
  exact physicalRowPotential_eq_native D g 0

theorem interiorCompletion : InteriorCompletionStatement :=
  interiorCompletion_of_rowPotentialAgreement rowPotentialAgreement

end SKUpper
