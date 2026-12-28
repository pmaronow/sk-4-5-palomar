module
public import SKUpper.Native.AffineRestartMesh
public import SKUpper.Definitions.Local.VI.RowStrictSquare
public import SKUpper.Definitions.Local.VI.StableScope
public import QuantitativeFollowup.ScalarAmplitudeIdentification

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup Set
open SpinGlass.Targets ColeHopfFoundation.ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace SKUpper

private theorem scalarBrownianIntegral (v : ℝ≥0) (x : ℝ)
    (A : ℝ → ℝ) (hA : Measurable A) :
    (∫ w : VectorBrownianSample 1, A (x + Paper.canonicalBrownian v (w 0))
        ∂vectorBrownianMeasure 1) =
      ∫ z, A (x + z) ∂gaussianReal 0 v := by
  let F := fun w : Paper.BrownianSample => A (x + Paper.canonicalBrownian v w)
  have hF : Measurable F :=
    hA.comp (measurable_const_add x |>.comp (Paper.measurable_canonicalBrownian v))
  let ev : VectorBrownianSample 1 → Paper.BrownianSample := fun w => w 0
  have hEv : MeasurePreserving ev (vectorBrownianMeasure 1) Paper.canonicalBrownianMeasure :=
    measurePreserving_eval (fun _ : Fin 1 => Paper.canonicalBrownianMeasure) (0 : Fin 1)
  calc
    _ = ∫ w, F w ∂(vectorBrownianMeasure 1).map ev :=
      (integral_map hEv.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ w, F w ∂Paper.canonicalBrownianMeasure := by rw [hEv.map_eq]
    _ = _ := by
      have hL : HasLaw (Paper.canonicalBrownian v) (gaussianReal 0 v) Paper.canonicalBrownianMeasure := by
        simpa only [one_mul, one_pow, Real.toNNReal_coe] using (FRSB.hasLaw_scaledBrownian 1 v)
      exact hL.integral_comp (hA.comp (measurable_const_add x)).aestronglyMeasurable

private theorem scalarBrownianColeHopf (m : ℝ) (v : ℝ≥0) (x : ℝ)
    (A : ℝ → ℝ) (hA : Measurable A) :
    (if m = 0 then ∫ w : VectorBrownianSample 1, A (x + Paper.canonicalBrownian v (w 0))
        ∂vectorBrownianMeasure 1
      else Real.log (∫ w : VectorBrownianSample 1,
        Real.exp (m * A (x + Paper.canonicalBrownian v (w 0))) ∂vectorBrownianMeasure 1) / m) =
      coleHopf m v A x := by
  by_cases hm : m = 0
  · simp only [hm, ite_true, coleHopf_zero]
    exact scalarBrownianIntegral v x A hA
  · simp only [ite_eq_right hm, coleHopf_of_ne hm, div_eq_mul_inv, one_mul]
    rw [scalarBrownianIntegral v x (fun y => Real.exp (m * A y))
      (Real.measurable_exp.comp (hA.const_mul m)), mul_comm]

private theorem stableScalarGrid_terminal (D : Trial) (a : Level) (k : ℕ)
    (x : Fin 1 → ℝ) :
    gridPotential (stableScalarRestartRow D) 0 a k 0 x =
      Real.log 2 + Real.log (Real.cosh (x 0)) := by
  have he (σ : Configuration 1) :
      rowEnergy (stableScalarRestartRow D) 0 x σ = x 0 * Paper.spinSign (σ 0) := by
    simp [rowEnergy, stableScalarRestartRow]
  have hsum : (∑ σ : Configuration 1, Real.exp (rowEnergy (stableScalarRestartRow D) 0 x σ)) =
      2 * Real.cosh (x 0) := by
    simp_rw [he]
    let e : Configuration 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hs : (∑ σ : Configuration 1, Real.exp (x 0 * Paper.spinSign (σ 0))) =
        ∑ b : Bool, Real.exp (x 0 * Paper.spinSign b) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hs, Fintype.sum_bool]
    rw [Real.cosh_eq]
    simp only [Paper.spinSign, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg]
    ring
  rw [gridPotential, hsum, Real.log_mul (by norm_num) (Real.cosh_pos _).ne']

theorem stableScalarGridPotential_eq_scheme (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (a : Level) (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) (x : Fin 1 → ℝ) :
    gridPotential (stableScalarRestartRow D) 0 a k j x =
      Real.log 2 + Paper.parisiPotential (stableScalarBeta D)
        (Paper.parisiSchemeMeasure (affineRestartScheme D.profile.val a k hk))
        (rowGridLevel a k j, x 0) := by
  let β := stableScalarBeta D
  let s := affineRestartScheme D.profile.val a k hk
  let μ := Paper.parisiSchemeMeasure s
  have hβ : β ≠ 0 := stableScalarBeta_ne D ht
  have hspeed : stableScalarSpeed D = β ^ 2 :=
    (Real.sq_sqrt (followupCavityD_pos (stableRestSize D) D.β D.ρ D.positiveBeta ht).le).symm
  induction j generalizing x with
  | zero =>
    change gridPotential (stableScalarRestartRow D) 0 a k 0 x =
      Real.log 2 + Paper.parisiPotential β μ (rowGridLevel a k 0, x 0)
    have htop : (rowGridLevel a k 0 : ℝ) = 1 := by simp [rowGridLevel]
    rw [stableScalarGrid_terminal, htop, Paper.parisiPotential_terminal]
  | succ j ih =>
    let l := rowGridLevel a k (j + 1)
    let r := rowGridLevel a k j
    let m := Paper.parisiCDF D.profile.val l
    let v := (β ^ 2 * ((r : ℝ) - (l : ℝ))).toNNReal
    let A := fun y : ℝ => Paper.parisiPotential β μ (r, y)
    let F := fun y : ℝ => A y + Real.log 2
    have hm : Measurable A :=
      ((Paper.continuous_parisiPotential β μ).comp (continuous_const.prodMk continuous_id)).measurable
    have hAg := FRSB.parisiPotential_hasLinearGrowth β μ (r : ℝ) r.property
    have hF : Measurable F := hm.add_const _
    have hn : Paper.parisiPotential β μ (l, x 0) = coleHopf m v A (x 0) := by
      have hs := scalarPotential_scheme_node_step s β hβ (j + 1) (by omega) (x 0)
      have hl : s.q (2 * k + 1 - (j + 1)) = (l : ℝ) :=
        affineRestartScheme_tail_node D.profile.val a k hk _ hj
      have hr : s.q (2 * k + 2 - (j + 1)) = (r : ℝ) := by
        rw [show 2 * k + 2 - (j + 1) = 2 * k + 1 - j by omega]
        exact affineRestartScheme_tail_node D.profile.val a k hk _ (by omega)
      have hm' : s.m (2 * k + 1 - (j + 1)) = m := by
        rw [show 2 * k + 1 - (j + 1) = 2 * k - j by omega]
        exact affineRestartScheme_tail_mass D.profile.val a k hk _ (by omega)
      rw [hl, hr, hm'] at hs
      exact hs
    have hfield (w : VectorBrownianSample 1) :
        edgeField (stableScalarRestartRow D) l x w r 0 =
          x 0 + Paper.canonicalBrownian v (w 0) := by
      change x 0 + Paper.canonicalBrownian
        (stableScalarSpeed D * (r : ℝ) - stableScalarSpeed D * (l : ℝ)).toNNReal (w 0) = _
      rw [hspeed, ← mul_sub]
    have he (w : VectorBrownianSample 1) :
        gridPotential (stableScalarRestartRow D) 0 a k j
          (edgeField (stableScalarRestartRow D) l x w r) =
        F (x 0 + Paper.canonicalBrownian v (w 0)) := by
      rw [ih (by omega), hfield]
      exact add_comm _ _
    change (if m = 0 then
      ∫ w, gridPotential (stableScalarRestartRow D) 0 a k j
        (edgeField (stableScalarRestartRow D) l x w r) ∂vectorBrownianMeasure 1
      else Real.log (∫ w, Real.exp (m * gridPotential (stableScalarRestartRow D) 0 a k j
        (edgeField (stableScalarRestartRow D) l x w r)) ∂vectorBrownianMeasure 1) / m) =
      Real.log 2 + Paper.parisiPotential β μ (l, x 0)
    simp_rw [he]
    rw [scalarBrownianColeHopf m v _ F hF, coleHopf_add_const hAg hm, hn]
    exact add_comm _ _

theorem stableScalarRowPotential_eq_native (D : Trial) (h : StableOrdinary D)
    (q : Level) (x : Fin 1 → ℝ) :
    rowPotential (stableScalarRestartRow D) 0 q x =
      Real.log 2 + Paper.parisiPotential (stableScalarBeta D) D.profile.val (q, x 0) := by
  let K (n : ℕ) : ℕ := 2 ^ n
  have hk (n : ℕ) : 0 < K n := by dsimp [K]; positivity
  have hK : Tendsto K atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hμ := tendsto_affineRestartScheme D.profile.val q K hK hk
  have hlim := FRSB.tendsto_parisiPotential_of_weak (stableScalarBeta D)
    D.profile.val _ hμ (q : ℝ) (x 0) q.property
  have he (n : ℕ) :
      gridPotential (stableScalarRestartRow D) 0 q (K n) (K n) x =
        Real.log 2 + Paper.parisiPotential (stableScalarBeta D)
          (Paper.parisiSchemeMeasure (affineRestartScheme D.profile.val q (K n) (hk n)))
          (q, x 0) := by
    have hnode : rowGridLevel q (K n) (K n) = q := by
      have hkn : (K n : ℝ) ≠ 0 := by exact_mod_cast (hk n).ne'
      rw [rowGridLevel, mul_div_cancel_right₀ _ hkn, sub_sub_cancel]
      exact projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) q.property
    rw [stableScalarGridPotential_eq_scheme D (stableTimeRange D h) q (K n)
      (hk n) (K n) le_rfl x, hnode]
  have ht : Tendsto (fun n => gridPotential (stableScalarRestartRow D) 0 q (K n) (K n) x)
      atTop (𝓝 (Real.log 2 + Paper.parisiPotential (stableScalarBeta D) D.profile.val (q, x 0))) := by
    simpa only [he] using tendsto_const_nhds.add hlim
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, ht⟩) ht

end SKUpper
