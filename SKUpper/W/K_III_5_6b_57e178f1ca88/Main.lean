module
public import SKUpper.Statements.III.PhysicalColumnScalarFlow
import QuantitativeFollowup.ScalarFutureContinuity
import QuantitativePaper.SmoothIntegral
import FRSB.CDFMeasureExt
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
open Set Filter MeasureTheory Paper FourPapersCommon QuantitativeFollowup
open scoped Topology ContDiff NNReal

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper

private theorem scalarColumnSpeed_mem_Icc_local (D : Trial) (hN : 2 ≤ D.N) :
    scalarSpeed D ∈ Icc (D.β ^ 2 / 2) (D.β ^ 2) := by
  have hn : (2 : ℝ) ≤ D.N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < D.N := by linarith
  let a := ((D.N : ℝ) - 1) / D.N
  have hlo : (1 : ℝ) / 2 ≤ a := (le_div_iff₀ hnpos).2 (by linarith)
  have hhi : a ≤ 1 := (div_le_iff₀ hnpos).2 (by linarith)
  have hρ := D.timeRange
  have h1ρ : 0 ≤ 1 - D.ρ := sub_nonneg.mpr hρ.2
  have hdlo : (1 : ℝ) / 2 ≤ D.ρ + (1 - D.ρ) * a := by
    nlinarith [mul_le_mul_of_nonneg_left hlo h1ρ, hρ.1]
  have hdhi : D.ρ + (1 - D.ρ) * a ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hhi h1ρ]
  have hspeed : scalarSpeed D = D.β ^ 2 * (D.ρ + (1 - D.ρ) * a) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime a
    simp only [div_eq_mul_inv]
    ring
  rw [hspeed]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hdlo (sq_nonneg D.β)]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hdhi (sq_nonneg D.β)

private theorem scalarColumnGradient_uniform_jets (β : ℝ) (hβ : 0 < β) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial), D.β = β → 2 ≤ D.N →
        ∀ w ∈ Icc (0 : ℝ) 1,
          ContDiff ℝ j (scalarColumnGradient D w) ∧
          ∀ x, ‖iteratedDeriv j (scalarColumnGradient D w) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    HexagonPaper.currentScalarPositiveSpatialJetBound β hβ (j + 1) (by omega)
  refine ⟨C, hC, ?_⟩
  intro D hD hN w hw
  have hspeed := scalarColumnSpeed_mem_Icc_local D hN
  rw [hD] at hspeed
  let γ := Real.sqrt (scalarSpeed D)
  have hpotential := Paper.contDiff_parisiGradient_spatial γ (imageProfile D) w
  have hgrad : ∀ x,
      iteratedDeriv j (scalarColumnGradient D w) x =
        iteratedDeriv (j + 1)
          (fun y => Paper.parisiPotential γ (imageProfile D) (w, y)) x := by
    intro x
    change iteratedDeriv j (fun y => Paper.parisiGradient γ (imageProfile D) (w, y)) x = _
    exact (Paper.iteratedDeriv_parisiPotential_eq_gradient γ (imageProfile D)
      j w x hw).symm
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ j (fun y => Paper.parisiGradient γ (imageProfile D) (w, y))
    exact hpotential.of_le (by simp)
  · intro x
    rw [hgrad x]
    exact hbound (scalarSpeed D) hspeed (imageProfile D) w x hw

private theorem measurable_parameter_deriv {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → Ω → ℝ} (hm : ∀ x, Measurable (f x))
    (hd : ∀ z, Differentiable ℝ (fun x => f x z)) (x : ℝ) :
    Measurable (fun z => deriv (fun y => f y z) x) := by
  let r : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hx : Tendsto (fun k => x + r k) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k => ?_⟩
    · simpa only [add_zero] using tendsto_const_nhds.add hr
    · have : 0 < r k := by dsimp [r]; positivity
      exact (lt_add_of_pos_right x this).ne'
  refine measurable_of_tendsto_metrizable
    (f := fun k z => (f (x + r k) z - f x z) / ((x + r k) - x))
    (fun k => ((hm _).sub (hm _)).div measurable_const) ?_
  apply tendsto_pi_nhds.mpr
  intro z
  have ht := (hasDerivAt_iff_tendsto_slope.mp (hd z x).hasDerivAt).comp hx
  simpa only [Function.comp_def, slope_def_field] using ht

private theorem integral_spatial_jets {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (n : ℕ) (f : ℝ → Ω → ℝ) (B : ℕ → ℝ)
    (hf : ∀ z, ContDiff ℝ n (fun x => f x z)) (hm : ∀ x, Measurable (f x))
    (hb : ∀ j ≤ n, ∀ x z, ‖iteratedDeriv j (fun y => f y z) x‖ ≤ B j) :
    ContDiff ℝ n (fun x => ∫ z, f x z ∂ν) ∧
      ∀ j ≤ n, ∀ x, iteratedDeriv j (fun y => ∫ z, f y z ∂ν) x =
        ∫ z, iteratedDeriv j (fun y => f y z) x ∂ν := by
  have hmj (j : ℕ) (hj : j ≤ n) (x : ℝ) :
      Measurable (fun z => iteratedDeriv j (fun y => f y z) x) := by
    induction j generalizing x with
    | zero => simpa only [iteratedDeriv_zero] using hm x
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      exact measurable_parameter_deriv (fun y => ih (by omega) y) (fun z =>
        (hf z).differentiable_iteratedDeriv j (by exact_mod_cast (show j < n by omega))) x
  have hmf (j : ℕ) (hj : j ≤ n) (x : ℝ) :
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (fun y => f y z) x) ν := by
    simpa only [iteratedFDeriv_eq_equiv_comp, Function.comp_apply] using
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).continuous.comp_aestronglyMeasurable
        (hmj j hj x).aestronglyMeasurable
  have hbf (j : ℕ) (hj : j ≤ n) (x : ℝ) (z : Ω) :
      ‖iteratedFDeriv ℝ j (fun y => f y z) x‖ ≤ B j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb j hj x z
  have hdom (x : ℝ) : ∃ s ∈ 𝓝 x, ∃ bound : ℕ → Ω → ℝ,
      (∀ j ≤ n, Integrable (bound j) ν) ∧
      ∀ j ≤ n, ∀ y ∈ s, ∀ z, ‖iteratedFDeriv ℝ j (fun u => f u z) y‖ ≤ bound j z :=
    ⟨univ, univ_mem, fun j _ => B j, fun _ _ => integrable_const _,
      fun j hj y _ z => hbf j hj y z⟩
  refine ⟨QuantitativePaper.contDiff_integral_of_dominated_derivatives n ν f hf hmf hdom, ?_⟩
  intro j hj x
  have hi : Integrable (fun z => iteratedFDeriv ℝ j (fun y => f y z) x) ν :=
    (integrable_const (B j)).mono' (hmf j hj x) (.of_forall (hbf j hj x))
  simp only [iteratedDeriv_eq_iteratedFDeriv,
    QuantitativePaper.iteratedFDeriv_integral_of_dominated_derivatives n ν f hf hmf hdom j hj x,
    ContinuousMultilinearMap.integral_apply hi]

private theorem scalar_comp_bound {f g : ℝ → ℝ} {n j : ℕ} {C M : ℝ} {x : ℝ}
    (hg : ContDiff ℝ n g) (hf : ContDiff ℝ n f) (hj : j ≤ n)
    (hC : ∀ i ≤ j, ‖iteratedDeriv i g (f x)‖ ≤ C)
    (hM : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedDeriv i f x‖ ≤ M ^ i) :
    ‖iteratedDeriv j (g ∘ f) x‖ ≤ (Nat.factorial j : ℝ) * C * M ^ j := by
  simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hC hM ⊢
  exact norm_iteratedFDeriv_comp_le hg hf (by exact_mod_cast hj) x hC hM

private theorem scalarColumnSpeed_pos (D : Trial) (hN : 2 ≤ D.N) : 0 < scalarSpeed D :=
  (half_pos (sq_pos_of_pos D.positiveBeta)).trans_le (scalarColumnSpeed_mem_Icc_local D hN).1

private theorem scalarColumnTransition_eq (D : Trial) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (W : ℝ → ℝ) :
    scalarColumnTransition D a b W =
      scalarTransitionExpectation (Real.sqrt (scalarSpeed D)) (imageProfile D)
        ⟨a, ha, hab.trans hb⟩ ⟨b, ha.trans hab, hb⟩ hab W := by
  funext x
  simp [scalarColumnTransition, projIcc_of_mem zero_le_one ⟨ha, hab.trans hb⟩,
    projIcc_of_mem zero_le_one ⟨ha.trans hab, hb⟩, hab]

private theorem scalar_driftDeriv_uniform (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (D : Trial), D.β = β → 2 ≤ D.N →
      ∀ (a : ℝ) (ha : 0 ≤ a) (s : ℝ), a + s ∈ Icc (0 : ℝ) 1 →
        ∀ j ≤ n, ∀ x, ‖iteratedDeriv j
          (scalarRestartDriftDerivative (Real.sqrt (scalarSpeed D)) (imageProfile D) a ha s)
          x‖ ≤ L := by
  have top (j : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ (D : Trial), D.β = β → 2 ≤ D.N →
      ∀ (a : ℝ) (ha : 0 ≤ a) (s : ℝ), a + s ∈ Icc (0 : ℝ) 1 →
        ∀ x, ‖iteratedDeriv j
          (scalarRestartDriftDerivative (Real.sqrt (scalarSpeed D)) (imageProfile D) a ha s)
          x‖ ≤ L := by
    obtain ⟨C, hC, hgrad⟩ := scalarColumnGradient_uniform_jets β hβ (j + 1)
    refine ⟨β ^ 2 * C, mul_pos (sq_pos_of_pos hβ) hC, ?_⟩
    intro D hD hN a ha s hs x
    let γ := Real.sqrt (scalarSpeed D)
    have he : (fun y => parisiHessian γ (imageProfile D) (a + s, y)) =
        deriv (scalarColumnGradient D (a + s)) := by
      funext y
      exact (hasDerivAt_parisiGradient_spatial_all γ (imageProfile D) (a + s) y).deriv.symm
    have hγ : γ ^ 2 ≤ β ^ 2 := by
      rw [Real.sq_sqrt (scalarColumnSpeed_pos D hN).le, ← hD]
      exact (scalarColumnSpeed_mem_Icc_local D hN).2
    have hcoef : ‖γ ^ 2 * parisiCDF (parisiRestartMeasure (imageProfile D) a ha) s‖ ≤ β ^ 2 := by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))]
      exact (mul_le_of_le_one_right (sq_nonneg γ) (parisiCDF_le_one _ _)).trans hγ
    change ‖iteratedDeriv j (fun y => (γ ^ 2 *
      parisiCDF (parisiRestartMeasure (imageProfile D) a ha) s) *
        parisiHessian γ (imageProfile D) (a + s, y)) x‖ ≤ _
    rw [iteratedDeriv_const_mul_field, he, norm_mul, ← iteratedDeriv_succ']
    exact mul_le_mul hcoef ((hgrad D hD hN _ hs).2 x) (norm_nonneg _) (sq_nonneg β)
  induction n with
  | zero =>
    obtain ⟨L, hL, hb⟩ := top 0
    exact ⟨L, hL, fun D hD hN a ha s hs j hj x => by
      obtain rfl : j = 0 := by omega
      exact hb D hD hN a ha s hs x⟩
  | succ n ih =>
    obtain ⟨L, hL, hb⟩ := top (n + 1)
    obtain ⟨M, hM, hm⟩ := ih
    refine ⟨max L M, hL.trans_le (le_max_left _ _), ?_⟩
    intro D hD hN a ha s hs j hj x
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (hb D hD hN a ha s hs x).trans (le_max_left _ _)
    · exact (hm D hD hN a ha s hs j (by omega) x).trans (le_max_right _ _)

private theorem scalar_restart_flow_jets (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (D : Trial), D.β = β → 2 ≤ D.N →
      ∀ (a : ℝ) (ha : 0 ≤ a) (t : ℝ), t ∈ Icc (0 : ℝ) (1 - a) →
        ∀ P : C(Paper.Overlap, ℝ),
          let X := fun x => scalarRestartFlow (Real.sqrt (scalarSpeed D))
            (imageProfile D) a ha x P t
          ContDiff ℝ n X ∧
            ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedDeriv i X x‖ ≤ M ^ i := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro D _ hN a ha t ht P
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => ?_),
      fun i hi hi' => by omega⟩
    exact (hasDerivAt_scalarRestartFlow_initial _ (Real.sqrt_ne_zero'.mpr
      (scalarColumnSpeed_pos D hN)) _ _ _ x P t ht').continuousAt
  | succ n ih =>
    obtain ⟨M, hM, hflow⟩ := ih
    obtain ⟨L, hL, hdrift⟩ := scalar_driftDeriv_uniform β hβ n
    let K : ℝ := (Nat.factorial n : ℝ) * L * M ^ n
    have hK : 0 ≤ K := by dsimp [K]; positivity
    let R := max M (1 + (Nat.factorial n : ℝ) * Real.exp K * (1 + K) ^ n)
    have hR : 1 ≤ R := hM.trans (le_max_left _ _)
    refine ⟨R, hR, ?_⟩
    intro D hD hN a ha t ht P
    let γ := Real.sqrt (scalarSpeed D)
    let μ := imageProfile D
    let X := fun x s => scalarRestartFlow γ μ a ha x P s
    let Q := fun s : ℝ => ((projIcc 0 t ht.1 s : Icc 0 t) : ℝ)
    let f := fun x s => scalarRestartDriftDerivative γ μ a ha (Q s) (X x (Q s))
    have hQ (s : ℝ) : Q s ∈ Icc (0 : ℝ) (1 - a) :=
      ⟨(projIcc 0 t ht.1 s).property.1, (projIcc 0 t ht.1 s).property.2.trans ht.2⟩
    have hQcont : Continuous Q := continuous_subtype_val.comp continuous_projIcc
    have hXs (s : ℝ) := hflow D hD hN a ha (Q s) (hQ s) P
    have hgrad (s : ℝ) : ContDiff ℝ n (scalarRestartDriftDerivative γ μ a ha (Q s)) := by
      have he : (fun y => parisiHessian γ μ (a + Q s, y)) =
          deriv (fun y => parisiGradient γ μ (a + Q s, y)) := by
        funext y
        exact (hasDerivAt_parisiGradient_spatial_all γ μ (a + Q s) y).deriv.symm
      have hh : ContDiff ℝ n (fun y => parisiHessian γ μ (a + Q s, y)) := by
        rw [he]
        exact ((contDiff_infty_iff_deriv.mp
          (contDiff_parisiGradient_spatial γ μ (a + Q s))).2).of_le (by simp)
      exact contDiff_const.mul hh
    have hfs (s : ℝ) : ContDiff ℝ n (fun x => f x s) := (hgrad s).comp (hXs s).1
    have hfm (x : ℝ) : Measurable (f x) :=
      (measurable_scalarRestartDriftDerivative γ μ a ha).comp
        (hQcont.prodMk ((continuous_scalarRestartFlow γ μ a ha x P).comp hQcont)).measurable
    have hfB (j : ℕ) (hj : j ≤ n) (x s : ℝ) :
        ‖iteratedDeriv j (fun y => f y s) x‖ ≤ K := by
      have has : a + Q s ∈ Icc (0 : ℝ) 1 :=
        ⟨add_nonneg ha (hQ s).1, by linarith [(hQ s).2]⟩
      apply (scalar_comp_bound (hgrad s) (hXs s).1 hj
        (fun i hi => hdrift D hD hN a ha (Q s) has i (hi.trans hj) _)
        (fun i hi hi' => (hXs s).2 i hi (hi'.trans hj) x)).trans
      dsimp only [K]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.factorial_le hj) hL.le) (pow_nonneg (zero_le_one.trans hM) _)
        |>.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hj) (by positivity))
    let ν := volume.restrict (Ioc (0 : ℝ) t)
    let A := fun x => ∫ s in (0 : ℝ)..t, scalarRestartDriftDerivative γ μ a ha s (X x s)
    have hAeq : A = fun x => ∫ s, f x s ∂ν := by
      funext x
      simp only [A, ν, intervalIntegral.integral_of_le ht.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hqs : Q s = s :=
        congrArg Subtype.val (projIcc_of_mem ht.1 (Ioc_subset_Icc_self hs))
      simp only [f, hqs]
    obtain ⟨hAi, hAd⟩ := integral_spatial_jets ν n f (fun _ => K) hfs hfm hfB
    have hAs : ContDiff ℝ n A := hAeq ▸ hAi
    have hAb (j : ℕ) (hj : j ≤ n) (x : ℝ) : ‖iteratedDeriv j A x‖ ≤ K := by
      rw [hAeq, hAd j hj, show ν = volume.restrict (Ioc (0 : ℝ) t) from rfl,
        ← intervalIntegral.integral_of_le ht.1]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := t) (C := K) (fun s _ => hfB j hj x s)
      rw [sub_zero, abs_of_nonneg ht.1] at hi
      exact hi.trans (mul_le_of_le_one_right hK (by linarith [ht.2]))
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hdx (x : ℝ) : HasDerivAt (fun y => X y t) (Real.exp (A x)) x :=
      hasDerivAt_scalarRestartFlow_initial γ
        (Real.sqrt_ne_zero'.mpr (scalarColumnSpeed_pos D hN)) μ a ha x P t ht'
    have hde : deriv (fun x => X x t) = Real.exp ∘ A := funext fun x => (hdx x).deriv
    change ContDiff ℝ (↑(n + 1)) (fun x => X x t) ∧ _
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv, hde]
      exact ⟨fun x => (hdx x).differentiableAt, by simp, Real.contDiff_exp.comp hAs⟩
    · intro i hi hi' x
      rcases Nat.eq_or_lt_of_le hi' with rfl | hin
      · rw [iteratedDeriv_succ', hde]
        have hbExp (j : ℕ) (_ : j ≤ n) :
            ‖iteratedDeriv j Real.exp (A x)‖ ≤ Real.exp K := by
          have he : iteratedDeriv j Real.exp = Real.exp := by
            simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul j 1
          rw [he, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hAb 0 (Nat.zero_le _) x))
        have hbA (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
            ‖iteratedDeriv j A x‖ ≤ (1 + K) ^ j :=
          (hAb j hjn x).trans (by
            have h := pow_le_pow_right₀ (show 1 ≤ 1 + K by linarith) hj
            simp only [pow_one] at h
            linarith)
        exact (scalar_comp_bound Real.contDiff_exp hAs le_rfl hbExp hbA).trans
          (le_trans ( (le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _))
            (by simpa only [pow_one] using pow_le_pow_right₀ hR (by omega : 1 ≤ n + 1)))
      · exact ((hflow D hD hN a ha t ht P).2 i hi (by omega) x).trans
          (pow_le_pow_left₀ (zero_le_one.trans hM) (le_max_left _ _) i)

private theorem scalar_transition_uniform_jets (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Trial), D.β = β → 2 ≤ D.N →
      ∀ (a b B : ℝ) (W : ℝ → ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ B →
        ContDiff ℝ n W → (∀ r ≤ n, ∀ x, ‖iteratedDeriv r W x‖ ≤ B) →
        ContDiff ℝ n (scalarColumnTransition D a b W) ∧
        ∀ x, ‖iteratedDeriv n (scalarColumnTransition D a b W) x‖ ≤ C * B := by
  obtain ⟨M, hM, hflow⟩ := scalar_restart_flow_jets β hβ n
  refine ⟨(Nat.factorial n : ℝ) * M ^ n, by positivity, ?_⟩
  intro D hD hN a b B W ha hab hb hB hW hWB
  rw [scalarColumnTransition_eq D ha hab hb W]
  let γ := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let r : Paper.Overlap := ⟨a, ha, hab.trans hb⟩
  let q : Paper.Overlap := ⟨b, ha.trans hab, hb⟩
  let E := fun x P => parisiPhysicalRestartEndpoint γ μ r q hab (x, P)
  let f := fun x P => W (E x P)
  have ht : b - a ∈ Icc (0 : ℝ) (1 - a) :=
    ⟨sub_nonneg.mpr hab, by linarith⟩
  have he (P : C(Paper.Overlap, ℝ)) :
      (fun x => E x P) = (fun x => scalarRestartFlow γ μ a ha x P (b - a)) :=
    funext fun x => scalarPhysicalRestartEndpoint_eq_flow γ μ r q hab x P
  have hE (P : C(Paper.Overlap, ℝ)) : ContDiff ℝ n (fun x => E x P) := by
    rw [he]
    exact (hflow D hD hN a ha _ ht P).1
  have hfB (j : ℕ) (hj : j ≤ n) (x : ℝ) (P : C(Paper.Overlap, ℝ)) :
      ‖iteratedDeriv j (fun y => f y P) x‖ ≤ (Nat.factorial j : ℝ) * B * M ^ j :=
    scalar_comp_bound hW (hE P) hj (fun i hi => hWB i (hi.trans hj) _)
      (fun i hi hi' => by
        rw [he]
        exact (hflow D hD hN a ha _ ht P).2 i hi (hi'.trans hj) x)
  have hfm (x : ℝ) : Measurable (f x) := hW.continuous.measurable.comp
    ((measurable_parisiPhysicalRestartEndpoint γ
      (Real.sqrt_ne_zero'.mpr (scalarColumnSpeed_pos D hN)) μ r q hab).comp
        (measurable_const.prodMk measurable_id))
  obtain ⟨hs, hd⟩ := integral_spatial_jets canonicalWienerMeasure n f
    (fun j => (Nat.factorial j : ℝ) * B * M ^ j)
    (fun P => hW.comp (hE P)) hfm hfB
  change ContDiff ℝ n (fun x => ∫ P, f x P ∂canonicalWienerMeasure) ∧ _
  refine ⟨hs, fun x => ?_⟩
  change ‖iteratedDeriv n (fun y => ∫ P, f y P ∂canonicalWienerMeasure) x‖ ≤ _
  rw [hd n le_rfl x]
  have hi := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := canonicalWienerMeasure) (.of_forall fun P => hfB n le_rfl x P)
  simpa only [probReal_univ, mul_one, mul_right_comm] using hi

set_option maxHeartbeats 500000

private theorem scalar_restart_path_comp (γ : ℝ) (μ : Paper.ParisiMeasure)
    (r q b : Paper.Overlap) (hrq : (r : ℝ) ≤ q) (hqb : (q : ℝ) ≤ b)
    (x : ℝ) (z : Paper.BrownianSample) :
    parisiPhysicalRestartEndpoint γ μ r b (hrq.trans hqb) (x, canonicalBrownianPath z) =
      parisiPhysicalRestartEndpoint γ μ q b hqb
        (parisiPhysicalRestartEndpoint γ μ r q hrq (x, canonicalBrownianPath z),
          canonicalFutureBrownianPath ((q : ℝ) - r).toNNReal z) := by
  simp only [scalarPhysicalRestartEndpoint_eq_flow]
  let δ : ℝ := (q : ℝ) - r
  let t : ℝ := (b : ℝ) - q
  let P := canonicalBrownianPath z
  let Q := canonicalFutureBrownianPath δ.toNNReal z
  let X := scalarRestartFlow γ μ r r.property.1 x P
  let Y := scalarRestartFlow γ μ q q.property.1 (X δ) Q
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hrq, by dsimp [δ]; linarith [q.property.2, r.property.1]⟩
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hqb, by dsimp [t]; linarith [b.property.2, q.property.1]⟩
  have hX : Continuous X := continuous_scalarRestartFlow _ _ _ _ _ _
  let f := fun s => scalarRestartDriftField γ μ r r.property.1 s (X s)
  have hd := scalarRestartDriftField_data γ μ r r.property.1
  have hfi (u v : ℝ) : IntervalIntegrable f volume u v :=
    (intervalIntegrable_const (c := (parisiDriftConstant γ : ℝ))).mono_fun'
      (hd.measurable.comp (measurable_id.prodMk hX.measurable)).aestronglyMeasurable
      (.of_forall fun s => hd.norm_le s (X s))
  let noise := parisiNoiseExtension zero_le_one Q
  have hnoise : Continuous noise := continuous_parisiNoiseExtension zero_le_one Q
  have hshift (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      X (δ + s) = X δ + γ * noise s +
        ∫ u in 0..s, scalarRestartDriftField γ μ q q.property.1 u (X (δ + u)) := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hds : δ + s ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hδ.1 hs.1, by
      dsimp [t, δ] at hs ⊢
      linarith [hs.2, b.property.2, r.property.1]⟩
    have he := scalarRestartFlow_equation γ μ r r.property.1 x P (δ + s) hds
    have heδ := scalarRestartFlow_equation γ μ r r.property.1 x P δ hδ
    change X (δ + s) = x + γ * parisiNoiseExtension zero_le_one P (δ + s) +
      ∫ u in 0..(δ + s), f u at he
    change X δ = x + γ * parisiNoiseExtension zero_le_one P δ + ∫ u in 0..δ, f u at heδ
    have hn : noise s =
        parisiNoiseExtension zero_le_one P (δ + s) - parisiNoiseExtension zero_le_one P δ := by
      simp only [noise, parisiNoiseExtension, projIcc_of_mem zero_le_one hs',
        projIcc_of_mem zero_le_one hds, projIcc_of_mem zero_le_one hδ]
      change canonicalBrownian (δ.toNNReal + s.toNNReal) z - canonicalBrownian δ.toNNReal z =
        canonicalBrownian (δ + s).toNNReal z - canonicalBrownian δ.toNNReal z
      rw [Real.toNNReal_add hδ.1 hs.1]
    have hi : (∫ u in 0..s, scalarRestartDriftField γ μ q q.property.1 u (X (δ + u))) =
        ∫ u in δ..(δ + s), f u := by
      calc
        _ = ∫ u in 0..s, f (δ + u) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hs.1] at hu
          simp only [f, scalarRestartDriftField]
          rw [parisiCDF_restart μ q q.property.1 u hu.1,
            parisiCDF_restart μ r r.property.1 (δ + u) (add_nonneg hδ.1 hu.1),
            show (r : ℝ) + (δ + u) = (q : ℝ) + u by dsimp [δ]; ring]
        _ = _ := by simpa only [add_zero] using
          intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := s) f δ
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hfi 0 δ) (hfi δ (δ + s))
    rw [hi, hn]
    linarith
  have hu := parisiStateReal_unique γ (X δ) (parisiRestartMeasure μ q q.property.1)
    (parisiRestartGradient γ μ q) (continuous_parisiRestartGradient γ μ q)
    (norm_parisiRestartGradient_le_one γ μ q) (lipschitzWith_parisiRestartGradient γ μ q)
    t ht.1 noise hnoise (fun s => X (δ + s))
    (hX.comp (continuous_const.add continuous_id)) hshift
  have hv := parisiStateReal_unique γ (X δ) (parisiRestartMeasure μ q q.property.1)
    (parisiRestartGradient γ μ q) (continuous_parisiRestartGradient γ μ q)
    (norm_parisiRestartGradient_le_one γ μ q) (lipschitzWith_parisiRestartGradient γ μ q)
    t ht.1 noise hnoise Y (continuous_scalarRestartFlow _ _ _ _ _ _) (by
      intro s hs
      exact scalarRestartFlow_equation γ μ q q.property.1 (X δ) Q s
        ⟨hs.1, hs.2.trans ht.2⟩)
  change X ((b : ℝ) - r) = Y t
  rw [show (b : ℝ) - r = δ + t by dsimp [δ, t]; ring]
  exact (hu ⟨ht.1, le_rfl⟩).trans (hv ⟨ht.1, le_rfl⟩).symm

private theorem scalar_restart_expectation_comp (γ : ℝ) (hγ : γ ≠ 0) (μ : Paper.ParisiMeasure)
    (r q b : Paper.Overlap) (hrq : (r : ℝ) ≤ q) (hqb : (q : ℝ) ≤ b)
    (F : ℝ → ℝ) (hF : Measurable F) (L : ℝ) (hL : ∀ x, ‖F x‖ ≤ L) (x : ℝ) :
    scalarTransitionExpectation γ μ r q hrq (scalarTransitionExpectation γ μ q b hqb F) x =
      scalarTransitionExpectation γ μ r b (hrq.trans hqb) F x := by
  let δ : ℝ := (q : ℝ) - r
  let Y : Paper.BrownianSample → ℝ := fun z =>
    parisiPhysicalRestartEndpoint γ μ r q hrq (x, canonicalBrownianPath z)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hrq
  have hδ' : (δ.toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ hδ]
    dsimp [δ]
    linarith [q.property.2, r.property.1]
  have hYe : Y = canonicalParisiRestartState γ x μ r r.property.1 δ.toNNReal := by
    funext z
    dsimp only [Y]
    rw [scalarPhysicalRestartEndpoint_eq_flow, canonicalParisiRestartState,
      canonicalParisiItoState_eq _ _ _ _ _ _ _ hδ' z, Real.coe_toNNReal _ hδ]
    rfl
  have hY : Measurable[canonicalBrownianFiltration δ.toNNReal] Y := by
    rw [hYe]
    exact (stronglyAdapted_canonicalParisiRestartState γ x μ r r.property.1 _).measurable
  have hYm : Measurable Y := hY.mono (canonicalBrownianFiltration.le _) le_rfl
  let ν := canonicalBrownianMeasure.map Y
  let H : ℝ × C(Paper.Overlap, ℝ) → ℝ :=
    fun p => F (parisiPhysicalRestartEndpoint γ μ q b hqb p)
  have hH : Measurable H := hF.comp (measurable_parisiPhysicalRestartEndpoint γ hγ μ q b hqb)
  have hHi : Integrable H (ν.prod canonicalWienerMeasure) :=
    (integrable_const L).mono' hH.aestronglyMeasurable (.of_forall fun _ => hL _)
  have hlaw := canonicalFutureBrownianPath_joint_law δ.toNNReal Y hY
  have hpair := hYm.prodMk (measurable_canonicalFutureBrownianPath δ.toNNReal)
  have hw (c : Paper.Overlap) (hrc : (r : ℝ) ≤ c) (G : ℝ → ℝ) (hG : Measurable G) :
      scalarTransitionExpectation γ μ r c hrc G x =
        ∫ z, G (parisiPhysicalRestartEndpoint γ μ r c hrc (x, canonicalBrownianPath z))
          ∂canonicalBrownianMeasure :=
    integral_map measurable_canonicalBrownianPath.aemeasurable
      (hG.comp ((measurable_parisiPhysicalRestartEndpoint γ hγ μ r c hrc).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  let G := scalarTransitionExpectation γ μ q b hqb F
  have hG : Measurable G := measurable_scalarTransitionExpectation γ hγ μ q b hqb F hF
  calc
    _ = ∫ z, G (Y z) ∂canonicalBrownianMeasure := hw q hrq G hG
    _ = ∫ y, G y ∂ν := (integral_map hYm.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ p, H p ∂ν.prod canonicalWienerMeasure := (integral_prod H hHi).symm
    _ = ∫ z, H (Y z, canonicalFutureBrownianPath δ.toNNReal z) ∂canonicalBrownianMeasure := by
      rw [← hlaw]
      exact integral_map hpair.aemeasurable hH.aestronglyMeasurable
    _ = _ := by
      rw [hw b (hrq.trans hqb) F hF]
      apply integral_congr_ae
      exact .of_forall fun z => congrArg F (scalar_restart_path_comp γ μ r q b hrq hqb x z).symm

private theorem scalar_transition_comp (D : Trial) (hN : 2 ≤ D.N)
    {a c b : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ 1)
    (F : ℝ → ℝ) (hF : Measurable F) (L : ℝ) (hL : ∀ x, ‖F x‖ ≤ L) (x : ℝ) :
    scalarColumnTransition D a c (scalarColumnTransition D c b F) x =
      scalarColumnTransition D a b F x := by
  rw [scalarColumnTransition_eq D (ha.trans hac) hcb hb F,
    scalarColumnTransition_eq D ha hac (hcb.trans hb),
    scalarColumnTransition_eq D ha (hac.trans hcb) hb F]
  exact scalar_restart_expectation_comp (Real.sqrt (scalarSpeed D))
    (Real.sqrt_ne_zero'.mpr (scalarColumnSpeed_pos D hN)) (imageProfile D)
    ⟨a, ha, (hac.trans hcb).trans hb⟩ ⟨c, ha.trans hac, hcb.trans hb⟩
    ⟨b, ha.trans (hac.trans hcb), hb⟩ hac hcb F hF L hL x

private theorem continuous_transition_family {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    (D : Trial) (a b : A → Paper.Overlap) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ p, (a p : ℝ) ≤ b p) (x : A → ℝ) (hx : Continuous x)
    (F : A × ℝ → ℝ) (hF : Continuous F) (L : ℝ) (hL : ∀ p, ‖F p‖ ≤ L) :
    Continuous (fun p => scalarColumnTransition D (a p) (b p) (fun y => F (p, y)) (x p)) := by
  let γ := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let E := fun p : A × C(Paper.Overlap, ℝ) =>
    scalarFutureEndpointExtended γ μ (a p.1) (b p.1) (x p.1) p.2
  have hE : Continuous E := (continuous_scalarFutureEndpointExtended γ).comp
    (continuous_const.prodMk ((ha.comp continuous_fst).prodMk
      ((hb.comp continuous_fst).prodMk (hx.comp continuous_fst))) |>.prodMk continuous_snd)
  have heq : (fun p => scalarColumnTransition D (a p) (b p) (fun y => F (p, y)) (x p)) =
      fun p => ∫ P, F (p, E (p, P)) ∂canonicalWienerMeasure := by
    funext p
    rw [scalarColumnTransition_eq D (a p).property.1 (hab p) (b p).property.2]
    unfold scalarTransitionExpectation
    apply integral_congr_ae
    exact .of_forall fun P => by
      dsimp only [E]
      rw [scalarFutureEndpointExtended_eq γ μ (a p) (b p) (hab p) (x p) P]
  rw [heq]
  exact continuous_of_dominated (fun p =>
    (hF.comp (continuous_const.prodMk (hE.comp (continuous_const.prodMk continuous_id)))).measurable.aestronglyMeasurable)
    (fun p => .of_forall fun P => hL (p, E (p, P)))
    (integrable_const L) (.of_forall fun P =>
      hF.comp (continuous_id.prodMk (hE.comp (continuous_id.prodMk continuous_const))))

private theorem continuous_parameter_deriv {A : Type*} [TopologicalSpace A] {f : A → ℝ → ℝ}
    (hc : Continuous (fun p : A × ℝ => f p.1 p.2)) (hf : ∀ p, ContDiff ℝ 2 (f p))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p x, ‖deriv (deriv (f p)) x‖ ≤ B) :
    Continuous (fun p : A × ℝ => deriv (f p.1) p.2) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  let t := ε / (B + 1)
  have ht : 0 < t := div_pos hε (by linarith)
  have hBt : B * t < ε := by
    have he : t * (B + 1) = ε := div_mul_cancel₀ ε (by linarith)
    nlinarith
  refine ⟨fun p => (f p.1 (p.2 + t) - f p.1 p.2) / t,
    ((hc.comp (continuous_fst.prodMk (continuous_snd.add_const t))).sub hc).div_const t, ?_⟩
  intro p
  have hpx : p.2 < p.2 + t := lt_add_of_pos_right _ ht
  have hd : Differentiable ℝ (f p.1) := (hf p.1).differentiable (by norm_num)
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (f p.1) hpx hd.continuous.continuousOn
    hd.differentiableOn
  rw [show p.2 + t - p.2 = t by ring] at he
  apply hεu
  dsimp only
  rw [← he, dist_comm, dist_eq_norm]
  have hl := lipschitzWith_of_nnnorm_deriv_le (C := ⟨B, hB⟩)
    (hf p.1).differentiable_deriv_two (fun z => hb p.1 z)
  have hm : ‖deriv (f p.1) y - deriv (f p.1) p.2‖ ≤ B * ‖y - p.2‖ := by
    have h := hl.dist_le_mul y p.2
    change dist (deriv (f p.1) y) (deriv (f p.1) p.2) ≤ B * dist y p.2 at h
    simpa only [dist_eq_norm] using h
  apply hm.trans_lt
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hy.1.le)]
  exact (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hB).trans_lt hBt

private theorem constant_column_test (F : ℝ → ℝ) (a b : ℝ)
    (hF : ∀ j : ℕ, ContDiff ℝ j F ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedDeriv j F x‖ ≤ B) :
    ScalarColumnTimeTest (fun _ => F) (fun _ _ => 0) a b := by
  refine ⟨?_, measurable_const, fun _ _ => continuous_const,
    ⟨0, le_rfl, fun _ _ _ => by simp⟩, ?_⟩
  · intro j
    obtain ⟨B, hB, hBj⟩ := (hF j).2
    exact ⟨B, hB, fun _ _ => ⟨(hF j).1, hBj⟩,
      (((hF j).1.continuous_iteratedDeriv' j).comp continuous_snd).continuousOn⟩
  · intro u v _ _ _ x
    exact ⟨intervalIntegrable_const, by simp⟩

private theorem continuation_jets (D : Trial) (hN : 2 ≤ D.N) (b : ℝ) (hb : b ≤ 1)
    (W : ℝ → ℝ)
    (hW : ∀ j : ℕ, ContDiff ℝ j W ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖iteratedDeriv j W x‖ ≤ B) :
    ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc (0 : ℝ) b,
      ContDiff ℝ j (scalarColumnTransition D a b W) ∧
      ∀ x, ‖iteratedDeriv j (scalarColumnTransition D a b W) x‖ ≤ B := by
  choose B hB hBj using fun j => (hW j).2
  intro j
  obtain ⟨C, hC, hc⟩ := scalar_transition_uniform_jets D.β D.positiveBeta j
  let J := ∑ r ∈ Finset.range (j + 1), B r
  have hJ : 0 ≤ J := Finset.sum_nonneg (fun r _ => hB r)
  refine ⟨C * J, mul_nonneg hC.le hJ, ?_⟩
  intro a ha
  exact hc D rfl hN a b J W ha.1 ha.2 hb hJ (hW j).1 fun r hr x =>
    (hBj r x).trans (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range.mpr (by omega)))

private theorem continuation_jets_continuous (D : Trial) (b : ℝ) (hb : b ≤ 1) (W : ℝ → ℝ)
    (hW : Continuous W) (L : ℝ) (hL : ∀ x, ‖W x‖ ≤ L)
    (hV : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc (0 : ℝ) b,
      ContDiff ℝ j (scalarColumnTransition D a b W) ∧
      ∀ x, ‖iteratedDeriv j (scalarColumnTransition D a b W) x‖ ≤ B) :
    ∀ j : ℕ, Continuous (fun p : Icc (0 : ℝ) b × ℝ =>
      iteratedDeriv j (scalarColumnTransition D p.1 b W) p.2) := by
  let A := Icc (0 : ℝ) b
  let V := fun a : A => scalarColumnTransition D a b W
  intro j
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    apply continuous_transition_family D
      (fun p : A × ℝ => (⟨p.1, p.1.property.1, p.1.property.2.trans hb⟩ : Paper.Overlap))
      (fun p => (⟨b, p.1.property.1.trans p.1.property.2, hb⟩ : Paper.Overlap))
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
      (continuous_const.subtype_mk _)
      (fun p => p.1.property.2) Prod.snd continuous_snd
      (fun p => W p.2) (hW.comp continuous_snd) L (fun p => hL p.2)
  | succ j ih =>
    obtain ⟨B, hB, hbV⟩ := hV (j + 2)
    simp only [iteratedDeriv_succ]
    apply continuous_parameter_deriv ih (f := fun a : A => iteratedDeriv j (V a)) ?_ hB ?_
    · intro a
      rw [iteratedDeriv_eq_iterate]
      apply ContDiff.iterate_deriv' 2 j
      simpa only [add_comm] using (hbV a a.property).1
    · intro a x
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
      exact (hbV a a.property).2 x

private theorem hasDerivWithinAt_of_endpoint_integrals {a b : ℝ} (hab : a < b)
    (u : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (hH : ContinuousWithinAt (fun p : ℝ × ℝ => H p.1 p.2) (Icc a b ×ˢ Icc a b) (a, a))
    (hu : ∀ c ∈ Ioc a b, IntervalIntegrable (H c) volume a c ∧
      u c - u a = -(∫ w in a..c, H c w)) :
    HasDerivWithinAt u (-(H a a)) (Ioi a) a := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : a ∉ Ioi a)).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hH (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ c in 𝓝[>] a, c < min b (a + δ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hab (lt_add_of_pos_right _ hδ)))
  filter_upwards [self_mem_nhdsWithin, hsmall] with c hac hc
  have hc' : c ∈ Ioc a b := ⟨hac, (lt_min_iff.mp hc).1.le⟩
  have hshort : c - a < δ := by linarith [(lt_min_iff.mp hc).2]
  have hn : ‖∫ w in a..c, H c w - H a a‖ ≤ (ε / 2) * (c - a) := by
    rw [← abs_of_pos (sub_pos.mpr hac)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro w hw
    rw [uIoc_of_le hac.le] at hw
    have he := hnear (x := (c, w))
      (show (c, w) ∈ Icc a b ×ˢ Icc a b from
        ⟨Ioc_subset_Icc_self hc', ⟨hw.1.le, hw.2.trans hc'.2⟩⟩) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hac)] using hshort,
        by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw.1)]; linarith [hw.2]⟩)
    exact (by simpa only [dist_eq_norm] using he : ‖H c w - H a a‖ < ε / 2).le
  obtain ⟨hi, he⟩ := hu c hc'
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hn
  rw [slope_def_field, he, Real.dist_eq, show
    -(∫ w in a..c, H c w) / (c - a) - -(H a a) =
      -((∫ w in a..c, H c w) - (c - a) * H a a) / (c - a) by
      field_simp [sub_ne_zero.mpr hac.ne']; ring,
    abs_div, abs_neg, abs_of_pos (sub_pos.mpr hac)]
  exact ((div_le_iff₀ (sub_pos.mpr hac)).mpr hn).trans_lt (by linarith)

private theorem scalar_transition_self (D : Trial) (hN : 2 ≤ D.N) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (F : ℝ → ℝ) (hF : Measurable F) (x : ℝ) :
    scalarColumnTransition D a a F x = F x := by
  rw [scalarColumnTransition_eq D ha.1 le_rfl ha.2]
  exact scalarTransitionExpectation_self _ (Real.sqrt_ne_zero'.mpr (scalarColumnSpeed_pos D hN))
    _ _ F hF x

private theorem iteratedDeriv_two_eq (F : ℝ → ℝ) :
    iteratedDeriv 2 F = deriv (deriv F) := by
  simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := F))

private theorem generator_expectation_continuous_right (D : Trial)
    (hd : 0 ≤ scalarSpeed D) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (V : ℝ → ℝ → ℝ) (x : ℝ)
    (hV : ∀ j : ℕ, Continuous (fun p : Icc (0 : ℝ) b × ℝ =>
      iteratedDeriv j (V p.1) p.2))
    (B₁ B₂ : ℝ)
    (hB₁ : ∀ w ∈ Icc (0 : ℝ) b, ∀ y, ‖iteratedDeriv 1 (V w) y‖ ≤ B₁)
    (hB₂ : ∀ w ∈ Icc (0 : ℝ) b, ∀ y, ‖iteratedDeriv 2 (V w) y‖ ≤ B₂) :
    ContinuousWithinAt (fun p : ℝ × ℝ =>
      scalarColumnTransition D a p.2 (scalarColumnGenerator D p.2 (V p.1)) x)
      (Icc a b ×ˢ Icc a b) (a, a) := by
  let d := scalarSpeed D
  let μ := imageProfile D
  let S := Icc a b ×ˢ Icc a b
  let p₀ : S := ⟨(a, a), ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hab⟩⟩⟩
  let P := S × Paper.Overlap
  let c : S → Icc (0 : ℝ) b := fun p =>
    ⟨p.1.1, ha.trans p.property.1.1, p.property.1.2⟩
  let w : P → Paper.Overlap := fun p =>
    ⟨p.1.1.2, ha.trans p.1.property.2.1, p.1.property.2.2.trans hb⟩
  let J (j : ℕ) (p : P × ℝ) := iteratedDeriv j (V (c p.1.1)) p.2
  let G (p : P × ℝ) := scalarColumnGradient D (w p.1) p.2
  let M (p : P × ℝ) : ℝ := p.1.2
  let F (p : P × ℝ) := d / 2 * J 2 p + d * M p * G p * J 1 p
  have hc : Continuous c := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hw : Continuous w :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have harg : Continuous (fun p : P × ℝ => (c p.1.1, p.2)) :=
    (hc.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
  have hJ (j : ℕ) : Continuous (J j) := (hV j).comp harg
  have hG : Continuous G := (continuous_parisiGradient (Real.sqrt d) μ).comp
    ((continuous_subtype_val.comp (hw.comp continuous_fst)).prodMk continuous_snd)
  have hM : Continuous M :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hF : Continuous F :=
    ((hJ 2).const_mul (d / 2)).add (((hM.const_mul d).mul hG).mul (hJ 1))
  have hBF (p : P × ℝ) : ‖F p‖ ≤ d / 2 * B₂ + d * B₁ := by
    have hj₁ : ‖J 1 p‖ ≤ B₁ := hB₁ _ (c p.1.1).property p.2
    have hj₂ : ‖J 2 p‖ ≤ B₂ := hB₂ _ (c p.1.1).property p.2
    have hp := p.1.2.property
    have hG₁ : ‖G p‖ ≤ 1 :=
      norm_parisiGradient_le_one (Real.sqrt d) μ ((w p.1 : ℝ), p.2)
    have hg : d * M p * ‖G p‖ ≤ d :=
      (mul_le_of_le_one_right (mul_nonneg hd hp.1) hG₁).trans
        (mul_le_of_le_one_right hd hp.2)
    change ‖d / 2 * J 2 p + d * M p * G p * J 1 p‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have hd₂ : 0 ≤ d / 2 := div_nonneg hd (by norm_num)
    simp only [norm_mul, Real.norm_of_nonneg hd₂,
      Real.norm_of_nonneg (show 0 ≤ d from hd), Real.norm_of_nonneg (show 0 ≤ M p from hp.1)]
    exact add_le_add (mul_le_mul_of_nonneg_left hj₂ hd₂)
      (mul_le_mul hg hj₁ (norm_nonneg _) hd)
  let T : P → ℝ := fun p => scalarColumnTransition D a (w p) (fun y => F (p, y)) x
  have hT : Continuous T :=
    continuous_transition_family D (fun _ => ⟨a, ha, hab.trans hb⟩) w continuous_const hw
      (fun p => p.1.property.2.1) (fun _ => x) continuous_const F hF _ hBF
  let m : S → Paper.Overlap := fun p =>
    ⟨parisiCDF μ p.1.2, parisiCDF_nonneg _ _, parisiCDF_le_one _ _⟩
  have hmlim : Tendsto (fun p : S => p.1.2) (𝓝 p₀) (𝓝[Ici a] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.comp continuous_subtype_val).continuousAt,
      .of_forall fun p => p.property.2.1⟩
  have hm₀ : ContinuousAt m p₀ := by
    rw [ContinuousAt, tendsto_subtype_rng]
    exact (FRSB.parisiCDF_right_continuous μ a).tendsto.comp hmlim
  have hHT (p : S) : T (p, m p) =
      scalarColumnTransition D a p.1.2 (scalarColumnGenerator D p.1.2 (V p.1.1)) x := by
    change T (p, m p) = scalarColumnTransition D a p.1.2
      (fun y => scalarColumnGenerator D p.1.2 (V p.1.1) y) x
    simp only [T, F, J, G, M, c, w, m, d, μ, scalarColumnGenerator, scalarColumnDrift,
      iteratedDeriv_one, iteratedDeriv_two_eq]
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ p₀.property]
  change ContinuousAt (fun p : S =>
    scalarColumnTransition D a p.1.2 (scalarColumnGenerator D p.1.2 (V p.1.1)) x) p₀
  rw [← funext hHT]
  exact hT.continuousAt.comp (continuousAt_id.prodMk hm₀)

set_option maxHeartbeats 950000 in
private theorem scalar_backward
    (forward : PhysicalColumnScalarForwardStatement) (D : Trial) (hN : 2 ≤ D.N)
    (W : ℝ → ℝ)
    (hW : ∀ j : ℕ, ContDiff ℝ j W ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖iteratedDeriv j W x‖ ≤ B)
    (a₀ a₁ b x : ℝ) (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (ha₁ : a₁ ≤ b) (hb : b ≤ 1) :
    let g := fun w => scalarColumnGenerator D w (scalarColumnTransition D w b W) x
    IntervalIntegrable g volume a₀ a₁ ∧
      scalarColumnTransition D a₁ b W x - scalarColumnTransition D a₀ b W x =
        -(∫ w in a₀..a₁, g w) := by
  let V := fun w => scalarColumnTransition D w b W
  let g := fun w => scalarColumnGenerator D w (V w) x
  let d := scalarSpeed D
  let μ := imageProfile D
  have hd : 0 ≤ d := (scalarColumnSpeed_pos D hN).le
  obtain ⟨L, _, hL⟩ := (hW 0).2
  have hL' : ∀ x, ‖W x‖ ≤ L := by simpa only [iteratedDeriv_zero] using hL
  have hWc := (hW 0).1.continuous
  have hV := continuation_jets D hN b hb W hW
  have hVc := continuation_jets_continuous D b hb W hWc L hL' hV
  have hslice (j : ℕ) : ContinuousOn (fun w => iteratedDeriv j (V w) x) (Icc 0 b) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((hVc j).comp (continuous_id.prodMk continuous_const))
  have hgradient : Continuous (fun p : ℝ × ℝ => scalarColumnGradient D p.1 p.2) :=
    continuous_parisiGradient _ _
  have hsubset : uIcc a₀ a₁ ⊆ Icc 0 b := by
    rw [uIcc_of_le ha₀₁]
    exact Icc_subset_Icc ha₀ ha₁
  have hint : IntervalIntegrable g volume a₀ a₁ := by
    have hfirst := (((hslice 2).mono hsubset).const_mul (d / 2)).intervalIntegrable
      (μ := volume)
    have hgradSlice : Continuous (fun w => scalarColumnGradient D w x) :=
      hgradient.comp (continuous_id.prodMk continuous_const)
    have hsecond := ((parisiCDF_intervalIntegrable μ a₀ a₁).const_mul d).mul_continuousOn
      (hgradSlice.continuousOn.mul ((hslice 1).mono hsubset))
    change IntervalIntegrable (fun w =>
      d / 2 * deriv (deriv (V w)) x + d * parisiCDF μ w * scalarColumnGradient D w x *
        deriv (V w) x) volume a₀ a₁
    simpa only [iteratedDeriv_two_eq, iteratedDeriv_one, Pi.mul_apply, mul_assoc] using
      hfirst.add hsecond
  have hcont : ContinuousOn (fun w => V w x) (Icc a₀ a₁) := by
    simpa only [iteratedDeriv_zero] using
      (hslice 0).mono (Icc_subset_Icc ha₀ ha₁)
  have hright (a : ℝ) (ha : a ∈ Ioo a₀ a₁) :
      HasDerivWithinAt (fun w => V w x) (-g a) (Ioi a) a := by
    have ha0 : 0 ≤ a := ha₀.trans ha.1.le
    have hab : a < b := ha.2.trans_le ha₁
    have ha1 : a ≤ 1 := hab.le.trans hb
    let H := fun c w => scalarColumnTransition D a w (scalarColumnGenerator D w (V c)) x
    obtain ⟨B₁, _, hB₁⟩ := hV 1
    obtain ⟨B₂, _, hB₂⟩ := hV 2
    have hH : ContinuousWithinAt (fun p : ℝ × ℝ => H p.1 p.2)
        (Icc a b ×ˢ Icc a b) (a, a) :=
      generator_expectation_continuous_right D hd ha0 hab.le hb V x hVc B₁ B₂
        (fun w hw => (hB₁ w hw).2) (fun w hw => (hB₂ w hw).2)
    have hdiag : H a a = g a := by
      have hgen : Continuous (scalarColumnGenerator D a (V a)) := by
        unfold scalarColumnGenerator scalarColumnDrift
        rw [← iteratedDeriv_two_eq, ← iteratedDeriv_one]
        exact (((hB₂ a ⟨ha0, hab.le⟩).1.continuous_iteratedDeriv' 2).const_mul (d / 2)).add
          (((hgradient.comp (continuous_const.prodMk continuous_id)).const_mul
            (d * parisiCDF μ a)).mul
              ((hB₁ a ⟨ha0, hab.le⟩).1.continuous_iteratedDeriv' 1))
      exact scalar_transition_self D hN a ⟨ha0, ha1⟩ _ hgen.measurable x
    rw [← hdiag]
    apply hasDerivWithinAt_of_endpoint_integrals hab (fun w => V w x) H hH
    intro z hz
    have hz₀ : z ∈ Icc 0 b := ⟨ha0.trans hz.1.le, hz.2⟩
    have hVtest (j : ℕ) : ContDiff ℝ j (V z) ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ y, ‖iteratedDeriv j (V z) y‖ ≤ B := by
      obtain ⟨B, hB, hh⟩ := hV j
      exact ⟨(hh z hz₀).1, B, hB, (hh z hz₀).2⟩
    obtain ⟨hi, he⟩ := forward D hN (fun _ => V z) (fun _ _ => 0) a a z x
      ha0 le_rfl hz.1.le (hz.2.trans hb) (constant_column_test (V z) a z hVtest)
    simp only [zero_add] at hi he
    change scalarColumnTransition D a z (V z) x - scalarColumnTransition D a a (V z) x =
      ∫ w in a..z, H z w at he
    have hcompose : scalarColumnTransition D a z (V z) x = V a x :=
      scalar_transition_comp D hN ha0 hz.1.le hz.2 hb W hWc.measurable L hL' x
    rw [hcompose,
      scalar_transition_self D hN a ⟨ha0, ha1⟩ (V z) (hVtest 0).1.continuous.measurable x]
      at he
    exact ⟨hi, by rw [← he, neg_sub]⟩
  refine ⟨hint, ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha₀₁ hcont hright hint.neg
  simpa only [intervalIntegral.integral_neg] using he.symm

end SKUpper

public theorem SKUpper.W.K_III_5_6b_57e178f1ca88.main :
    SKUpper.PhysicalColumnScalarForwardStatement → SKUpper.PhysicalColumnScalarBackwardJetsStatement := by
  intro forward
  refine ⟨SKUpper.scalar_backward forward, ?_⟩
  intro β hβ j
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  obtain ⟨G, hG, hg⟩ := SKUpper.scalarColumnGradient_uniform_jets β hβ₀ j
  obtain ⟨A, _, hj⟩ := SKUpper.scalar_transition_uniform_jets β hβ₀ j
  refine ⟨max G A, hG.trans_le (le_max_left _ _), ?_⟩
  intro D hD hN
  constructor
  · intro w hw
    exact ⟨(hg D hD hN w hw).1,
      fun x => ((hg D hD hN w hw).2 x).trans (le_max_left _ _)⟩
  · intro a b B F ha hab hb hB hF hFB
    obtain ⟨hs, hbound⟩ := hj D hD hN a b B F ha hab hb hB hF hFB
    exact ⟨hs, fun x => (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)⟩
