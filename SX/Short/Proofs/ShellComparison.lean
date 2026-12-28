module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal BigOperators

private theorem shell_rpow_measurable (D : Trial) (hρ : 0 < D.ρ) {p : ℝ} (hp : 0 ≤ p) :
    Measurable (fun q : Level => ∫ z, |centeredOverlap D q z|^p ∂replicaLaw D q) := by
  let J := physicalLaw D
  let Ω := Configuration D.N
  let K := terminalKernel D
  let F (q : Level) (σ τ : Ω) := |overlap D.N σ τ - expectedSelfOverlap D q|^p
  let G (q : Level) (z : Sample D) :=
    ∑ σ : Ω, ∑ τ : Ω, jointSpinWeight D q z σ * jointSpinWeight D q z τ * F q σ τ
  have hjoint := jointSpinVersion_of_shiftedRestart shiftedRestartSpinContinuity_of_deps D hρ
  have hG : Measurable (Function.uncurry G) := by
    have hg : Measurable (fun z : Level × Sample D => expectedSelfOverlap D z.1) :=
      (continuous_vectorMeanOverlap _ _ _ _ _).measurable.comp measurable_fst
    have hF (σ τ : Ω) : Measurable (fun z : Level × Sample D => F z.1 σ τ) := by
      change Measurable (fun z : Level × Sample D =>
        |overlap D.N σ τ - expectedSelfOverlap D z.1|^p)
      exact (continuous_abs.rpow_const (fun _ => Or.inr hp)).measurable.comp
        (measurable_const.sub hg)
    change Measurable (fun z : Level × Sample D =>
      ∑ σ : Ω, ∑ τ : Ω, jointSpinWeight D z.1 z.2 σ * jointSpinWeight D z.1 z.2 τ * F z.1 σ τ)
    exact Finset.measurable_sum _ (fun σ _ => Finset.measurable_sum _ (fun τ _ =>
      ((hjoint.1 σ).mul (hjoint.1 τ)).mul (hF σ τ)))
  have he (q : Level) :
      (∫ z, |centeredOverlap D q z|^p ∂replicaLaw D q) = ∫ z, G q z ∂J := by
    have hK : IsMarkovKernel (K q) := vectorConditionalTerminalSpinKernel_markov
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have hP : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have hpow : Integrable (fun z : ForkSample D => |centeredOverlap D q z|^p)
        (replicaLaw D q) := by
      refine Integrable.of_bound
        ((continuous_abs.rpow_const (fun _ => Or.inr hp)).measurable.comp
          (centeredOverlap_measurable D q)).aestronglyMeasurable
        ((2:ℝ)^p) (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (centeredOverlap_bound D q z) hp
    change (∫ z : ForkSample D, |centeredOverlap D q z|^p ∂
      (J ⊗ₘ (K q ×ₖ K q))) = _
    rw [Measure.integral_compProd (μ := J) (κ := K q ×ₖ K q) hpow]
    apply integral_congr_ae
    have hw : ∀ᵐ z ∂J, ∀ σ : Ω, jointSpinWeight D q z σ = (K q z).real {σ} :=
      ae_all_iff.mpr (hjoint.2 q)
    filter_upwards [hw] with z hz
    change (∫ y : Ω × Ω, F q y.1 y.2 ∂((K q ×ₖ K q) z)) = G q z
    rw [Kernel.prod_apply, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    unfold G
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, hz, hz, smul_eq_mul]
  simp_rw [he]
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := J)).measurable

private theorem shell_rpow_integrand_integrable (D : Trial) (q : Level) {p : ℝ}
    (hp : 0 ≤ p) : Integrable (fun z : ForkSample D => |centeredOverlap D q z|^p)
      (replicaLaw D q) := by
  let : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  refine Integrable.of_bound
    ((continuous_abs.rpow_const (fun _ => Or.inr hp)).measurable.comp
      (centeredOverlap_measurable D q)).aestronglyMeasurable
    ((2:ℝ)^p) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (centeredOverlap_bound D q z) hp

private theorem shell_rpow_bound (D : Trial) (q : Level) {p : ℝ} (hp : 0 ≤ p) :
    ‖∫ z : ForkSample D, |centeredOverlap D q z|^p ∂replicaLaw D q‖ ≤ (2:ℝ)^p := by
  let : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hI := shell_rpow_integrand_integrable D q hp
  calc
    _ ≤ ∫ z : ForkSample D, ‖|centeredOverlap D q z|^p‖ ∂replicaLaw D q :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _z : ForkSample D, (2:ℝ)^p ∂replicaLaw D q := by
      apply integral_mono hI.norm (integrable_const _)
      intro z
      change ‖|centeredOverlap D q z|^p‖ ≤ (2:ℝ)^p
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (centeredOverlap_bound D q z) hp
    _ = (2:ℝ)^p := by simp

private theorem predictor_rpow_measurable (D : Trial) {p : ℝ} (hp : 0 ≤ p) :
    Measurable (fun q : Level => ∫ z, |centeredSelf D q z|^p ∂physicalLaw D) := by
  have hf : Measurable (fun u : Level × Sample D => |centeredSelf D u.1 u.2|^p) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hp)).measurable.comp
      (actualCenteredSelf_joint D)
  exact hf.stronglyMeasurable.integral_prod_right.measurable

private theorem predictor_rpow_integrable (D : Trial) (p : ℝ) (hp : 0 ≤ p)
    (ν : Measure Level) [IsFiniteMeasure ν] :
    Integrable (fun q : Level => ∫ z, |centeredSelf D q z|^p ∂physicalLaw D) ν := by
  let : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  refine Integrable.of_bound (predictor_rpow_measurable D hp).aestronglyMeasurable 1
    (.of_forall fun q => ?_)
  have hI : Integrable (fun z : Sample D => |centeredSelf D q z|^p) (physicalLaw D) := by
    refine Integrable.of_bound
      ((continuous_abs.rpow_const (fun _ => Or.inr hp)).measurable.comp
        ((actualCenteredSelf_joint D).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      1 (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (actualCenteredSelf_abs_le D q z) hp
  calc
    _ ≤ ∫ z : Sample D, ‖|centeredSelf D q z|^p‖ ∂physicalLaw D :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _z : Sample D, (1:ℝ) ∂physicalLaw D := by
      apply integral_mono hI.norm (integrable_const _)
      intro z
      change ‖|centeredSelf D q z|^p‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) (actualCenteredSelf_abs_le D q z) hp
    _ = 1 := by simp

private theorem replica_fst_marginal (D : Trial) (q : Level) :
    (replicaLaw D q).map Prod.fst = physicalLaw D := by
  let : IsMarkovKernel (terminalKernel D q) := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  change (physicalLaw D ⊗ₘ (terminalKernel D q ×ₖ terminalKernel D q)).fst = _
  exact Measure.fst_compProd (physicalLaw D) (terminalKernel D q ×ₖ terminalKernel D q)

private theorem shell_add_rpow_bound {p a b : ℝ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) :
    |a+b|^p ≤ 4*(|a|^p+|b|^p) := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp1
  let v : Fin 2 → ℝ := ![|a|, |b|]
  have hv (i : Fin 2) : v i ∈ Set.Ici (0:ℝ) := by
    fin_cases i <;> simp [v, abs_nonneg]
  have hJ := (convexOn_rpow hp1).map_sum_le
    (s := Set.Ici (0:ℝ)) (t := Finset.univ)
    (w := fun _ : Fin 2 => (1/2:ℝ)) (p := v)
    (by intro i hi; norm_num)
    (by simp) (by intro i hi; exact hv i)
  have hmean : ((|a|+|b|)/2)^p ≤ (|a|^p+|b|^p)/2 := by
    calc
      ((|a|+|b|)/2)^p = ((1/2:ℝ)*|a|+(1/2:ℝ)*|b|)^p := by congr 1; ring
      _ ≤ (1/2:ℝ)*|a|^p+(1/2:ℝ)*|b|^p := by simpa [v] using hJ
      _ = (|a|^p+|b|^p)/2 := by ring
  have hpow : (|a| + |b|)^p ≤ ((2:ℝ)^p/2) * (|a|^p + |b|^p) := by
    calc
      (|a| + |b|)^p = (2*((|a|+|b|)/2))^p := by congr 1; ring
      _ = (2:ℝ)^p * ((|a|+|b|)/2)^p := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ (2:ℝ)^p * ((|a|^p+|b|^p)/2) :=
        mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (by norm_num) p)
      _ = _ := by ring
  have hcoeff : (2:ℝ)^p/2 ≤ 4 := by
    calc
      (2:ℝ)^p/2 ≤ (2:ℝ)^(3:ℝ)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hp3
      _ = 4 := by norm_num
  calc
    |a+b|^p ≤ (|a|+|b|)^p := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hp0
    _ ≤ ((2:ℝ)^p/2)*(|a|^p+|b|^p) := hpow
    _ ≤ 4*(|a|^p+|b|^p) := mul_le_mul_of_nonneg_right hcoeff (by positivity)

private theorem shell_residual_rpow_sq {p t : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    (ht : |t| ≤ 2) : |t|^p ≤ 2*t^2 := by
  have hp0 : 0 < p := by linarith
  let u := |t|
  have hu0 : 0 ≤ u := abs_nonneg t
  have hu2 : u ≤ 2 := ht
  change u^p ≤ 2*t^2
  rw [← sq_abs t]
  by_cases hu1 : u ≤ 1
  · by_cases huz : u = 0
    · have ht0 : t = 0 := abs_eq_zero.mp (by simpa [u] using huz)
      rw [huz, Real.zero_rpow (ne_of_gt hp0)]
      simp [ht0]
    · have hup : u^p ≤ u^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne hu0 (Ne.symm huz)) hu1 (by linarith)
      rw [show u^(2:ℝ) = u^2 from Real.rpow_natCast u 2] at hup
      change u^p ≤ 2*u^2
      nlinarith [sq_nonneg u, hup]
  · have huge : 1 ≤ u := le_of_not_ge hu1
    have hup : u^p ≤ u^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le huge hp3
    rw [show u^(3:ℝ) = u^3 from Real.rpow_natCast u 3] at hup
    have hu_sq : 0 ≤ u^2 := sq_nonneg u
    have hmul : u^3 ≤ 2*u^2 := by nlinarith [hu2, hu_sq]
    change u^p ≤ 2*u^2
    exact hup.trans hmul

private theorem shell_pointwise_comparison (D : Trial) (q : Level) {p : ℝ}
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (z : ForkSample D) :
    |centeredOverlap D q z|^p ≤ 8*(|centeredSelf D q z.1|^p +
      (overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1)^2) := by
  let a := overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1
  let b := centeredSelf D q z.1
  have hsplit : centeredOverlap D q z = a+b := by
    simp [a, b, centeredOverlap, centeredSelf]
  have hthermal : |a| ≤ 2 := by
    have ho := abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2
    have hs : selfOverlap D q z.1 ∈ Icc (0:ℝ) 1 :=
      vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
        (oldTimeBound D) q z.1
    exact (abs_sub _ _).trans
      ((add_le_add ho ((abs_of_nonneg hs.1).trans_le hs.2)).trans_eq (by norm_num))
  have hadd := shell_add_rpow_bound (p := p) (a := a) (b := b)
    (le_trans (by norm_num) hp2) hp3
  have hres := shell_residual_rpow_sq hp2 hp3 hthermal
  calc
    |centeredOverlap D q z|^p = |a+b|^p := by rw [hsplit]
    _ ≤ 4*(|a|^p+|b|^p) := hadd
    _ ≤ 8*(a^2+|b|^p) := by nlinarith [hres, Real.rpow_nonneg (abs_nonneg b) p]
    _ = 8*(|b|^p+a^2) := by ring
    _ = 8*(|centeredSelf D q z.1|^p +
      (overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1)^2) := by simp [a, b]

private theorem shell_pointwise_integral_comparison (D : Trial) (_hρ : 0 < D.ρ)
    (q : Level) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    (∫ z, |centeredOverlap D q z|^p ∂replicaLaw D q) ≤
      8*((∫ z, |centeredSelf D q z|^p ∂physicalLaw D) + physicalThermalSquare D q) := by
  let P := replicaLaw D q
  let f (z : ForkSample D) := |centeredOverlap D q z|^p
  let g (z : ForkSample D) := |centeredSelf D q z.1|^p
  let t (z : ForkSample D) := (overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1)^2
  let : IsProbabilityMeasure P := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hρpow : Integrable f P := shell_rpow_integrand_integrable D q hp0
  have hmarg := replica_fst_marginal D q
  have hgmeas : Measurable g := by
    have hmap : Measurable (fun z : ForkSample D => (q, z.1)) :=
      measurable_const.prodMk measurable_fst
    have h := (actualCenteredSelf_joint D).comp hmap
    exact (continuous_abs.rpow_const (fun _ => Or.inr hp0)).measurable.comp h
  have hboundg (z : ForkSample D) : ‖g z‖ ≤ 1 := by
    change ‖|centeredSelf D q z.1|^p‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (actualCenteredSelf_abs_le D q z.1) hp0
  have hgi : Integrable g P := Integrable.of_bound hgmeas.aestronglyMeasurable 1
    (.of_forall hboundg)
  have htmeas : Measurable (fun z : ForkSample D =>
      overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1) := by
    have ho : Measurable (fun z : ForkSample D => overlap D.N z.2.1 z.2.2) :=
      (measurable_of_finite (fun x : Configuration D.N × Configuration D.N =>
        overlap D.N x.1 x.2)).comp (measurable_snd.comp measurable_id)
    have hs : Measurable (fun z : ForkSample D => selfOverlap D q z.1) :=
      (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp
        measurable_fst
    exact ho.sub hs
  have htbound (z : ForkSample D) : |overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1| ≤ 2 := by
    have ho := abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2
    have hs : selfOverlap D q z.1 ∈ Icc (0:ℝ) 1 :=
      vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
        (oldTimeBound D) q z.1
    exact (abs_sub _ _).trans
      ((add_le_add ho ((abs_of_nonneg hs.1).trans_le hs.2)).trans_eq (by norm_num))
  have hti : Integrable t P := by
    have hsq : Measurable t := (htmeas.pow_const 2)
    refine Integrable.of_bound hsq.aestronglyMeasurable 4 (.of_forall fun z => ?_)
    change ‖(overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1)^2‖ ≤ 4
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := abs_le.mp (htbound z)
    nlinarith [hh.1, hh.2]
  have hmapg : (∫ z, g z ∂P) = ∫ z, |centeredSelf D q z|^p ∂physicalLaw D := by
    calc
      _ = ∫ z, (fun w : Sample D => |centeredSelf D q w|^p) (Prod.fst z) ∂P := by rfl
      _ = ∫ w, |centeredSelf D q w|^p ∂P.map Prod.fst :=
        (integral_map measurable_fst.aemeasurable
          ((continuous_abs.rpow_const (fun _ => Or.inr hp0)).measurable.comp
            ((actualCenteredSelf_joint D).comp
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable).symm
      _ = _ := by rw [hmarg]
  have hpoint := fun z => shell_pointwise_comparison D q hp2 hp3 z
  calc
    _ = ∫ z, f z ∂P := rfl
    _ ≤ ∫ z, 8*(g z+t z) ∂P := by
      apply integral_mono hρpow ((hgi.add hti).const_mul 8)
      intro z
      exact hpoint z
    _ = 8*((∫ z, g z ∂P)+(∫ z, t z ∂P)) := by
      rw [integral_const_mul, integral_add hgi hti]
    _ = _ := by rw [hmapg]; rfl

public theorem ShellComparison : SKSharp.Shell.ShellComparisonStatement := by
  unfold SKSharp.Shell.ShellComparisonStatement SKSharp.Shell.Step
  intro _s _j
  refine Filter.Eventually.of_forall ?_
  intro _k
  refine Filter.Eventually.of_forall ?_
  intro _n x _ _ hb
  dsimp [SKSharp.Shell.comparison]
  rcases hb with ⟨htrial, htemp, hbeta, hpos, hrad, hscale, htime, hcover, hmass,
    hrange, hendpt, hsmall⟩
  let hρ : 0 < x.D.ρ := htrial.2.2.1
  let : IsFiniteMeasure (freeMeasure x.D) :=
    parisiFreeMeasure_finite x.D.profile.val x.D.s
  let : IsFiniteMeasure (SKSharp.Shell.ν x) := isFiniteMeasure_of_le (freeMeasure x.D)
    (Measure.restrict_le_self)
  have hrMoment (p : ℝ) (hp : p ∈ insert (97/32:ℝ) SKSharp.Shell.low) :
      Integrable (x.rMoment p) (SKSharp.Shell.ν x) := by
    have hpCases : p = 97/32 ∨ p = 194/65 ∨ p = 8/3 := by
      simpa [SKSharp.Shell.low] using hp
    have hp0 : 0 ≤ p := by rcases hpCases with rfl | rfl | rfl <;> norm_num
    refine Integrable.of_bound (shell_rpow_measurable x.D hρ hp0).aestronglyMeasurable
      ((2:ℝ)^p) (.of_forall fun q => ?_)
    change ‖∫ z, |centeredOverlap x.D q z|^p ∂replicaLaw x.D q‖ ≤ (2:ℝ)^p
    exact shell_rpow_bound x.D q hp0
  have hpredictor (p : ℝ) (hp : p ∈ SKSharp.Shell.low) :
      Integrable (SKSharp.Shell.predictor x p) (SKSharp.Shell.ν x) := by
    have hpCases : p = 194/65 ∨ p = 8/3 := by simpa [SKSharp.Shell.low] using hp
    have hp0 : 0 ≤ p := by rcases hpCases with rfl | rfl <;> norm_num
    exact predictor_rpow_integrable x.D p hp0 (SKSharp.Shell.ν x)
  refine ⟨?_, ?_⟩
  · intro p hp
    exact hrMoment p hp
  · intro p hp
    have hpCases : p = 194/65 ∨ p = 8/3 := by simpa [SKSharp.Shell.low] using hp
    have hp2 : 2 ≤ p := by rcases hpCases with rfl | rfl <;> norm_num
    have hp3 : p ≤ 3 := by rcases hpCases with rfl | rfl <;> norm_num
    refine ⟨hpredictor p hp, ?_⟩
    intro q
    exact shell_pointwise_integral_comparison x.D hρ q (by positivity) hp2 hp3

end SKSharp.Short.Proofs
