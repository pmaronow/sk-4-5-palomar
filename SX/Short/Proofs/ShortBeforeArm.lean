module
public import SX.Short.Statements.Mixed
import ShortMixedAnchorForkRead
import ShortMixedJointFork
import ShortMixedScalarTie
import PlacementCombPrune
import PlacementInnerPrice
import HeatCubicSlotCharge
import UNearMaskReceipts

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine
open Thermal UpperFlank
open scoped Classical Topology ENNReal InnerProductSpace NNReal

noncomputable section

set_option maxHeartbeats 750000
set_option maxRecDepth 2000

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law
  infer_instance

private theorem beforeEnergy_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p z : Level) :
    exteriorResidualEnergy D z p =
      ∫ ω, Path.read D z (fun u => (Path.partner D p u)^2) ω ∂Path.law D := by
  have h : Integrable (fun u => (Path.partner D p u)^2) (Path.branchLaw D z) := by
    refine Integrable.of_bound ((Energy.partner_measurable D p hN ht).pow_const 2).aestronglyMeasurable
      4 (.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D p u) 2).trans_eq (by norm_num)
  exact Measure.integral_compProd h

private theorem beforeEnergy_read_bounds (D : Trial) (p z : Level) (ω : Path.Point D) :
    Path.read D z (fun u => (Path.partner D p u)^2) ω ∈ Icc (0:ℝ) 4 := by
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  have h (σ : Configuration D.N) : (Path.partner D p (ω,σ))^2 ≤ 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D p (ω,σ)) 2).trans_eq (by norm_num)
  exact (integral_mono (μ := Path.draw D z ω) Integrable.of_finite (integrable_const (4:ℝ)) h).trans_eq (by simp)

private theorem beforeEnergy_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) :
    Measurable (fun z => exteriorResidualEnergy D z p) := by
  simp_rw [beforeEnergy_read D hN ht p]
  exact (Path.read_joint (D := D) (t := id) measurable_id
    (F := fun _ u => (Path.partner D p u)^2) (fun σ =>
      ((Energy.partner_measurable D p hN ht).pow_const 2).comp
        (measurable_snd.prodMk measurable_const))).stronglyMeasurable.integral_prod_right.measurable

private theorem beforeEnergy_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z p : Level) :
    exteriorResidualEnergy D z p ≤ 4 := by
  rw [beforeEnergy_read D hN ht p z]
  exact (integral_mono_of_nonneg (.of_forall fun ω => (beforeEnergy_read_bounds D p z ω).1)
    (integrable_const (4:ℝ)) (.of_forall fun ω => (beforeEnergy_read_bounds D p z ω).2)).trans_eq (by simp)

private def beforeCost (D : Trial) (p : Level) : Level → ℝ :=
  (Iio p).indicator (fun z => Real.sqrt (exteriorResidualEnergy D z p))

private theorem beforeCost_regular (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) :
    Measurable (beforeCost D p) ∧ ∀ z, ‖beforeCost D p z‖ ≤ 2 := by
  refine ⟨((beforeEnergy_measurable D hN ht p).sqrt).indicator measurableSet_Iio, fun z => ?_⟩
  by_cases hz : z ∈ Iio p
  · rw [beforeCost, indicator_of_mem hz, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (beforeEnergy_le D hN ht z p)).trans_eq (by norm_num)
  · simp [beforeCost, indicator_of_notMem hz]

private theorem forecast_draw (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level)
    (σ : Configuration D.N) :
    (fun ω => ∫ τ, overlap D.N τ σ ∂Path.draw D p ω) =ᵐ[Path.law D]
      fun ω => ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ := by
  let c := innerSL ℝ (Path.unitSpin D σ)
  have hi : Integrable (Path.spin D) (Path.law D) :=
    Integrable.of_bound (Energy.spin_measurable D).aestronglyMeasurable 1
      (.of_forall fun ω => (Path.spinNorm D ω).le)
  have he : (fun ω : Path.Point D => overlap D.N ω.2 σ) = c ∘ Path.spin D := by
    funext ω
    change overlap D.N ω.2 σ = ⟪Path.unitSpin D σ,Path.unitSpin D ω.2⟫_ℝ
    rw [real_inner_comm,Path.spin_overlap]
  refine (Path.draw_cond hN ht p (fun τ => overlap D.N τ σ)).trans ?_
  rw [he]
  exact (c.comp_condExp_comm (m := Path.past D p) hi).symm.trans
    ((Energy.spin_condExp D hN ht p).fun_comp c)

private def physicalForecast (D : Trial) (p : Level) (ω : Path.Point D) (σ : Configuration D.N) : ℝ :=
  ∫ τ, overlap D.N τ σ ∂Path.draw D p ω

private theorem exteriorRedraw (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {z p : Level} (hz : z ≤ p) :
    (∫ ω, ∫ σ, ∫ τ, (overlap D.N τ σ - physicalForecast D p ω σ)^2
        ∂Path.draw D p ω ∂Path.draw D z ω ∂Path.law D) = exteriorResidualEnergy D z p := by
  let F : Path.Branch D → ℝ := fun u => Path.read D z (fun w =>
    (overlap D.N u.2 w.2 - ⟪Path.unitSpin D w.2, Path.x D p w.1⟫_ℝ)^2) u.1
  have hF (τ : Configuration D.N) : StronglyMeasurable[Path.past D p] (fun ω => F (ω, τ)) := by
    refine Path.read_known hN ht hz (F := fun w =>
      (overlap D.N τ w.2 - ⟪Path.unitSpin D w.2, Path.x D p w.1⟫_ℝ)^2) ?_
    intro σ
    let _ : MeasurableSpace (Path.Point D) := Path.past D p
    change Measurable (fun ω : Path.Point D =>
      (overlap D.N τ σ - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ)^2)
    exact ((measurable_const (a := overlap D.N τ σ)).sub
      ((measurable_const (a := Path.unitSpin D σ)).inner (𝕜 := ℝ) (Energy.x_past D hN ht p))).pow_const 2
  have hB (τ : Configuration D.N) : MemLp (fun ω => F (ω, τ)) ⊤ (Path.law D) := by
    refine MemLp.of_bound ((hF τ).mono (Path.pastLe hN ht p)).aestronglyMeasurable 4 (.of_forall fun ω => ?_)
    have h (σ : Configuration D.N) : ‖(overlap D.N τ σ - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ)^2‖ ≤ 4 := by
      have hl := abs_vectorOverlap_le_one D.positiveSize τ σ
      have hr : |⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ| ≤ 1 :=
        (abs_real_inner_le_norm (Path.unitSpin D σ) (Path.x D p ω)).trans
        (by rw [Path.unitSpin_norm, one_mul]; exact Path.meanNorm D p ω)
      have hs : |overlap D.N τ σ - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ| ≤ 2 :=
        (abs_sub _ _).trans (by linarith only [hl,hr])
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq (by norm_num)
    simpa only [F,Path.read,probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := Path.draw D z ω) (.of_forall h))
  calc
    _ = ∫ ω, Path.read D p F ω ∂Path.law D := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (forecast_draw D hN ht p)] with ω hw
      simp only [physicalForecast, hw, F, Path.read]
      exact integral_integral_swap Integrable.of_finite
    _ = ∫ ω, F (ω, ω.2) ∂Path.law D :=
      (integral_congr_ae (Path.redraw hN ht hF hB)).trans (integral_condExp (Path.pastLe hN ht p))
    _ = _ := by
      rw [beforeEnergy_read D hN ht p z]
      apply integral_congr_ae
      exact .of_forall fun ω => by
        change (∫ σ, (overlap D.N ω.2 σ - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ)^2
          ∂Path.draw D z ω) = ∫ σ, (Path.partner D p (ω, σ))^2 ∂Path.draw D z ω
        simp only [Path.partner, Path.residual, inner_sub_right, ← Path.spin_overlap]
        congr 1
        funext σ
        exact congrArg (fun a : ℝ => (a - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ)^2)
          (real_inner_comm _ _)

private abbrev Brownian (D : Trial) := AnisotropicDisorderBrownianSample D.N

private abbrev nativePath (D : Trial) (ht : 0 < D.ρ) :=
  anisotropicMeasureSampleLaw (trialCompleted D ht) D.profile.val D.s

private abbrev nativeDraw (D : Trial) (ht : 0 < D.ρ) (p : Level) (ω : Brownian D) :=
  nativeTerminal D ht p (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω)

private def forecast (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (ω : Brownian D) (σ : Configuration D.N) : ℝ :=
  ∫ τ, overlap D.N τ σ ∂nativeDraw D ht p ω

private theorem forecast_measurable (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    Measurable (fun u : Brownian D × Configuration D.N => forecast D ht p u.1 u.2) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact ((measurable_of_finite (fun τ => overlap D.N τ σ)).stronglyMeasurable.integral_kernel
    (κ := nativeTerminal D ht p)).measurable.comp (measurable_anisotropicNativeObservation _ _ p)

private theorem forecast_bound (D : Trial) (ht : 0 < D.ρ) (p : Level) (ω : Brownian D)
    (σ : Configuration D.N) : ‖forecast D ht p ω σ‖ ≤ 1 := by
  simpa only [forecast, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := nativeDraw D ht p ω) (.of_forall fun τ =>
      (Real.norm_eq_abs _).trans_le (abs_vectorOverlap_le_one D.positiveSize τ σ)))

private abbrev rawDraw (D : Trial) (p : Level) : Kernel (Sample D) (Configuration D.N) :=
  (stateDraw D p).comap (fun ω => vectorTrialObservation D p ω.1)
    ((vectorTrialObservation_measurable D p).comp measurable_fst)

private theorem nativeDraw_eq (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    ∀ᵐ ω ∂trialNativeLaw D ht,
      nativeDraw D ht p ω.1 = rawDraw D p (standardSKMarkedCompression ω) := by
  filter_upwards [nativeTerminal_eq_state_ae D ht p] with ω hw
  rw [show nativeDraw D ht p ω.1 = nativeTerminal D ht p (trialState D ht p ω) from rfl,
    hw, trialCompletedState_path]
  rfl

private theorem integral_compressed (D : Trial) (ht : 0 < D.ρ) (F : Brownian D → ℝ)
    (H : Sample D → ℝ) (hF : Measurable F) (hH : Measurable H)
    (he : ∀ᵐ ω ∂trialNativeLaw D ht, F ω.1 = H (standardSKMarkedCompression ω)) :
    (∫ ω, F ω ∂nativePath D ht) = ∫ ω, H ω ∂Path.law D := by
  rw [show nativePath D ht = (trialNativeLaw D ht).map Prod.fst from
    (measurePreserving_anisotropicMeasureSpinPathLaw_fst (trialCompleted D ht) D.profile.val D.s).map_eq.symm,
    integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
    Energy.integral_measure_completion (physicalLaw D) H hH, ← trialNativeLaw_compression D ht,
    integral_map measurable_standardSKMarkedCompression.aemeasurable hH.aestronglyMeasurable]
  exact integral_congr_ae he

private theorem cutExteriorSq {X : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (S : Spine X) (p : Level) (P : CompactForest X) (hS : S.sideOrdered) (hP : P.forward p)
    (k l : X) (hk : (forestShapeLabels (forestShapeOf P).1).count k = 1)
    (hl : S.labels.count l = 1) (hz : exteriorDeparture 0 S l ≤ p) :
    (∫ w : Spine.ForkSample D.N S P,
      (overlap D.N (readForkChild P w.2.2 k) (S.readSide w.2.1 l) -
        forecast D ht p w.1 (S.readSide w.2.1 l))^2
      ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P) =
      exteriorResidualEnergy D (exteriorDeparture 0 S l) p := by
  let z := exteriorDeparture 0 S l
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ := S.trialSideKernel_markov D
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  let M := trialCompleted D ht
  let μ := D.profile.val
  let E (σ τ : Configuration D.N) (a : ℝ) := (overlap D.N τ σ - a)^2
  let f (w : Spine.ForkSample D.N S P) :=
    E (S.readSide w.2.1 l) (readForkChild P w.2.2 k) (forecast D ht p w.1 (S.readSide w.2.1 l))
  have hf : Measurable f :=
    (((measurable_of_finite (fun v : SideOutcome D.N S × ForkOutcome D.N P =>
      overlap D.N (readForkChild P v.2 k) (S.readSide v.1 l))).comp measurable_snd).sub
      ((forecast_measurable D ht p).comp (measurable_fst.prodMk
        ((measurable_of_finite (fun v : SideOutcome D.N S => S.readSide v l)).comp measurable_snd.fst)))).pow_const 2
  have hb (w : Spine.ForkSample D.N S P) : ‖f w‖ ≤ 4 := by
    have h₁ := abs_vectorOverlap_le_one D.positiveSize (readForkChild P w.2.2 k) (S.readSide w.2.1 l)
    have h₂ := forecast_bound D ht p w.1 (S.readSide w.2.1 l)
    rw [Real.norm_eq_abs] at h₂
    have h : |overlap D.N (readForkChild P w.2.2 k) (S.readSide w.2.1 l) -
        forecast D ht p w.1 (S.readSide w.2.1 l)| ≤ 1+1 :=
      (abs_sub _ _).trans (add_le_add h₁ h₂)
    dsimp only [f,E]
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)
  let A (ω : Brownian D) := ∫ v, ∫ τ, E (S.readSide v l) τ (forecast D ht p ω (S.readSide v l))
    ∂nativeDraw D ht p ω ∂S.sideKernel M μ ω
  let B (ω : Sample D) := ∫ v, ∫ τ, E (S.readSide v l) τ
    (∫ ξ, overlap D.N ξ (S.readSide v l) ∂rawDraw D p ω)
    ∂rawDraw D p ω ∂S.trialSideKernel D ω
  have hMeas {Ω : Type} [MeasurableSpace Ω] (K : Kernel Ω (Configuration D.N)) [IsSFiniteKernel K]
      (J : Kernel Ω (SideOutcome D.N S)) [IsSFiniteKernel J] :
      Measurable (fun ω => ∫ v, ∫ τ, E (S.readSide v l) τ
        (∫ ξ, overlap D.N ξ (S.readSide v l) ∂K ω) ∂K ω ∂J ω) := by
    let g (v : SideOutcome D.N S) (ωτ : Ω × Configuration D.N) :=
      E (S.readSide v l) ωτ.2 (∫ ξ, overlap D.N ξ (S.readSide v l) ∂K ωτ.1)
    have hg (v : SideOutcome D.N S) : Measurable (g v) := by
      apply measurable_from_prod_countable_left
      intro τ
      exact ((measurable_const (a := overlap D.N τ (S.readSide v l))).sub ((measurable_of_finite (fun ξ => overlap D.N ξ (S.readSide v l))).stronglyMeasurable.integral_kernel
        (κ := K)).measurable).pow_const 2
    let G (u : Ω × SideOutcome D.N S) := ∫ τ, g u.2 (u.1, τ) ∂K u.1
    have hG : Measurable G := measurable_from_prod_countable_left fun v =>
      ((hg v).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
    exact (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := J)).measurable
  let K := (nativeTerminal D ht p).comap (anisotropicNativeObservation M μ p)
    (measurable_anisotropicNativeObservation M μ p)
  let _ : IsMarkovKernel (rawDraw D p) := by
    constructor
    intro ω
    exact inferInstanceAs (IsProbabilityMeasure (Path.draw D p (show Path.Point D from ω)))
  have hA : Measurable A := by simpa only [A,forecast,K,Kernel.comap_apply] using hMeas K (S.sideKernel M μ)
  have hB : Measurable B := hMeas (rawDraw D p) (S.trialSideKernel D)
  change (∫ w, f w ∂S.forkLaw M μ D.s p P) = _
  calc
    _ = ∫ ω, A ω ∂nativePath D ht := by
      rw [S.forkLaw_integral M μ D.s p P f hf hb]
      apply integral_congr_ae (.of_forall fun ω => ?_)
      apply integral_congr_ae (.of_forall fun v => ?_)
      let r := forestReadName (Configuration D.N) (forestShapeOf P).1 k
      let g := fun τ => E (S.readSide v l) τ (forecast D ht p ω (S.readSide v l))
      change (∫ u, g (r u) ∂forestKernel M μ p (forestShapeOf P).1 (forestShapeOf P).2
        (anisotropicNativeObservation M μ p ω)) = _
      rw [← integral_map (measurable_of_finite r).aemeasurable (measurable_of_finite g).aestronglyMeasurable,
        ← Kernel.map_apply _ (measurable_of_finite r), forestKernel_readName M μ p _ _ hP k hk]
    _ = ∫ ω, B ω ∂Path.law D := by
      apply integral_compressed D ht A B hA hB
      filter_upwards [nativeDraw_eq D ht p] with ω hw
      simp only [A,B,← Spine.trialSideKernel_completed D ht S hS ω, ← hw, forecast, M, μ]
    _ = _ := by
      rw [← exteriorRedraw D hN ht hz]
      apply integral_congr_ae
      filter_upwards [trialSideKernel_map_exterior D ht S hS 0 l hl] with ω hw
      let g := fun σ => ∫ τ, E σ τ (physicalForecast D p ω σ) ∂Path.draw D p ω
      change (∫ v, g (S.readSide v l) ∂S.trialSideKernel D ω) = ∫ σ, g σ ∂Path.draw D z ω
      rw [← hw]
      exact (integral_map (measurable_of_finite (fun v : SideOutcome D.N S => S.readSide v l)).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm

private theorem abs_overlap_swap (D : Trial) (σ τ : Configuration D.N) :
    overlap D.N σ τ = overlap D.N τ σ := by
  rw [← Path.spin_overlap, ← Path.spin_overlap, real_inner_comm]

private theorem finiteBound {X : Type} [Finite X] (H : X → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖H x‖ ≤ C := by
  let _ := Fintype.ofFinite X
  exact ⟨∑ x, ‖H x‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _),
    fun x => Finset.single_le_sum (fun y _ => norm_nonneg (H y)) (Finset.mem_univ x)⟩

private def cutRead {X : Type} (D : Trial) (S : Spine X) (p : Level) (P : CompactForest X)
    (w : Spine.ForkSample D.N S P) : X → Configuration D.N :=
  readName (S.continuationShape (.fork p P)) (S.readFork p P w)

private theorem cutRead_side {X : Type} (D : Trial) (S : Spine X) (p : Level) (P : CompactForest X)
    (w : Spine.ForkSample D.N S P) (x : X) (hx : x ∈ S.labels)
    (hc : (S.plug (.fork p P)).labels.count x = 1) :
    cutRead D S p P w x = S.readSide w.2.1 x := by
  have h := S.readFork_side p P {x} x (Finset.mem_singleton_self x) hx hc w
  rw [read_mem _ (Finset.mem_singleton_self x)] at h
  exact h

private theorem cutRead_active {X : Type} (D : Trial) (S : Spine X) (p : Level) (P : CompactForest X)
    (w : Spine.ForkSample D.N S P) (x : X) (hx : x ∈ forestLabels P)
    (hc : (S.plug (.fork p P)).labels.count x = 1) :
    cutRead D S p P w x = readForkChild P w.2.2 x := by
  have h := S.readFork_active p P {x} x (Finset.mem_singleton_self x) hx hc w
  rw [read_mem _ (Finset.mem_singleton_self x)] at h
  exact h

private theorem cutRead_count_active {X : Type} (S : Spine X) (p : Level) (P : CompactForest X)
    {x : X} (hx : x ∈ forestLabels P) (hc : (S.plug (.fork p P)).labels.count x = 1) :
    (forestShapeLabels (forestShapeOf P).1).count x = 1 := by
  rw [Spine.plug_labels, CompactTree.labels, Multiset.count_add] at hc
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
  have := Multiset.count_pos.mpr hx
  omega

private theorem cutRead_count_side {X : Type} (S : Spine X) (p : Level) (P : CompactForest X)
    {x : X} (hx : x ∈ S.labels) (hc : (S.plug (.fork p P)).labels.count x = 1) : S.labels.count x = 1 := by
  rw [Spine.plug_labels, Multiset.count_add] at hc
  have := Multiset.count_pos.mpr hx
  omega

private def cutEnergy {X : Type} (D : Trial) (p : Level) (S : Spine X)
    (H : SideOutcome D.N S → ℝ) : ℝ :=
  ∫ ω, (∫ side, (H side)^2 ∂S.trialSideKernel D ω) * Energy.drawThermal D p ω ∂Path.law D

private theorem cut_earlier_active {X : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (S : Spine X) (p z : Level) (P : CompactForest X) (hS : S.sideOrdered) (hP : P.forward p)
    (u v k l : X) (hs : SKSharp.Scalar.separatedAtFork u v P)
    (hu : (forestShapeLabels (forestShapeOf P).1).count u = 1)
    (hv : (forestShapeLabels (forestShapeOf P).1).count v = 1)
    (hk : (forestShapeLabels (forestShapeOf P).1).count k = 1)
    (hl : S.labels.count l = 1) (hz : exteriorDeparture 0 S l = z) (hzp : z ≤ p)
    (H : SideOutcome D.N S → ℝ) :
    let Q := S.forkLaw (trialCompleted D ht) D.profile.val D.s p P
    |∫ w : Spine.ForkSample D.N S P, (H w.2.1*forkResidual D ht p P u v (w.1,w.2.2)) *
      centeredDrawOverlap D z (readForkChild P w.2.2 k,S.readSide w.2.1 l) ∂Q| ≤
      Real.sqrt (cutEnergy D p S H)*Real.sqrt (exteriorResidualEnergy D z p) := by
  intro Q
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p P
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  obtain ⟨C,hC,hH⟩ := finiteBound H
  let A (w : Spine.ForkSample D.N S P) := H w.2.1*forkResidual D ht p P u v (w.1,w.2.2)
  let B (w : Spine.ForkSample D.N S P) := centeredDrawOverlap D z (readForkChild P w.2.2 k,S.readSide w.2.1 l)
  let N (w : Brownian D × SideOutcome D.N S) := forecast D ht p w.1 (S.readSide w.2 l) - expectedSelfOverlap D z
  let N' (w : Spine.ForkSample D.N S P) := N (w.1,w.2.1)
  let F := fun w => B w - N' w
  have hAm : Measurable A := ((measurable_of_finite H).comp measurable_snd.fst).mul
    ((forkResidual_measurable D ht p P u v).comp (measurable_fst.prodMk measurable_snd.snd))
  have hAb (w : Spine.ForkSample D.N S P) : ‖A w‖ ≤ C*4 :=
    (norm_mul _ _).trans_le (mul_le_mul (hH _) (forkResidual_bound D ht p P u v _) (norm_nonneg _) hC)
  have hBm : Measurable B :=
    (measurable_of_finite (fun w : SideOutcome D.N S × ForkOutcome D.N P =>
      centeredDrawOverlap D z (readForkChild P w.2 k,S.readSide w.1 l))).comp measurable_snd
  have hBb (w : Spine.ForkSample D.N S P) : ‖B w‖ ≤ 2 := centeredDrawOverlap_bound D z _
  have hNm : Measurable N := ((forecast_measurable D ht p).comp
    (measurable_fst.prodMk ((measurable_of_finite (fun w : SideOutcome D.N S => S.readSide w l)).comp measurable_snd))).sub_const _
  have hNb (w : Brownian D × SideOutcome D.N S) : ‖N w‖ ≤ 2 := by
    have h := (Path.mean01 D z)
    exact (norm_sub_le _ _).trans ((add_le_add (forecast_bound D ht p w.1 _)
      ((Real.norm_of_nonneg h.1).trans_le h.2)).trans_eq (by norm_num))
  have hN'm : Measurable N' := hNm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hZero : (∫ w, A w * N' w ∂Q) = 0 := by
    let W (w : Brownian D × SideOutcome D.N S) := H w.2*N w
    have hW : Measurable W := ((measurable_of_finite H).comp measurable_snd).mul hNm
    have hWb (w : Brownian D × SideOutcome D.N S) : ‖W w‖ ≤ C*2 :=
      (norm_mul _ _).trans_le (mul_le_mul (hH _) (hNb _) (norm_nonneg _) hC)
    have h := S.forkResidual_known_integral_zero D ht p P hP u v hs hu hv W hW hWb
    rw [← h]
    apply integral_congr_ae (.of_forall fun w => ?_)
    dsimp only [A,N',W]
    ring
  have hI : Integrable (fun w => A w * B w) Q :=
    Integrable.of_bound (hAm.mul hBm).aestronglyMeasurable (C*4*2)
      (.of_forall fun w => (norm_mul _ _).trans_le (mul_le_mul (hAb _) (hBb _) (norm_nonneg _) (by positivity)))
  have hJ : Integrable (fun w => A w * N' w) Q :=
    Integrable.of_bound (hAm.mul hN'm).aestronglyMeasurable (C*4*2)
      (.of_forall fun w => (norm_mul _ _).trans_le (mul_le_mul (hAb _) (hNb _) (norm_nonneg _) (by positivity)))
  have hsub : (∫ w, A w * B w ∂Q) = ∫ w, A w * F w ∂Q := by
    simp only [F,mul_sub,integral_sub hI hJ,hZero,sub_zero]
  have hF : MemLp F ⊤ Q := MemLp.of_bound (hBm.sub hN'm).aestronglyMeasurable 4
    (.of_forall fun w => (norm_sub_le _ _).trans ((add_le_add (hBb w) (hNb _)).trans_eq (by norm_num)))
  have hSq : (∫ w, (F w)^2 ∂Q) = exteriorResidualEnergy D z p := by
    rw [← hz]
    refine (integral_congr_ae (.of_forall fun w => ?_)).trans (cutExteriorSq D hN ht S p P hS hP k l hk hl (hz.trans_le hzp))
    dsimp only [F,B,N',N,centeredDrawOverlap]
    ring
  change |∫ w, A w * B w ∂Q| ≤ _
  rw [hsub, ← hSq]
  exact S.forkResidual_abs_product D ht hS p P hP u v hs hu hv H F (hF.mono_exponent le_top)

private theorem cut_earlier_side {X : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine X) (p z : Level) (P : CompactForest X) (hP : P.forward p)
    (u v k l : X) (hs : SKSharp.Scalar.separatedAtFork u v P)
    (hu : (forestShapeLabels (forestShapeOf P).1).count u = 1)
    (hv : (forestShapeLabels (forestShapeOf P).1).count v = 1) (H : SideOutcome D.N S → ℝ) :
    ∫ w : Spine.ForkSample D.N S P, (H w.2.1*forkResidual D ht p P u v (w.1,w.2.2)) *
      centeredDrawOverlap D z (S.readSide w.2.1 k,S.readSide w.2.1 l)
      ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P = 0 := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let W (w : SideOutcome D.N S) := H w * centeredDrawOverlap D z (S.readSide w k,S.readSide w l)
  obtain ⟨C,_,hC⟩ := finiteBound W
  have h := S.forkResidual_known_integral_zero D ht p P hP u v hs hu hv
    (fun w : Brownian D × SideOutcome D.N S => W w.2) ((measurable_of_finite W).comp measurable_snd)
    (fun w => hC w.2)
  rw [← h]
  apply integral_congr_ae (.of_forall fun w => ?_)
  dsimp only [W]
  ring

private theorem eval_cut {X : Type} (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (p : Level)
    (P : CompactForest X) (hS : S.ordered 0) (hp : S.cut 0 ≤ p)
    (hn : (S.plug (.fork p P)).labels.Nodup) (F : (X → Configuration D.N) → ℝ) :
    (S.plug (.fork p P)).namedEval (trialCompleted D ht) D.profile.val D.s F =
      ∫ w, F (cutRead D S p P w) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  let T := S.plug (.fork p P)
  let M : Finset X := ⟨T.labels,hn⟩
  have h₁ : shapeLabels (shapeOf T).1 = M.val := by
    rw [← labels_realize _ (shapeOf T).2, CompactShape.realize_shapeOf]
  have h₂ : shapeLabels (S.continuationShape (.fork p P)) = M.val := S.continuationShape_labels _
  have h := S.namedFork_integral (trialCompleted D ht) D.profile.val D.s hS hp P M
    (fun a => F (Rearranged.extend a)) (fun x hx => Multiset.count_eq_one_of_mem hn hx)
  change (∫ z, F (Rearranged.extend (readNames M (shapeOf T).1 z)) ∂spinLaw
    (trialCompleted D ht) D.profile.val D.s (shapeOf T).1 (shapeOf T).2) = _ at h
  simpa only [CompactTree.namedEval, cutRead, Rearranged.complete_read h₁, Rearranged.complete_read h₂] using h

private theorem cut_diff {O : Type} (D : Trial) (ht : 0 < D.ρ) (S : Spine (Name O)) (p : Level)
    (P : CompactForest (Name O)) (G : (O → Configuration D.N) → ℝ) (R : Finset O) (M : Finset (Name O))
    (a : O) (i : ℕ) (u v : Name O)
    (hG : ∀ f g, (∀ x ∈ R, f x = g x) → G f = G g)
    (hR : ∀ x ∈ R, Sum.inl x ∈ S.labels) (hRM : ∀ x ∈ R, Sum.inl x ∈ M)
    (hi : ∀ e, mark i e ∈ M)
    (ha : Sum.inl a ∈ forestLabels P) (hu : u ∈ forestLabels P) (hv : v ∈ forestLabels P)
    (hT : (S.plug (.fork p P)).forward 0)
    (hn : (S.plug (.fork p P)).labels.Nodup) (hM : ∀ x ∈ M, x ∈ (S.plug (.fork p P)).labels) :
    let T := S.plug (.fork p P)
    let H := fun s : SideOutcome D.N S => G (fun x => S.readSide s (.inl x))
    let Φ := fun w : Name O → Configuration D.N => G (old w) * markedFluctuation D i T w
    T.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun w => Φ w * centeredDrawOverlap D p (w u,w v)) - mixedProjectedMoment D ht G p a i M T =
      ∫ w : Spine.ForkSample D.N S P, (H w.2.1*forkResidual D ht p P u v (w.1,w.2.2)) *
        markedFluctuation D i T (cutRead D S p P w)
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  intro T H Φ
  let B := trialCompleted D ht
  let μ := D.profile.val
  let Q := S.forkLaw B μ D.s p P
  let _ := S.forkLaw_probability B μ D.s p P
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p P))
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let k := fun w : Spine.ForkSample D.N S P => cutRead D S p P w
  let I := fun w : Spine.ForkSample D.N S P => S.readFork (n := D.N) p P w
  let b := fun w : Spine.ForkSample D.N S P => anchorPredictor D ht p w.1
  let c := fun w : Spine.ForkSample D.N S P => forkPairTest D p (forestShapeOf P).1 u v w.2.2
  have hc (x : Name O) (hx : x ∈ T.labels) : @Multiset.count (Name O) (Classical.decEq _) x T.labels = 1 :=
    @Multiset.count_eq_one_of_mem (Name O) (Classical.decEq _) _ _ hn hx
  have huv (x : Name O) (hx : x ∈ forestLabels P) : x ∈ T.labels := by
    rw [show T = S.plug (.fork p P) from rfl, Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inr hx)
  have heG (w : Spine.ForkSample D.N S P) : G (old (k w)) = H w.2.1 := by
    apply hG
    intro x hx
    exact cutRead_side D S p P w (.inl x) (hR x hx) (hc _ (hM _ (hRM x hx)))
  have heP (w : Spine.ForkSample D.N S P) :
      centeredDrawOverlap D p (k w u,k w v) = c w := by
    rw [show k w u = readForkChild P w.2.2 u from cutRead_active D S p P w u hu (hc _ (huv u hu)),
      show k w v = readForkChild P w.2.2 v from cutRead_active D S p P w v hv (hc _ (huv v hv))]
    rfl
  have heΦ (w : Spine.ForkSample D.N S P) :
      mixedProjectedTest D G i M T (readNames M (S.continuationShape (.fork p P)) (I w)) = Φ (k w) := by
    let A := readNames M (S.continuationShape (.fork p P)) (I w)
    change G (old (readAssignment A)) * markedFluctuation D i T (readAssignment A) = Φ (k w)
    have e : G (old (readAssignment A)) = G (old (k w)) := hG _ _ (fun x hx => read_mem A (hRM x hx))
    unfold Φ
    rw [e]
    unfold markedFluctuation atPair
    rw [read_mem A (hi false), read_mem A (hi true)]
    rfl
  have hProj : mixedProjectedMoment D ht G p a i M T = ∫ w, Φ (k w) * b w ∂Q := by
    have hB : Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] (anchorPredictor D ht p) :=
      (nativePairRead_measurable D ht p _).comp (adapted_anisotropicNativeObservation B μ p)
    unfold mixedProjectedMoment
    rw [clippedAnchorNamed_eq B μ D.s _ T hT M _ _ hn (huv _ ha)]
    change (S.plug (.fork p P)).anchoredNamed B μ D.s (.inl a) M
      (mixedProjectedTest D G i M T) (anchorPredictor D ht p) = _
    rw [CompactTree.anchoredNamed_at_fork B μ D.s S p P _ ha hT hn M _ (fun x hx => hc x (hM x hx))
      _ hB (anchorPredictor_bound D ht p)]
    exact integral_congr_ae (.of_forall fun w => by
      change b w * mixedProjectedTest D G i M T (readNames M (S.continuationShape (.fork p P)) (I w)) = Φ (k w) * b w
      rw [heΦ w,mul_comm])
  have hf : Measurable (fun w => Φ (k w)) :=
    (measurable_of_finite (fun σ : Outcome (Configuration D.N) (S.continuationShape (.fork p P)) =>
      Φ (readName (S.continuationShape (.fork p P)) σ))).comp (S.readFork_measurable p P)
  obtain ⟨C,hC,hΦ⟩ := finiteBound (fun σ : Outcome (Configuration D.N) (S.continuationShape (.fork p P)) =>
    Φ (readName (S.continuationShape (.fork p P)) σ))
  have hb : Integrable (fun w => Φ (k w)*b w) Q :=
    Integrable.of_bound (hf.mul ((anchorPredictor_measurable D ht p).comp measurable_fst)).aestronglyMeasurable
      (C*2) (.of_forall fun w => (norm_mul _ _).trans_le
        (mul_le_mul (hΦ (I w)) (anchorPredictor_bound D ht p w.1) (norm_nonneg _) hC))
  have hc' : Integrable (fun w => Φ (k w)*c w) Q :=
    Integrable.of_bound (hf.mul ((measurable_of_finite (forkPairTest D p _ u v)).comp measurable_snd.snd)).aestronglyMeasurable
      (C*2) (.of_forall fun w => (norm_mul _ _).trans_le
        (mul_le_mul (hΦ (I w)) (centeredDrawOverlap_bound D p _) (norm_nonneg _) hC))
  have hOrd := (S.clockOrdered_plug 0 (.fork p P)).mp hT
  rw [eval_cut D ht S p P hOrd.1 hOrd.2.2.1 hn, hProj]
  simp_rw [show cutRead D S p P = k from rfl, heP]
  rw [← integral_sub hc' hb]
  apply integral_congr_ae (.of_forall fun w => ?_)
  change Φ (k w)*c w-Φ (k w)*b w = _
  unfold Φ
  rw [heG]
  change H w.2.1 * markedFluctuation D i T (k w) * c w -
    H w.2.1 * markedFluctuation D i T (k w) * b w =
    H w.2.1 * (c w - b w) * markedFluctuation D i T (k w)
  ring

private theorem crossing_level {X : Type} (S : Spine X) (T : CompactTree X) (a : Level)
    (k l : X) (hk : k ∈ T.labels) (hl : l ∈ S.labels) (hlT : l ∉ T.labels)
    (hN : (S.plug T).labels.Nodup) :
    (S.plug T).sharedLevel k l = exteriorDeparture a S l := by
  induction S generalizing a with
  | hole => exact (Multiset.notMem_zero l hl).elim
  | fork p L S R ih =>
    have hN' := hN
    simp only [Spine.plug, CompactTree.labels, Spine.append_labels, forestLabels, Multiset.nodup_add] at hN'
    have hkU : k ∈ (S.plug T).labels := S.mem_plug T hk
    have hkL : k ∉ forestLabels L := fun hm =>
      Multiset.disjoint_left.mp hN'.2.2 hm (Multiset.mem_add.mpr (Or.inl hkU))
    have hkR : k ∉ forestLabels R := fun hm => Multiset.disjoint_left.mp hN'.2.1.2.2 hkU hm
    simp only [Spine.plug, sharedLevel, Rearranged.append_level, sharedLevelForest, exteriorDeparture]
    rw [Rearranged.skip _ (fun hm => hkL hm.1), Rearranged.skip _ (fun hm => hkR hm.1)]
    by_cases hlS : l ∈ S.labels
    · have hlU : l ∈ (S.plug T).labels := by rw [plug_labels]; exact Multiset.mem_add.mpr (Or.inl hlS)
      have hlL : l ∉ forestLabels L := fun hm =>
        Multiset.disjoint_left.mp hN'.2.2 hm (Multiset.mem_add.mpr (Or.inl hlU))
      have hlR : l ∉ forestLabels R := fun hm => Multiset.disjoint_left.mp hN'.2.1.2.2 hlU hm
      rw [ite_eq_left ⟨hkU,hlU⟩, ite_eq_right (not_or.mpr ⟨hlL,hlR⟩)]
      exact ih p hlS hN'.2.1.1
    · have hlU : l ∉ (S.plug T).labels := by
        rw [plug_labels, Multiset.mem_add]
        exact not_or.mpr ⟨hlS,hlT⟩
      have hlLR : l ∈ forestLabels L ∨ l ∈ forestLabels R := by
        simp only [Spine.labels,Multiset.mem_add] at hl
        tauto
      rw [ite_eq_right (fun h => hlU h.2), ite_eq_left hlLR]

private theorem cut_payoff_bound {O : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (p : Level) (P : CompactForest (Name O))
    (hT : (S.plug (.fork p P)).forward 0) (hn : (S.plug (.fork p P)).labels.Nodup)
    (H : SideOutcome D.N S → ℝ) (u v : Name O)
    (hu : u ∈ forestLabels P) (hv : v ∈ forestLabels P) (hs : SKSharp.Scalar.separatedAtFork u v P)
    (i : ℕ) (hi : ∀ e, mark i e ∈ (S.plug (.fork p P)).labels)
    (z : Level) (he : (S.plug (.fork p P)).sharedLevel (mark i false) (mark i true) = z) (hz : z < p) :
    let T := S.plug (.fork p P)
    |∫ w : Spine.ForkSample D.N S P, (H w.2.1*forkResidual D ht p P u v (w.1,w.2.2)) *
        markedFluctuation D i T (cutRead D S p P w)
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P| ≤
      Real.sqrt (cutEnergy D p S H) * Real.sqrt (exteriorResidualEnergy D z p) := by
  intro T
  let k := mark (O := O) i false
  let l := mark (O := O) i true
  have hk : k ∈ T.labels := hi false
  have hl : l ∈ T.labels := hi true
  have hcount (x : Name O) (hx : x ∈ T.labels) : @Multiset.count _ (Classical.decEq _) x T.labels = 1 :=
    @Multiset.count_eq_one_of_mem _ (Classical.decEq _) _ _ hn hx
  have hac (x : Name O) (hx : x ∈ forestLabels P) := cutRead_count_active S p P hx (hcount x
    (S.mem_plug (.fork p P) hx))
  have hsc (x : Name O) (hx : x ∈ S.labels) := cutRead_count_side S p P hx (hcount x (by
    rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (Or.inl hx)))
  have hS := (S.clockOrdered_plug 0 (.fork p P)).mp hT
  have hP : P.forward p := hS.2.2.2
  have hcases (x : Name O) (hx : x ∈ T.labels) : x ∈ S.labels ∨ x ∈ forestLabels P := by
    simpa only [T, Spine.plug_labels, Multiset.mem_add, CompactTree.labels] using hx
  by_cases hShare : T.shareLeaf k l
  · have he' (w : Spine.ForkSample D.N S P) : markedFluctuation D i T (cutRead D S p P w) = 0 :=
      ite_eq_left hShare
    simp_rw [he',mul_zero,integral_zero,abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hPay : ∀ w : Spine.ForkSample D.N S P,
      markedFluctuation D i T (cutRead D S p P w) =
        centeredDrawOverlap D z (cutRead D S p P w k, cutRead D S p P w l) := by
    intro w
    unfold markedFluctuation atPair centeredDrawOverlap
    rw [ite_eq_right hShare, he]
  simp_rw [hPay]
  by_cases hkP : k ∈ forestLabels P
  · have hlP : l ∉ forestLabels P := by
      intro hlP
      have h := S.level_in_plug (.fork p P) hn hkP hlP
      exact hz.not_ge (he ▸ h.symm ▸ sharedLevel_ge_clock k l p _ ⟨le_rfl,hP⟩)
    have hlS := (hcases l hl).resolve_right hlP
    simp_rw [fun w => cutRead_active D S p P w k hkP (hcount _ hk),
      fun w => cutRead_side D S p P w l hlS (hcount _ hl)]
    exact cut_earlier_active D hN ht S p z P hS.2.1 hP u v k l hs (hac u hu) (hac v hv)
      (hac k hkP) (hsc l hlS) ((crossing_level S (.fork p P) 0 k l hkP hlS hlP hn).symm.trans he) hz.le H
  · have hkS := (hcases k hk).resolve_right hkP
    simp_rw [fun w => cutRead_side D S p P w k hkS (hcount _ hk)]
    by_cases hlP : l ∈ forestLabels P
    · simp_rw [fun w => cutRead_active D S p P w l hlP (hcount _ hl)]
      have e (σ τ : Configuration D.N) : centeredDrawOverlap D z (σ,τ) = centeredDrawOverlap D z (τ,σ) := by
        unfold centeredDrawOverlap
        rw [abs_overlap_swap D σ τ]
      simp_rw [e (S.readSide _ k)]
      have h := (crossing_level S (.fork p P) 0 l k hlP hkS hkP hn).symm.trans
        ((CompactTree.sharedLevel_comm k l T).symm.trans he)
      exact cut_earlier_active D hN ht S p z P hS.2.1 hP u v l k hs (hac u hu) (hac v hv)
        (hac l hlP) (hsc k hkS) h hz.le H
    · have hlS := (hcases l hl).resolve_right hlP
      simp_rw [fun w => cutRead_side D S p P w l hlS (hcount _ hl)]
      rw [cut_earlier_side D ht S p z P hP u v k l hs (hac u hu) (hac v hv) H,abs_zero]
      positivity

mutual
  private theorem step_forward {X : Type} (τ : Times) (x : X) (u a : Level) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T) (h : s.draw.Allows τ)
      (hT : (T.retimeClocks τ).forward (τ a)) : (s.result.retimeClocks τ).forward (τ a) := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · trivial
      · exact ⟨h.1.le,trivial,trivial,trivial⟩
    | fork p P =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · exact ⟨hT.1, forestStep_forward τ x u p P hd h hT.2⟩
      · exact ⟨hT.1,trivial,hT.2⟩
      · exact ⟨h.1.le,⟨h.2.le,hT.2⟩,trivial,trivial⟩
  termination_by structural T

  private theorem forestStep_forward {X : Type} (τ : Times) (x : X) (u a : Level) (P : CompactForest X)
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a P) (h : s.draw.Allows τ)
      (hP : (P.retimeClocks τ).forward (τ a)) : (s.result.retimeClocks τ).forward (τ a) := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · exact ⟨step_forward τ x u a T hd h hP.1,hP.2⟩
      · exact ⟨hP.1,forestStep_forward τ x u a P hd h hP.2⟩
  termination_by structural P
end

private theorem route_forward {X : Type} (τ : Times) (a : Level) (l : List (X × Level))
    (T : CompactTree X) (R : Route X) (hR : R ∈ routes a l T) (ha : R.allowed τ)
    (hT : (T.retimeClocks τ).forward (τ a)) : (R.tree.retimeClocks τ).forward (τ a) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    exact hT
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hR
    obtain ⟨R,hRh,rfl⟩ := List.mem_map.mp hr
    exact ih s.result R hRh (fun d hd => ha d (List.mem_cons_of_mem _ hd))
      (step_forward τ x u a T hs (ha _ List.mem_cons_self) hT)

private theorem comb_plug_cons {X : Type} (B : Observations X) (p : Level) (c d : X) (U : CompactTree X) :
    (comb ((p,c,d)::B)).plug U = .fork p (.cons (twig c) (.cons (twig d) (.cons ((comb B).plug U) .nil))) := rfl

private theorem comb_retime_fixed {X : Type} (τ : Times) (B : Observations X)
    (h : ∀ p ∈ B.map Prod.fst, τ p = p) : (comb B).retimeClocks τ = comb B := by
  induction B with
  | nil => rfl
  | cons o B ih =>
    obtain ⟨p,c,d⟩ := o
    change Spine.fork (τ p) _ ((comb B).retimeClocks τ) _ = Spine.fork p _ (comb B) _
    rw [h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rfl

private theorem comb_plug_inj {X : Type} (B : Observations X) {T U : CompactTree X}
    (h : (comb B).plug T = (comb B).plug U) : T = U := by
  induction B with
  | nil => exact h
  | cons e B ih =>
    obtain ⟨p,c,d⟩ := e
    simp only [comb_plug_cons,CompactTree.fork.injEq,CompactForest.cons.injEq,true_and,and_true] at h
    exact ih h

private theorem comb_cut {X : Type} (B : Observations X) (p : Level) (S : Spine X)
    (P P₀ : CompactForest X) (hS : S.excludesClock p) (hp : p ∉ B.map Prod.fst)
    (he : S.plug (.fork p P) = (comb B).plug (.fork p P₀)) : S = comb B ∧ P = P₀ := by
  induction B generalizing S with
  | nil =>
    cases S with
    | hole => exact ⟨rfl,(CompactTree.fork.inj he).2⟩
    | fork q L S R => exact (hS.1 (CompactTree.fork.inj he).1.symm).elim
  | cons e B ih =>
    obtain ⟨q,c,d⟩ := e
    simp only [List.map_cons,List.mem_cons,not_or] at hp
    cases S with
    | hole => exact (hp.1 (CompactTree.fork.inj he).1).elim
    | fork r L S R =>
      obtain ⟨rfl,h⟩ := CompactTree.fork.inj he
      obtain ⟨U,hu,rfl⟩ := comb_tail h
      cases U with
      | nil =>
        obtain ⟨hEq,rfl⟩ := CompactForest.cons.inj hu
        obtain ⟨rfl,hP⟩ := ih S hS.2.2.1 hp.2 hEq.symm
        exact ⟨rfl,hP⟩
      | cons V U => exact (append_ne_nil _ _ _ (CompactForest.cons.inj hu).2.symm).elim

private theorem trim_cut {X : Type} (B : Observations X) (p : Level) (S : Spine X)
    (P P₀ : CompactForest X) (keep : X → Prop) (hS : S.avoidsWindow {p})
    (hP : P.windowForks {p} = 0) (hp : p ∉ B.map Prod.fst)
    (h : (S.plug (.fork p P)).trimKeep keep = some ((comb B).plug (.fork p P₀))) :
    S.trimSide keep = comb B ∧ P.trimKeep keep = P₀ := by
  obtain ⟨q,hq⟩ := exists_ne p
  let τ := Function.update id p q
  have hτ : ∀ r ∉ ({p}:Set Level), τ r = r := fun r hr => Function.update_of_ne (show r ≠ p from hr) _ _
  have hMove : ((S.plug (.fork q P)).trimKeep keep) =
      some ((comb B).plug (.fork q (P₀.retimeClocks τ))) := by
    have e := (CompactTree.retime_trim τ keep (S.plug (.fork p P))).trans (congrArg (Option.map (CompactTree.retimeClocks τ)) h)
    rw [S.retime_plug_of_avoidsWindow {p} τ hτ hS,Option.map_some,Spine.retime_plug,
      comb_retime_fixed τ B (fun r hr => hτ r (fun he => hp (he ▸ hr))),
      CompactTree.retimeClocks,CompactTree.retimeClocks,
      show τ p = q from Function.update_self ..,CompactForest.retime_of_window_empty {p} τ hτ P hP] at e
    exact e
  have hNe : (.fork q P : CompactTree X).trimKeep keep ≠ (.fork p P : CompactTree X).trimKeep keep := by
    intro he
    have hh := Option.some.inj (hMove.symm.trans ((S.trim_plug_congr keep _ _ he).trans h))
    exact hq (CompactTree.fork.inj (comb_plug_inj B hh)).1
  rw [Deletion.trim_fork,Deletion.trim_fork] at hNe
  have hRet : ∃ V, (.fork p P : CompactTree X).trimKeep keep = some (.fork p V) ∧ P.trimKeep keep = V := by
    rw [Deletion.trim_fork]
    generalize P.trimKeep keep = F at hNe ⊢
    cases F with
    | nil => exact (hNe rfl).elim
    | cons t ts => cases ts with
      | nil => exact (hNe rfl).elim
      | cons v vs => exact ⟨_,rfl,rfl⟩
  obtain ⟨V,hV,hr⟩ := hRet
  rw [S.trim_side_plug keep _ _ hV] at h
  obtain ⟨h₁,h₂⟩ := comb_cut B p (S.trimSide keep) V P₀
    (S.trimSide_excludesClock keep (S.excludesClock_of_avoidsWindow {p} p (Set.mem_singleton p) hS)) hp (Option.some.inj h)
  exact ⟨h₁,hr.trans h₂⟩

private theorem fork_pair_by_slot {X : Type} (S : Spine X) (p : Level) (P : CompactForest X)
    (hS : S.avoidsWindow {p}) (hP : P.windowForks {p} = 0) (hp : p < 1)
    (hn : (S.plug (.fork p P)).labels.Nodup) (u v : X)
    (hu : u ∈ (S.plug (.fork p P)).labels) (hv : v ∈ (S.plug (.fork p P)).labels)
    (h : (S.plug (.fork p P)).sharedLevel u v = p) :
    u ∈ forestLabels P ∧ v ∈ forestLabels P ∧ SKSharp.Scalar.separatedAtFork u v P := by
  have hs : u ∈ forestLabels P ∧ v ∈ forestLabels P := by
    by_contra he
    have hHole : S ≠ .hole := by
      intro e
      subst S
      exact he ⟨hu,hv⟩
    exact (S.sharedLevel_ne_plug_of_absent p hp (.fork p P) u v
      (S.excludesClock_of_avoidsWindow {p} p (Set.mem_singleton p) hS) he hHole) h
  refine ⟨hs.1,hs.2,?_⟩
  have hlev := (S.level_in_plug (.fork p P) hn hs.1 hs.2).symm.trans h
  have hNone : p ∉ forestForkNodes P := fun hm => by
    have := (CompactForest.mem_windowForks {p} p P).mpr ⟨Set.mem_singleton p,hm⟩
    rw [hP] at this
    exact Multiset.notMem_zero _ this
  change sharedLevelForest u v p P = p at hlev
  suffices haux : ∀ F : CompactForest X, p ∉ forestForkNodes F → sharedLevelForest u v p F = p →
      SKSharp.Scalar.separatedAtFork u v F from haux P hNone hlev
  intro F
  induction F using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact fun _ _ => trivial
  | cons A P _ ih =>
    intro hNone hlev
    change ¬(u ∈ A.labels ∧ v ∈ A.labels) ∧ SKSharp.Scalar.separatedAtFork u v P
    have hnA : p ∉ A.forkNodes := fun hm => hNone (Finset.mem_union_left _ hm)
    have hh : ¬(u ∈ A.labels ∧ v ∈ A.labels) := by
      intro hc
      change (if u ∈ A.labels ∧ v ∈ A.labels then A.sharedLevel u v else _) = p at hlev
      rw [ite_eq_left hc] at hlev
      exact (CompactTree.sharedLevel_ne_noClock p hp u v A hnA) hlev
    refine ⟨hh,?_⟩
    apply ih
    · exact fun hm => hNone (Finset.mem_union_right _ hm)
    · change (if u ∈ A.labels ∧ v ∈ A.labels then A.sharedLevel u v else _) = p at hlev
      rwa [ite_eq_right hh] at hlev

private def renameCombSide {X Y : Type} (D : Trial) (f : X → Y) :
    (B : Observations X) → SideOutcome D.N (comb B) → SideOutcome D.N (comb (renameObservations f B))
  | [], _ => ()
  | (_,_,_)::B, w => (w.1, w.2.1, renameCombSide D f B w.2.2)

private theorem renameCombSide_map {X Y : Type} (D : Trial) (f : X → Y) (B : Observations X) (ω : Sample D) :
    ((comb B).trialSideKernel D ω).map (renameCombSide D f B) =
      (comb (renameObservations f B)).trialSideKernel D ω := by
  induction B with
  | nil =>
    change (Measure.dirac ()).map (fun _ : Unit => ()) = Measure.dirac ()
    exact Measure.map_dirac' measurable_const _
  | cons e B ih =>
    obtain ⟨q,c,d⟩ := e
    let F : CompactForest X := .cons (twig c) (.cons (twig d) .nil)
    let F' : CompactForest Y := .cons (twig (f c)) (.cons (twig (f d)) .nil)
    let K := trialPathForest D q (forestShapeOf F).1 (forestShapeOf F).2
    let K' := trialPathForest D q (forestShapeOf F').1 (forestShapeOf F').2
    let J := trialPathForest D q (forestShapeOf (.nil : CompactForest X)).1 (forestShapeOf (.nil : CompactForest X)).2
    let J' := trialPathForest D q (forestShapeOf (.nil : CompactForest Y)).1 (forestShapeOf (.nil : CompactForest Y)).2
    let L := (comb B).trialSideKernel D
    let L' := (comb (renameObservations f B)).trialSideKernel D
    let _ : IsMarkovKernel K := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel K' := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel J := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel J' := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel L := Spine.trialSideKernel_markov D _
    let _ : IsMarkovKernel L' := Spine.trialSideKernel_markov D _
    let _ := forestOutcomeSingleton (S := Configuration D.N) (comb B).sideShape
    change ((K ×ₖ (J ×ₖ L)) ω).map (Prod.map id (Prod.map id (renameCombSide D f B))) = (K' ×ₖ (J' ×ₖ L')) ω
    rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.prod_apply,Kernel.prod_apply,← Measure.map_prod_map _ _ measurable_id
      (measurable_id.prodMap (measurable_of_finite _)),← Measure.map_prod_map _ _ measurable_id (measurable_of_finite _),
      Measure.map_id,Measure.map_id,ih]
    rfl

private theorem comb_side_labels {X : Type} (B : Observations X) :
    (comb B).labels = ((B.flatMap fun o => [o.2.1,o.2.2] : List X) : Multiset X) := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    obtain ⟨q,c,d⟩ := e
    simp [comb,Spine.labels,forestLabels,CompactTree.labels,twig,ih,List.flatMap_cons]

private theorem renameCombSide_occurs {X Y : Type} (D : Trial) (f : X → Y) (B : Observations X)
    (w : SideOutcome D.N (comb B)) (x : X) (σ : Configuration D.N)
    (h : occursForest x σ (comb B).sideShape w) :
    occursForest (f x) σ (comb (renameObservations f B)).sideShape (renameCombSide D f B w) := by
  induction B with
  | nil => exact h.elim
  | cons o B ih =>
    obtain ⟨p,c,d⟩ := o
    change ((x ∈ ({c} : Multiset X) ∧ σ = w.1.1) ∨
      (x ∈ ({d} : Multiset X) ∧ σ = w.1.2.1) ∨ False) ∨
      False ∨ occursForest x σ (comb B).sideShape w.2.2 at h
    change ((f x ∈ ({f c} : Multiset Y) ∧ σ = w.1.1) ∨
      (f x ∈ ({f d} : Multiset Y) ∧ σ = w.1.2.1) ∨ False) ∨
      False ∨ occursForest (f x) σ (comb (renameObservations f B)).sideShape (renameCombSide D f B w.2.2)
    rcases h with (⟨h₁,h₂⟩|⟨h₁,h₂⟩|h)|(h|h)
    · exact Or.inl (Or.inl ⟨Multiset.mem_singleton.mpr (congrArg f (Multiset.mem_singleton.mp h₁)),h₂⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨Multiset.mem_singleton.mpr (congrArg f (Multiset.mem_singleton.mp h₁)),h₂⟩))
    · exact h.elim
    · exact h.elim
    · exact Or.inr (Or.inr (ih w.2.2 h))

private theorem jointPrefix_energy (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {h : ℕ} (t : JointTimes h) (G : JointTest h D.N) (hG : shortTieIgnores D G)
    (hn : (comb (jointPast t.1)).labels.Nodup)
    (hm : ∀ l : Fin h, ∀ b : Bool, Sum.inl (some l,b) ∈ (comb (jointPast t.1)).labels) :
    let e := jointInclusion (JointName h)
    let B := renameObservations (renameObserved e) (jointPast t.1)
    cutEnergy D t.2 (comb B) (fun v => G (fun x => (comb B).readSide v (.inl (e x)))) = shortEnergy D t G := by
  intro e B
  let f := renameObserved e
  let B₀ := jointPast t.1
  let S₀ := comb B₀
  let S := comb B
  have hL : S.labels = S₀.labels.map f := by
    simp only [S,S₀,B,B₀,comb_side_labels,Multiset.map_coe,renameObservations,List.flatMap_map,List.map_flatMap]
    rfl
  have hnS := hL.symm ▸ (Multiset.Nodup.map (renameObserved_injective e.injective) hn)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) S₀.sideShape
  unfold cutEnergy shortEnergy
  apply integral_congr_ae
  filter_upwards [Energy.drawThermal_eq D hN ht t.2] with ω hE
  rw [hE]
  congr 1
  let K := fun v : SideOutcome D.N S => (G (fun x => S.readSide v (.inl (e x))))^2
  change (∫ v, K v ∂S.trialSideKernel D ω) = jointSideAverage D t (fun y => (G y)^2) ω
  rw [← renameCombSide_map D f B₀ ω,integral_map (measurable_of_finite (renameCombSide D f B₀)).aemeasurable
    (measurable_of_finite K).aestronglyMeasurable]
  apply integral_congr_ae (.of_forall fun v => ?_)
  apply congrArg (· ^ (2:ℕ))
  apply hG
  intro x hx hy
  obtain ⟨o,b⟩ := x
  cases o with
  | none => cases b <;> contradiction
  | some l =>
    let x : Name (JointName h) := .inl (some l,b)
    have hmem := hm l b
    obtain ⟨σ,hσ⟩ := occursForest_exists x S₀.sideShape v (by rw [S₀.sideShape_labels]; exact hmem)
    have e₀ := readName_of_occurs (.fork S₀.sideShape) v x (by
      rw [shapeLabels,S₀.sideShape_labels]
      exact (@Multiset.nodup_iff_count_le_one _ (Classical.decEq _) _).mp hn _) hσ
    have e₁ := readName_of_occurs (.fork S.sideShape) (renameCombSide D f B₀ v) (f x) (by
      rw [shapeLabels,S.sideShape_labels]
      exact (@Multiset.nodup_iff_count_le_one _ (Classical.decEq _) _).mp hnS _) (renameCombSide_occurs D f B₀ v x σ hσ)
    exact e₁.trans e₀.symm

private theorem row_original {O : Type} (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (hij : i ≠ j) (T : CompactTree (Name O))
    (hT : T.forward 0) (hj : ¬T.shareLeaf (mark j false) (mark j true))
    (hle : T.sharedLevel (mark j false) (mark j true) = p) :
    clippedProductMoment D ht D.profile.val G {i,j} T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w =>
        (G (old w)*markedFluctuation D i T w)*centeredDrawOverlap D p (w (mark j false),w (mark j true))) := by
  rw [clippedProductMoment_eq D ht G _ T hT, productMoment]
  congr 1
  funext w
  rw [Finset.prod_insert (by simpa using hij),Finset.prod_singleton,mul_assoc]
  simp only [markedFluctuation,ite_eq_right hj,hle,atPair,centeredDrawOverlap]

private theorem row_augmented {O : Type} (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (c d : O) (T : CompactTree (Name O)) (hT : T.forward 0) :
    clippedProductMoment D ht D.profile.val (augmentedMixedTest D G p c d) {i} T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w =>
        (G (old w)*markedFluctuation D i T w)*centeredDrawOverlap D p (w (.inl c),w (.inl d))) := by
  rw [clippedProductMoment_eq D ht _ _ T hT, productMoment]
  congr 1
  funext w
  simp only [Finset.prod_singleton,augmentedMixedTest,old,centeredDrawOverlap]
  ring

private theorem comb_avoid {X : Type} (B : Observations X) (p : Level) (hp : p ∉ B.map Prod.fst) :
    (comb B).avoidsWindow {p} := by
  induction B with
  | nil => trivial
  | cons e B ih =>
    obtain ⟨q,c,d⟩ := e
    simp only [List.map_cons,List.mem_cons,not_or] at hp
    exact ⟨fun h => hp.1 h.symm,rfl,ih hp.2,rfl⟩

private theorem comb_forward {X : Type} (B : Observations X) (a p : Level) (P : CompactForest X)
    (h : List.Pairwise (· ≤ ·) (a :: (B.map Prod.fst ++ [p]))) (hP : P.forward p) :
    ((comb B).plug (.fork p P)).forward a := by
  induction B generalizing a with
  | nil => exact ⟨(List.pairwise_cons.mp h).1 p (by simp),hP⟩
  | cons o B ih =>
    obtain ⟨q,c,d⟩ := o
    rw [comb_plug_cons]
    exact ⟨(List.pairwise_cons.mp h).1 q List.mem_cons_self,trivial,trivial,ih q (List.pairwise_cons.mp h).2,trivial⟩

private theorem reduced_comb_plug {X : Type} (B : Observations X) (U : CompactTree X) (h : U.Reduced) :
    ((comb B).plug U).Reduced := by
  induction B with
  | nil => exact h
  | cons o B ih =>
    obtain ⟨q,c,d⟩ := o
    simp [comb_plug_cons,CompactTree.Reduced,ReducedForest,CompactForest.length,twig,ih]

private theorem forest_trim_sep {X : Type} (keep : X → Prop) (u v : X) (hu : keep u) (hv : keep v)
    (P : CompactForest X) (hP : SKSharp.Scalar.separatedAtFork u v (P.trimKeep keep)) :
    SKSharp.Scalar.separatedAtFork u v P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons T P _ ih =>
    change ¬(u ∈ T.labels ∧ v ∈ T.labels) ∧ SKSharp.Scalar.separatedAtFork u v P
    rw [CompactForest.trimKeep] at hP
    cases e : T.trimKeep keep with
    | none =>
      rw [e] at hP
      exact ⟨fun hh => by obtain ⟨U,hU⟩ := keep_member keep u hu T hh.1; rw [e] at hU; contradiction,
        ih hP⟩
    | some T' =>
      rw [e] at hP
      have he := T.trimKeep_labels keep
      rw [e] at he
      change T'.labels = T.labels.filter keep at he
      refine ⟨fun hh => hP.1 ?_, ih hP.2⟩
      exact ⟨by rw [he]; exact Multiset.mem_filter.mpr ⟨hh.1,hu⟩,
        by rw [he]; exact Multiset.mem_filter.mpr ⟨hh.2,hv⟩⟩

private theorem forest_sep_retime {X : Type} (τ : Times) (P : CompactForest X) (u v : X)
    (h : SKSharp.Scalar.separatedAtFork u v P) : SKSharp.Scalar.separatedAtFork u v (P.retimeClocks τ) := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons T P _ ih => exact ⟨by simpa only [CompactTree.retime_labels] using h.1,ih h.2⟩

private theorem weight_one (D : Trial) [IsFiniteMeasure (freeMeasure D)] :
    (CompactWeights.ofFree D.s (freeMeasure D)).Bounded 1 1 := by
  have hm : (freeMeasure D).real univ = 1-D.s := by
    rw [measureReal_def, freeMeasure, parisiFreeMeasure_univ, ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  have he : ‖D.s‖ + (freeMeasure D).real univ = 1 := by
    rw [Real.norm_of_nonneg D.floorRange.1.le,hm]
    ring
  have hw := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  rw [he] at hw
  exact ⟨zero_le_one,zero_le_one,hw.left,hw.right,hm.trans_le (by linarith [D.floorRange.1])⟩

private theorem integrateSlots_mono_ae' {ν : Measure Level} [IsFiniteMeasure ν]
    (s : List Level) (τ : Times) {F G : Times → ℝ} (hF : Regular F) (hG : Regular G)
    (h : SlotsAE ν (fun γ => F γ ≤ G γ) s τ) : integrateSlots ν F s τ ≤ integrateSlots ν G s τ := by
  induction s generalizing τ with
  | nil => exact h
  | cons q s ih =>
    change ∀ᵐ u ∂ν, SlotsAE ν (fun γ => F γ ≤ G γ) s (Function.update τ q u) at h
    exact integral_mono_ae ((hF.integrateSlots ν s).integrable τ q) ((hG.integrateSlots ν s).integrable τ q)
      (h.mono fun u hu => ih (Function.update τ q u) hu)

private theorem panel_cost (D : Trial) [IsFiniteMeasure (freeMeasure D)] (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) (C : ℝ) (hC : 0 ≤ C) (s : List Level) (hs : s.Nodup) (τ : Times) (u : Level) (hu : u ∈ s)
    (F : Times → ℝ) (hF : Regular F) (h : SlotsAE (freeMeasure D) (fun γ => |F γ| ≤ C*beforeCost D p (γ u)) s τ) :
    |integrateSlots (freeMeasure D) F s τ| ≤ C*(∫ z, beforeCost D p z ∂freeMeasure D) := by
  let ν := freeMeasure D
  have hb := beforeCost_regular D hN ht p
  have hpos (z : Level) : 0 ≤ beforeCost D p z := indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  have h₁ : Regular (fun γ => |F γ|) := by
    obtain ⟨B,hB,hFb⟩ := hF.bound
    exact ⟨hF.meas.abs, B,hB, fun γ => by simpa only [Real.norm_eq_abs,abs_abs] using hFb γ⟩
  have h₂ : Regular (fun γ : Times => C*beforeCost D p (γ u)) := by
    refine ⟨(hb.1.comp (measurable_pi_apply u)).const_mul C,C*2,by positivity, fun γ => ?_⟩
    rw [norm_mul,Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (hb.2 _) hC
  refine (integrateSlots_abs_le hF s τ).trans ((integrateSlots_mono_ae' s τ h₁ h₂ h).trans ?_)
  have hInt : Integrable (fun z => C*beforeCost D p z) ν :=
    (Integrable.of_bound hb.1.aestronglyMeasurable 2 (.of_forall hb.2)).const_mul C
  refine (integrateSlots_pay_slot ν (weight_one D).free s hs u hu _ (fun z => mul_nonneg hC (hpos z)) hInt τ).trans_eq ?_
  rw [integral_const_mul]

private theorem list_price {X : Type} (xs : List X) (F : X → ℝ) (C : ℝ)
    (h : ∀ x ∈ xs, |F x| ≤ C) : |(xs.map F).sum| ≤ (xs.length:ℝ)*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le _ _).trans ((add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))).trans_eq (add_comm _ _))

private theorem four_slots {X : Type} (T : CompactTree X) (x₁ x₂ x₃ x₄ : X) :
    ∃ l : List (X × Level), l.map Prod.fst = [x₁,x₂,x₃,x₄] ∧ Unused 0 T l ∧ 1 ∉ l.map Prod.snd := by
  let _ : Infinite (Ioo (0:ℝ) 1) := (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).to_subtype
  let f : Ioo (0:ℝ) 1 → Level := fun z => ⟨z.1,z.2.1.le,z.2.2.le⟩
  let _ : Infinite Level := Infinite.of_injective f (fun z y h => Subtype.ext (congrArg (fun q : Level => (q:ℝ)) h))
  let K := insert 0 (insert 1 T.forkNodes)
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset K
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (insert a K)
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (insert b (insert a K))
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset (insert c (insert b (insert a K)))
  simp only [K,Finset.mem_insert,not_or] at ha hb hc hd
  refine ⟨[(x₁,a),(x₂,b),(x₃,c),(x₄,d)],rfl,⟨?_,?_⟩,?_⟩
  · simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil, and_true, not_or]
    exact ⟨⟨Ne.symm hb.1,Ne.symm hc.2.1,Ne.symm hd.2.2.1⟩,⟨Ne.symm hc.1,Ne.symm hd.2.1⟩,⟨Ne.symm hd.1,id⟩⟩
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨ha.1,ha.2.2⟩
    · exact ⟨hb.2.1,hb.2.2.2⟩
    · exact ⟨hc.2.2.1,hc.2.2.2.2⟩
    · exact ⟨hd.2.2.2.1,hd.2.2.2.2.2⟩
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨Ne.symm ha.2.1,Ne.symm hb.2.2.1,Ne.symm hc.2.2.2.1,Ne.symm hd.2.2.2.2.1⟩

private theorem run_budget {X : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hν : ∀ p, freeMeasure D {p} = 0) (T : CompactTree X) (p r : Level) (x₁ x₂ x₃ x₄ : X)
    (F : CompactTree X → ℝ) (hF : Admissible F) (B : ℝ) (hB : 0 ≤ B)
    (hZero : ∀ U, U.sharedLevel x₁ x₂ ∈ insert 1 T.forkNodes → F U = 0)
    (hPoint : ∀ (l : List (X × Level)) (R : Route X), l.map Prod.fst = [x₁,x₂,x₃,x₄] →
      Unused 0 T l → 1 ∉ l.map Prod.snd → R ∈ routes 0 l T → ∀ τ : Times, R.allowed τ →
      (∀ q ∈ insert 0 (insert 1 T.forkNodes), τ q = q) → (∀ q ∈ R.freeSlots, τ q ≠ p ∧ τ q ≠ r) →
      ‖F (R.tree.retimeClocks τ)‖ ≤ B*beforeCost D p (τ (R.tree.sharedLevel x₁ x₂))) :
    |T.run (.ofFree D.s (freeMeasure D)) 0 [x₁,x₂,x₃,x₄] F| ≤
      (2*(T.size+8):ℝ)^4 * ((2+(T.size+8):ℝ)^4 * B * ∫ z, beforeCost D p z ∂freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let J := insert 0 (insert 1 T.forkNodes)
  obtain ⟨l,hl,hu,h₁⟩ := four_slots T x₁ x₂ x₃ x₄
  have hlen : l.length = 4 := (List.length_map ..).symm.trans (congrArg List.length hl)
  have hW := weight_one D
  have hCts := ofFree_continuous D.s hν
  obtain ⟨C,hC,hFb⟩ := hF.bdd
  have hFm : TreeTestMeasurable (fun _ : Unit => F) := fun S => (hF.meas S).comp measurable_snd
  have hRun := run_panels hW hCts.1.measurable hCts.2.measurable hFm hC hFb hu id
  rw [T.retime_eq_of_fixed id (fun _ _ => rfl), hl, id_eq] at hRun
  rw [hRun]
  let B' := (2+(T.size+8):ℝ)^4*B
  have hB' : 0 ≤ B' := by unfold B'; positivity
  have hCost : 0 ≤ ∫ z, beforeCost D p z ∂ν := integral_nonneg fun _ => indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  have hRoute (R : Route X) (hR : R ∈ routes 0 l T) :
      |integrateSlots ν (R.panel w F) R.freeSlots id| ≤ B' * ∫ z, beforeCost D p z ∂ν := by
    have hOld (q : Level) (hq : q ∈ J) : q ∉ R.freeSlots := by
      intro hf
      have h := (freeSlots_sub hR).subset hf
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      simp only [J,Finset.mem_insert] at hq
      exact hq.elim (hu.2 _ hz).1 (fun hm => hm.elim (fun e => h₁ (e ▸ h)) (hu.2 _ hz).2)
    have hEq := SlotsAE.forall_list (ν := ν) J.toList R.freeSlots id (fun τ q => τ q = q)
      (fun q hq => SlotsAE.eq_on_untouched R.freeSlots id q (hOld q (Finset.mem_toList.mp hq)))
    have hAvoid := SlotsAE.forall_list R.freeSlots R.freeSlots id (fun τ q => τ q ≠ p ∧ τ q ≠ r)
      (fun q hq => SlotsAE.and _ _ (SlotsAE.avoid_fixed hν _ _ q p hq) (SlotsAE.avoid_fixed hν _ _ q r hq))
    let u := R.tree.sharedLevel x₁ x₂
    by_cases huf : u ∈ R.freeSlots
    · have hReg := R.regular_panel hW hCts.1.measurable hCts.2.measurable hFm hC hFb hR
      apply panel_cost D hN ht p B' hB' _ (freeSlots_unique hu hR) id u huf _ hReg
      apply (SlotsAE.and _ _ hEq hAvoid).mono _ _
      intro τ hτ
      have h₀ := fun q hq => hτ.1 q (Finset.mem_toList.mpr hq)
      unfold Route.panel
      rw [R.factor_eq]
      by_cases ha : R.allowed τ
      · rw [ite_eq_left ha, ← Real.norm_eq_abs, norm_mul]
        have hW' := route_coeff_bound hW hR τ
        rw [hlen] at hW'
        have hW'' : ‖R.multiplier w τ‖ ≤ (2+(T.size+8):ℝ)^4 := by
          convert hW' using 2
          push_cast
          ring
        refine (mul_le_mul hW'' (hPoint l R hl hu h₁ hR τ ha h₀ hτ.2) (norm_nonneg _) (by positivity)).trans_eq ?_
        unfold B'
        ring
      · rw [ite_eq_right ha,zero_mul,abs_zero]
        exact mul_nonneg hB' (indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _)
    · have hu' : u ∈ insert 1 T.forkNodes := by
        rcases Finset.mem_insert.mp (sharedLevel_in_slots x₁ x₂ R.tree) with h|h
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (((route_has_slot hR u).mp h).resolve_left huf))
      have he : SlotsAE ν (fun τ => R.panel w F τ = 0) R.freeSlots id := by
        apply hEq.mono _ _
        intro τ hτ
        have h₁' : τ 1 = 1 := hτ 1 (Finset.mem_toList.mpr (by simp [J]))
        have h₀' : τ u = u := hτ u (Finset.mem_toList.mpr (Finset.mem_insert_of_mem hu'))
        unfold Route.panel
        rw [hZero _ (by rw [CompactTree.retime_sharedLevel τ h₁',show R.tree.sharedLevel x₁ x₂ = u from rfl,h₀']; exact hu'),mul_zero]
      rw [SlotsAE.integrateSlots_congr _ _ he]
      simpa only [integrateSlots_zero,abs_zero] using mul_nonneg hB' hCost
  refine (list_price (routes 0 l T) (fun R => integrateSlots ν (R.panel w F) R.freeSlots id) _ hRoute).trans ?_
  have hCount := route_count 0 l T
  rw [hlen] at hCount
  have hCount' : ((routes 0 l T).length:ℝ) ≤ (2*(T.size+8):ℝ)^4 := by exact_mod_cast hCount
  exact mul_le_mul_of_nonneg_right hCount' (mul_nonneg hB' hCost)

private abbrev OName (h : ℕ) := JointName h ⊕ Bool
private abbrev oldJoint {h : ℕ} (b : Bool) : OName h := Sum.inl (none,b)
private abbrev extraJoint {h : ℕ} (b : Bool) : OName h := Sum.inr b
private def oldName {O : Type} (x : Name O) : Prop := ∃ o, x = Sum.inl o

private abbrev beforeHistory {h : ℕ} (t : JointTimes h) :=
  renameObservations (renameObserved (jointInclusion (JointName h))) (jointPast t.1)

private def beforeForest (h : ℕ) (r : Level) (aug : Bool) : CompactForest (Name (OName h)) :=
  if aug then .cons (twig (.inl (extraJoint false))) (.cons (twig (.inl (extraJoint true)))
    (.cons (SKSharp.Scalar.scalarPairTree (.inl (oldJoint false)) (.inl (oldJoint true)) r) .nil))
  else .cons (twig (.inl (oldJoint false))) (.cons (twig (.inl (oldJoint true))) .nil)

private abbrev beforeTree {h : ℕ} (t : JointTimes h) (r : Level) (aug : Bool) :=
  (comb (beforeHistory t)).plug (.fork t.2 (beforeForest h r aug))

private theorem comb_append_plug {X : Type} (B E : Observations X) (U : CompactTree X) :
    (comb (B++E)).plug U = (comb B).plug ((comb E).plug U) := by
  induction B with
  | nil => rfl
  | cons o B ih =>
    obtain ⟨p,c,d⟩ := o
    simp only [List.cons_append,comb_plug_cons,ih]

private theorem beforeTree_comb {h : ℕ} (t : JointTimes h) (r : Level) (aug : Bool)
    (hr : aug = false → r = t.2) : beforeTree t r aug =
      combTree (.inl (oldJoint false)) (.inl (oldJoint true)) r
        (if aug then jointAugment (jointPast t.1) t.2 else beforeHistory t) := by
  cases aug with
  | false => rw [hr rfl]; rfl
  | true =>
    change _ = (comb (beforeHistory t ++ [(t.2,.inl (extraJoint false),.inl (extraJoint true))])).plug _
    rw [comb_append_plug]
    rfl

private theorem history_clocks {h : ℕ} (t : JointTimes h) :
    (beforeHistory t).map Prod.fst = List.ofFn t.1 := by
  rw [renameObservations_clocks,jointPast,List.map_ofFn]
  rfl

private theorem past_names {h : ℕ} (t : JointTimes h) :
    (comb (jointPast t.1)).labels.Nodup ∧
      (∀ z, z ∈ (comb (jointPast t.1)).labels ↔ ∃ l : Fin h, ∃ b : Bool, z = Sum.inl (some l,b)) := by
  rw [comb_side_labels]
  let k (l : Fin h) (b : Bool) : Name (JointName h) := .inl (some l,b)
  let L := (List.finRange h).flatMap fun l => [k l false,k l true]
  simp only [jointPast,List.ofFn_eq_map,List.flatMap_map]
  change (Multiset.ofList L).Nodup ∧ (∀ z, z ∈ Multiset.ofList L ↔ _)
  refine ⟨Multiset.coe_nodup.mpr (List.nodup_flatMap.mpr ⟨?_,?_⟩), ?_⟩
  · intro l _
    simp [k]
  · apply (List.nodup_finRange h).imp
    intro a b hab z ha hb
    simp [k] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with he|he <;> simp_all
  · intro z
    simp only [L,Multiset.mem_coe,List.mem_flatMap,List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨l,he|he⟩
      · exact ⟨l,false,he⟩
      · exact ⟨l,true,he⟩
    · rintro ⟨l,b,rfl⟩
      cases b <;> exact ⟨l,by simp [k]⟩

private theorem history_names {h : ℕ} (t : JointTimes h) :
    (comb (beforeHistory t)).labels.Nodup ∧
      (∀ z, z ∈ (comb (beforeHistory t)).labels ↔ ∃ l : Fin h, ∃ b : Bool, z = Sum.inl (Sum.inl (some l,b))) := by
  let e := renameObserved (jointInclusion (JointName h))
  have hMap : (comb (beforeHistory t)).labels = (comb (jointPast t.1)).labels.map e := by
    simp only [beforeHistory,comb_side_labels,Multiset.map_coe,renameObservations,List.flatMap_map,List.map_flatMap]
    rfl
  rw [hMap]
  have hNames := past_names t
  refine ⟨hNames.1.map (renameObserved_injective (jointInclusion (JointName h)).injective), ?_⟩
  intro z
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨l,b,rfl⟩ := (hNames.2 x).mp hx
    exact ⟨l,b,rfl⟩
  · rintro ⟨l,b,rfl⟩
    exact ⟨_,(hNames.2 _).mpr ⟨l,b,rfl⟩,rfl⟩

private theorem joint_before_domain {h : ℕ} (D : Trial) (t : JointTimes h)
    (hd : t ∈ jointDomain D h (· ≤ ·)) (hlt : ∀ l, t.1 l < t.2) :
    t.2 < 1 ∧ (∀ q ∈ (beforeHistory t).map Prod.fst, q < t.2) ∧
      List.Pairwise (· ≤ ·) (0 :: ((beforeHistory t).map Prod.fst ++ [t.2])) := by
  have hh := hd
  change ((List.ofFn t.1 ++ [t.2]).Pairwise (· ≤ ·)) ∧
    ∀ p ∈ List.ofFn t.1 ++ [t.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D at hh
  rw [history_clocks]
  refine ⟨(hh.2 t.2 (by simp)).1.2, ?_,List.pairwise_cons.mpr ⟨?_,hh.1⟩⟩
  · intro q hq
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hq
    exact hlt l
  · intro q _
    exact q.property.1

private theorem earlier_class {h : ℕ} (t : JointTimes h) (z : Level) :
    shortClass t z = .freshBefore ↔ z < t.2 ∧ z ∉ List.ofFn t.1 := by
  unfold shortClass
  split_ifs with h₁ h₂ h₃ <;> simp_all

private def earlierPanel {h : ℕ} (D : Trial) (ht : 0 < D.ρ) (t : JointTimes h)
    (G : JointTest h D.N) (i j : ℕ) (aug : Bool) (r : Level) (U : CompactTree (Name (OName h))) : ℝ :=
  let H : (OName h → Configuration D.N) → ℝ := fun y => G (y ∘ jointInclusion (JointName h))
  let M := projectedNames (jointInclusion (JointName h)) (Finset.univ.filter fun o => o.1.isSome) i
  let V := if aug then augmentedMixedTest D H t.2 (extraJoint false) (extraJoint true) else H
  let I : Finset ℕ := if aug then {i} else {i,j}
  if shortClass t (U.sharedLevel (mark i false) (mark i true)) = .freshBefore then
    clockGateProduct (hardClockGate r) (mixedSplitGates i j) U *
      (mixedRowCharge D ht V (oldJoint false) (oldJoint true) i j I U -
        mixedProjectedCharge D ht H t.2 (oldJoint false) (oldJoint true) i j M U)
  else 0

private theorem earlierPanel_regular {h : ℕ} (D : Trial) (ht : 0 < D.ρ) (hw : WeakClock D)
    (t : JointTimes h) (G : JointTest h D.N) (i j : ℕ) (aug : Bool) (r : Level) :
    Admissible (earlierPanel D ht t G i j aug r) := by
  let H : (OName h → Configuration D.N) → ℝ := fun y => G (y ∘ jointInclusion (JointName h))
  let V := if aug then augmentedMixedTest D H t.2 (extraJoint false) (extraJoint true) else H
  let I : Finset ℕ := if aug then {i} else {i,j}
  let M := projectedNames (jointInclusion (JointName h)) (Finset.univ.filter fun o => o.1.isSome) i
  obtain ⟨C,hC,hV⟩ := finiteBound V
  obtain ⟨B,hB,hH⟩ := finiteBound H
  have hv := mixedRowCharge_admissible D hw ht V (oldJoint false) (oldJoint true) i j I hC hV
  have hp := mixedProjectedCharge_admissible D hw ht H t.2 (oldJoint false) (oldJoint true) i j M hB hH
  refine ⟨fun S => ?_,?_⟩
  · let _ := clockBorel S
    have hm := (continuous_sharedLevel (mark i false) (mark i true) S).measurable
    have hk : MeasurableSet {q : clocks S | shortClass t ((CompactShape.realize S q).sharedLevel (mark i false) (mark i true)) = .freshBefore} := by
      simp only [earlier_class]
      exact (measurableSet_lt hm measurable_const).inter
        ((List.finite_toSet (List.ofFn t.1)).measurableSet.preimage hm).compl
    exact (((measurable_clockGateProduct (measurable_hardClockGate r) (mixedSplitGates i j) S).mul
      ((hv.meas S).sub (hp.meas S))).ite hk measurable_const)
  · obtain ⟨A,hA,hAb⟩ := hv.bdd
    obtain ⟨C,hC,hCb⟩ := hp.bdd
    refine ⟨A+C,add_nonneg hA hC,fun U => ?_⟩
    change ‖if shortClass t (U.sharedLevel (mark i false) (mark i true)) = .freshBefore then
      clockGateProduct (hardClockGate r) (mixedSplitGates i j) U *
        (mixedRowCharge D ht V (oldJoint false) (oldJoint true) i j I U -
          mixedProjectedCharge D ht H t.2 (oldJoint false) (oldJoint true) i j M U) else 0‖ ≤ _
    by_cases hz : shortClass t (U.sharedLevel (mark i false) (mark i true)) = .freshBefore
    · rw [ite_eq_left hz,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_clockGateProduct_le_one (hardClockGate_range r) _ U)).trans
        ((norm_sub_le _ _).trans (add_le_add (hAb U) (hCb U)))
    · rw [ite_eq_right hz,norm_zero]
      exact add_nonneg hA hC

private theorem beforeForest_labels {h : ℕ} (r : Level) (aug : Bool) :
    forestLabels (beforeForest h r aug) =
      (if aug then (.inl (extraJoint false)) ::ₘ (.inl (extraJoint true)) ::ₘ 0 else 0) +
      ((.inl (oldJoint false)) ::ₘ (.inl (oldJoint true)) ::ₘ 0) := by
  cases aug <;> simp [beforeForest,SKSharp.Scalar.scalarPairTree,forestLabels,CompactTree.labels,twig]
  exact Multiset.cons_swap ..

private theorem beforeTree_labels {h : ℕ} (t : JointTimes h) (r : Level) (aug : Bool) :
    (beforeTree t r aug).labels.Nodup ∧ ∀ z ∈ (beforeTree t r aug).labels, oldName z := by
  have hNames := history_names t
  have hm (z : Name (OName h)) (hz : z ∈ (comb (beforeHistory t)).labels) := (hNames.2 z).mp hz
  rw [Spine.plug_labels]
  change ((comb (beforeHistory t)).labels + forestLabels (beforeForest h r aug)).Nodup ∧ _
  change _ ∧ (∀ z ∈ (comb (beforeHistory t)).labels + forestLabels (beforeForest h r aug), oldName z)
  rw [beforeForest_labels]
  have hn : ∀ x ∈ (comb (beforeHistory t)).labels, ∀ b : Bool,
      x ≠ Sum.inl (oldJoint b) ∧ x ≠ Sum.inl (extraJoint b) := by
    intro x hx b
    obtain ⟨l,c,rfl⟩ := hm x hx
    simp [oldJoint,extraJoint]
  constructor
  · refine Multiset.nodup_add.mpr ⟨hNames.1,?_,?_⟩
    · cases aug <;> simp [oldJoint,extraJoint]
    · apply Multiset.disjoint_left.mpr
      intro z hz hz'
      cases aug <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,Multiset.mem_add,
        Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz'
      · rcases hz' with e|e
        · exact (hn z hz false).1 e
        · exact (hn z hz true).1 e
      · rcases hz' with (e|e)|(e|e)
        · exact (hn z hz false).2 e
        · exact (hn z hz true).2 e
        · exact (hn z hz false).1 e
        · exact (hn z hz true).1 e
  · intro z hz
    rcases Multiset.mem_add.mp hz with hz|hz
    · obtain ⟨l,c,rfl⟩ := hm z hz
      exact ⟨_,rfl⟩
    · cases aug <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,Multiset.mem_add,
        Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
      · rcases hz with rfl|rfl <;> exact ⟨_,rfl⟩
      · rcases hz with (rfl|rfl)|(rfl|rfl) <;> exact ⟨_,rfl⟩

private theorem beforeTree_forks {h : ℕ} (t : JointTimes h) (r : Level) (aug : Bool)
    (hr : aug = false → r = t.2) (q : Level) :
    q ∈ (beforeTree t r aug).forkNodes ↔ q ∈ List.ofFn t.1 ∨ q = t.2 ∨ q = r := by
  rw [beforeTree_comb t r aug hr, comb_forks]
  cases aug with
  | false => simp [history_clocks, hr rfl]
  | true => simp [jointAugment,history_clocks,or_assoc]

private theorem beforeTree_window {h : ℕ} (t : JointTimes h) (r : Level) (aug : Bool)
    (hp : t.2 ∉ (beforeHistory t).map Prod.fst) (hr : aug = true → t.2 < r) :
    (beforeTree t r aug).windowForks {t.2} = t.2 ::ₘ 0 := by
  rw [Spine.windowForks_plug _ _ _ (comb_avoid _ _ hp)]
  cases aug with
  | false => simp [beforeForest,windowForks,CompactForest.windowForks,twig]
  | true =>
    have hn : r ≠ t.2 := (hr rfl).ne.symm
    simp [beforeForest,SKSharp.Scalar.scalarPairTree,windowForks,CompactForest.windowForks,twig,hn]

private theorem beforeTree_trim {h : ℕ} (t : JointTimes h) (r : Level) (aug : Bool) :
    (beforeTree t r aug).trimKeep oldName = some (beforeTree t r aug) := by
  apply CompactTree.trimKeep_all_reduced
  · apply reduced_comb_plug
    cases aug <;> simp [beforeForest, SKSharp.Scalar.scalarPairTree, CompactTree.Reduced,
      ReducedForest, CompactForest.length, twig]
  · exact (beforeTree_labels t r aug).2

private theorem before_route_cut {h : ℕ} (t : JointTimes h) (r : Level) (aug : Bool)
    (hp : t.2 ∉ (beforeHistory t).map Prod.fst) (hr : aug = true → t.2 < r)
    (i j : ℕ) (l : List (Name (OName h) × Level)) (R : Route (Name (OName h)))
    (hL : l.map Prod.fst = marks i ++ marks j) (hu : Unused 0 (beforeTree t r aug) l)
    (hR : R ∈ routes 0 l (beforeTree t r aug)) :
    ∃ (S : Spine (Name (OName h))) (P : CompactForest (Name (OName h))),
      R.tree = S.plug (.fork t.2 P) ∧ S.avoidsWindow {t.2} ∧ P.windowForks {t.2} = 0 ∧
      S.trimSide oldName = comb (beforeHistory t) ∧ P.trimKeep oldName = beforeForest h r aug := by
  let T := beforeTree t r aug
  have hpT : t.2 ∈ T.forkNodes := by
    have hh : t.2 ∈ T.windowForks {t.2} := by rw [beforeTree_window t r aug hp hr]; exact Multiset.mem_cons_self ..
    exact ((T.mem_windowForks _ _).mp hh).2
  have hpF : t.2 ∉ R.freeSlots := by
    intro he
    obtain ⟨z,hz,e⟩ := List.mem_map.mp ((freeSlots_sub hR).subset he)
    exact (hu.2 z hz).2 (e.symm ▸ hpT)
  have hWindow : R.tree.windowForks {t.2} = t.2 ::ₘ 0 := by
    rw [window_filter, route_clocks hR,Multiset.filter_add,← window_filter, beforeTree_window t r aug hp hr]
    have he : @Multiset.filter _ (· ∈ ({t.2} : Set Level)) (Classical.decPred _) (↑R.freeSlots : Multiset Level) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro q hq
      obtain ⟨hm,hEq⟩ := (@Multiset.mem_filter Level (· ∈ ({t.2} : Set Level)) (Classical.decPred _) q _).mp hq
      exact hpF ((Set.mem_singleton_iff.mp hEq) ▸ hm)
    rw [he,zero_add]
  obtain ⟨S,P,hE,hS,hP⟩ := R.tree.windowFork_unique_spine {t.2} t.2 hWindow
  have hTrim := (route_prune (keep := oldName) (fun z hz => ?_) hR).trans (beforeTree_trim t r aug)
  swap
  · have hm : z.1 ∈ marks (O := OName h) i ++ marks j := hL ▸ List.mem_map_of_mem hz
    simp only [marks,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with e|e|e|e <;> rw [e] <;> simp [oldName,mark]
  rw [hE] at hTrim
  obtain ⟨hS',hP'⟩ := trim_cut (beforeHistory t) t.2 S P (beforeForest h r aug) oldName hS hP hp hTrim
  exact ⟨S,P,hE,hS,hP,hS',hP'⟩

private theorem history_support {h : ℕ} (D : Trial) (G : JointTest h D.N) (hG : shortTieIgnores D G)
    (t : JointTimes h) (S : Spine (Name (OName h))) (hS : S.trimSide oldName = comb (beforeHistory t)) :
    let R := (Finset.univ.filter fun o : JointName h => o.1.isSome).map (jointInclusion (JointName h))
    let H := fun y : OName h → Configuration D.N => G (y ∘ jointInclusion (JointName h))
    (∀ x y, (∀ o ∈ R, x o = y o) → H x = H y) ∧ (∀ o ∈ R, Sum.inl o ∈ S.labels) := by
  intro R H
  refine ⟨fun x y he => hG _ _ (fun o ho₁ ho₂ => ?_), ?_⟩
  · apply he
    refine Finset.mem_map.mpr ⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    obtain ⟨q,b⟩ := o
    cases q with
    | none => cases b <;> contradiction
    | some => rfl
  · intro o ho
    obtain ⟨⟨q,b⟩,hq,rfl⟩ := Finset.mem_map.mp ho
    have hh := (Finset.mem_filter.mp hq).2
    cases q with
    | none => contradiction
    | some l =>
      have hm := (history_names t).2 _ |>.mpr ⟨l,b,rfl⟩
      rw [← hS,Spine.trimSide_labels] at hm
      exact (Multiset.mem_filter.mp hm).1

private theorem pruned_energy {h : ℕ} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (t : JointTimes h) (G : JointTest h D.N) (hG : shortTieIgnores D G)
    (S : Spine (Name (OName h))) (hS : S.sideOrdered) (hn : S.labels.Nodup)
    (hCut : S.trimSide oldName = comb (beforeHistory t)) :
    cutEnergy D t.2 S (fun v => G (fun x => S.readSide v (.inl (jointInclusion _ x)))) = shortEnergy D t G := by
  let R := (Finset.univ.filter fun o : JointName h => o.1.isSome).map (jointInclusion (JointName h))
  let H := fun y : OName h → Configuration D.N => G (y ∘ jointInclusion (JointName h))
  obtain ⟨hh,hmem⟩ := history_support D G hG t S hCut
  have he := rawPrefixRead_trim D ht S hS (fun y => (H y)^2) R
    (fun f g he => congrArg (· ^ (2:ℕ)) (hh f g he)) hmem hn oldName (fun o _ => ⟨o,rfl⟩)
  rw [hCut] at he
  have h₀ : (comb (jointPast t.1)).labels.Nodup := (past_names t).1
  have h₁ (l : Fin h) (b : Bool) : Sum.inl (some l,b) ∈ (comb (jointPast t.1)).labels := (past_names t).2 _ |>.mpr ⟨l,b,rfl⟩
  refine (integral_congr_ae (he.mono fun ω e => ?_)).trans (jointPrefix_energy D hN ht t G hG h₀ h₁)
  exact congrArg (· * Energy.drawThermal D t.2 ω) e

private theorem before_point {h : ℕ} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (t : JointTimes h) (G : JointTest h D.N) (hG : shortTieIgnores D G) (i j : ℕ) (hij : i ≠ j)
    (aug : Bool) (r : Level) (hr : aug = true → t.2 < r) (hr' : aug = false → r = t.2)
    (hr₁ : r < 1) (hp : ∀ q ∈ (beforeHistory t).map Prod.fst, q < t.2)
    (hFor : (beforeTree t r aug).forward 0)
    (l : List (Name (OName h) × Level)) (R : Route (Name (OName h)))
    (hL : l.map Prod.fst = marks i ++ marks j) (hu : Unused 0 (beforeTree t r aug) l)
    (hR : R ∈ routes 0 l (beforeTree t r aug)) (τ : Times) (hAllow : R.allowed τ)
    (hFix : ∀ q ∈ insert 0 (insert 1 (beforeTree t r aug).forkNodes), τ q = q)
    (hAvoid : ∀ q ∈ R.freeSlots, τ q ≠ t.2 ∧ τ q ≠ r) :
    ‖earlierPanel D ht t G i j aug r (R.tree.retimeClocks τ)‖ ≤
      (6*Real.sqrt (shortEnergy D t G))*beforeCost D t.2 (τ (R.tree.sharedLevel (mark i false) (mark i true))) := by
  let T := beforeTree t r aug
  let U := R.tree.retimeClocks τ
  let z := U.sharedLevel (mark i false) (mark i true)
  have hτ₁ : τ 1 = 1 := hFix 1 (by simp)
  have hzτ : z = τ (R.tree.sharedLevel (mark i false) (mark i true)) :=
    CompactTree.retime_sharedLevel τ hτ₁ _ _ _
  let e := jointInclusion (JointName h)
  let J := Finset.univ.filter (fun o : JointName h => o.1.isSome)
  let M := projectedNames e J i
  let H : (OName h → Configuration D.N) → ℝ := fun y => G (y ∘ e)
  let V := if aug then augmentedMixedTest D H t.2 (extraJoint false) (extraJoint true) else H
  let I : Finset ℕ := if aug then {i} else {i,j}
  let K := clockGateProduct (hardClockGate r) (mixedSplitGates i j) U
  rw [← hzτ]
  change ‖if shortClass t z = .freshBefore then K *
    (mixedRowCharge D ht V (oldJoint false) (oldJoint true) i j I U -
      mixedProjectedCharge D ht H t.2 (oldJoint false) (oldJoint true) i j M U) else 0‖ ≤ _
  have hNon : 0 ≤ (6*Real.sqrt (shortEnergy D t G))*beforeCost D t.2 z :=
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _)
  by_cases hz₀ : ¬shortClass t z = .freshBefore
  · rwa [ite_eq_right hz₀,norm_zero]
  have hz := not_not.mp hz₀
  rw [ite_eq_left hz]
  by_cases hg : K = 0
  · rwa [hg,zero_mul,norm_zero]
  have hzlt := ((earlier_class t z).mp hz).1
  rw [beforeCost, indicator_of_mem (show z ∈ Iio t.2 from hzlt)]
  have hpJ : t.2 ∈ T.forkNodes := (beforeTree_forks t r aug hr' _).mpr (Or.inr (Or.inl rfl))
  have hτp := hFix t.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpJ))
  have hWin : t.2 ∉ (beforeHistory t).map Prod.fst := fun hm => (lt_irrefl t.2) (hp _ hm)
  obtain ⟨S,P,hEq,hS,hP,hTr,hPr⟩ := before_route_cut t r aug hWin hr i j l R hL hu hR
  let S' := S.retimeClocks τ
  let P' := P.retimeClocks τ
  have hEq' : U = S'.plug (.fork t.2 P') := by
    change (R.tree.retimeClocks τ) = _
    rw [hEq,Spine.retime_plug,CompactTree.retimeClocks,hτp]
  have hTf : T.retimeClocks τ = T := T.retime_eq_of_fixed τ (fun q hq => hFix q
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)))
  have hOf : U.forward 0 := by
    have hτ₀ : τ 0 = 0 := hFix 0 (by simp)
    have hh : (T.retimeClocks τ).forward (τ 0) := by rw [hTf,hτ₀]; exact hFor
    exact hτ₀ ▸ route_forward τ 0 l T R hR hAllow hh
  have hLab : R.tree.labels = ((marks i ++ marks j : List (Name (OName h))) : Multiset (Name (OName h))) + T.labels := by
    rw [route_names hR,hL]
  have hn₀ : R.tree.labels.Nodup := by
    rw [hLab,Multiset.nodup_add]
    refine ⟨?_,(beforeTree_labels t r aug).1,?_⟩
    · simp [marks,mark,hij]
    · apply Multiset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨y,rfl⟩ := (beforeTree_labels t r aug).2 x hy
      simp [marks,mark] at hx
  have hnU : U.labels.Nodup := by simpa only [U,CompactTree.retime_labels] using hn₀
  have hmk (k : ℕ) (hk : k = i ∨ k = j) (b : Bool) : mark k b ∈ R.tree.labels := by
    rw [hLab]
    apply Multiset.mem_add.mpr
    left
    rcases hk with rfl|rfl <;> cases b <;> simp [marks]
  have hiU (b : Bool) : mark i b ∈ U.labels := by simpa only [U,CompactTree.retime_labels] using hmk i (Or.inl rfl) b
  have hPr_mem (x : Name (OName h)) (hx : x ∈ forestLabels (beforeForest h r aug)) : x ∈ forestLabels P' := by
    rw [CompactForest.retime_labels]
    have hpLab := CompactForest.trimKeep_labels oldName P
    rw [hPr] at hpLab
    exact (Multiset.mem_filter.mp (hpLab ▸ hx)).1
  have haP : Sum.inl (oldJoint false) ∈ forestLabels P' := by
    apply hPr_mem
    rw [beforeForest_labels]
    simp
  have hTr' : S'.trimSide oldName = comb (beforeHistory t) := by
    rw [show S'=S.retimeClocks τ from rfl,Spine.trimSide_retime,hTr]
    apply comb_retime_fixed
    intro q hq
    apply hFix q (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
    exact (beforeTree_forks t r aug hr' q).mpr (Or.inl (history_clocks t ▸ hq))
  obtain ⟨hH,hmem⟩ := history_support D G hG t S' hTr'
  let _ : DecidableEq (OName h) := Classical.decEq _
  have hRM (x : OName h) (hx : x ∈ J.map e) : Sum.inl x ∈ M := by
    obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨o,ho,rfl⟩))
  have hiM (b : Bool) : mark i b ∈ M := by
    apply Finset.mem_union.mpr
    right
    cases b <;> simp
  have hM (x : Name (OName h)) (hx : x ∈ M) : x ∈ U.labels := by
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hx
      rw [hEq',Spine.plug_labels]
      exact Multiset.mem_add.mpr (Or.inl (hmem _ (Finset.mem_map.mpr ⟨o,ho,rfl⟩)))
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hiU false
      · exact hiU true
  have hJ : ¬U.shareLeaf (mark j false) (mark j true) ∧ U.sharedLevel (mark j false) (mark j true) = r := by
    apply SKSharp.Scalar.hardClockGate_nonzero r _ _ U
    intro he
    apply hg
    simp only [K,clockGateProduct,mixedSplitGates,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,he,zero_mul,mul_zero]
  have hCur : ∃ (u v : Name (OName h)), u ∈ forestLabels P' ∧ v ∈ forestLabels P' ∧
      SKSharp.Scalar.separatedAtFork u v P' ∧
      clippedProductMoment D ht D.profile.val V I U = U.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun w => (H (old w)*markedFluctuation D i U w)*centeredDrawOverlap D t.2 (w u,w v)) := by
    cases aug with
    | true =>
      refine ⟨.inl (extraJoint false),.inl (extraJoint true),hPr_mem _ ?_,hPr_mem _ ?_,?_ ,row_augmented D ht _ H i _ _ U hOf⟩
      · rw [beforeForest_labels]; simp
      · rw [beforeForest_labels]; simp
      · apply forest_sep_retime
        apply forest_trim_sep oldName _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
        rw [hPr]
        simp [beforeForest,SKSharp.Scalar.separatedAtFork,SKSharp.Scalar.scalarPairTree,
          forestLabels,CompactTree.labels,twig,extraJoint,oldJoint]
    | false =>
      have hrp := hr' rfl
      have hjS : R.tree.sharedLevel (mark j false) (mark j true) = t.2 := by
        let q := R.tree.sharedLevel (mark j false) (mark j true)
        have hv : τ q = r := (CompactTree.retime_sharedLevel τ hτ₁ _ _ _).symm.trans hJ.2
        rcases Finset.mem_insert.mp (sharedLevel_in_slots (mark j false) (mark j true) R.tree) with hq|hq
        · exact (hr₁.ne (hv.symm.trans (hq ▸ hτ₁))).elim
        · rcases (route_has_slot hR q).mp hq with hf|ho
          · exact ((hAvoid q hf).2 hv).elim
          · exact ((hFix q (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ho))).symm.trans hv).trans hrp
      have hpair := fork_pair_by_slot S t.2 P hS hP (hrp ▸ hr₁) (hEq ▸ hn₀) (mark j false) (mark j true)
        (hEq ▸ hmk j (Or.inr rfl) false) (hEq ▸ hmk j (Or.inr rfl) true) (hEq ▸ hjS)
      exact ⟨mark j false,mark j true,by simpa only [P',CompactForest.retime_labels] using hpair.1,
        by simpa only [P',CompactForest.retime_labels] using hpair.2.1, forest_sep_retime _ _ _ _ hpair.2.2,
        row_original D ht t.2 H i j hij U hOf hJ.1 (hJ.2.trans hrp)⟩
  obtain ⟨a,b,ha,hb,hs,hRow⟩ := hCur
  have hMoment := cut_diff D ht S' t.2 P' H (J.map e) M (oldJoint false) i a b
    hH hmem hRM hiM haP ha hb (hEq' ▸ hOf) (hEq' ▸ hnU) (hEq' ▸ hM)
  have hPrice := cut_payoff_bound D hN ht S' t.2 P' (hEq' ▸ hOf) (hEq' ▸ hnU)
    (fun v => H (fun x => S'.readSide v (.inl x))) a b ha hb hs i (hEq' ▸ hiU) z
    (congrArg (fun T => T.sharedLevel (mark i false) (mark i true)) hEq').symm hzlt
  have hEnergy := pruned_energy D hN ht t G hG S' ((S'.clockOrdered_plug 0 (.fork t.2 P')).mp (hEq' ▸ hOf)).2.1
    (Multiset.nodup_add.mp (by rw [← Spine.plug_labels]; exact hEq' ▸ hnU)).1 hTr'
  have hPrice' : |clippedProductMoment D ht D.profile.val V I U - mixedProjectedMoment D ht H t.2 (oldJoint false) i M U| ≤
      Real.sqrt (shortEnergy D t G)*Real.sqrt (exteriorResidualEnergy D z t.2) := by
    rw [hRow,hEq',hMoment]
    exact hPrice.trans_eq (congrArg (fun E => Real.sqrt E * Real.sqrt (exteriorResidualEnergy D z t.2)) hEnergy)
  unfold mixedRowCharge mixedProjectedCharge
  rw [← mul_sub,norm_mul,norm_mul,Real.norm_eq_abs
    (clippedProductMoment D ht D.profile.val V I U - mixedProjectedMoment D ht H t.2 (oldJoint false) i M U)]
  refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    (norm_clockGateProduct_le_one (hardClockGate_range r) _ U)).trans ?_
  exact (mul_le_mul (projectedScalarFactor_bound D _ _ i j U) hPrice' (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem degree_bound (h n : ℕ) (hn : n ≤ 3*h+6) :
    (2*(n+8):ℝ)^4 * (2+(n+8):ℝ)^4 * 6 ≤ (2:ℝ)^(64*(h+1)^2) := by
  let a := 5+(h+1)
  have hTwo : (h:ℝ)+1 ≤ (2:ℝ)^(h+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := h+1)).le
  have hn' : (n:ℝ) ≤ 3*(h:ℝ)+6 := by exact_mod_cast hn
  have hc : (32:ℝ)*(h+1) ≤ (2:ℝ)^a := by
    rw [show a = 5+(h+1) from rfl,pow_add,show (2:ℝ)^5 = 32 by norm_num]
    exact mul_le_mul_of_nonneg_left hTwo (by norm_num : (0:ℝ) ≤ 32)
  have h₁ : (2*(n+8):ℝ) ≤ (2:ℝ)^a := (show (2*(n+8):ℝ) ≤ 32*(h+1) by linarith).trans hc
  have h₂ : (2+(n+8):ℝ) ≤ (2:ℝ)^a := (show (2+(n+8):ℝ) ≤ 32*(h+1) by linarith).trans hc
  calc
    _ ≤ ((2:ℝ)^a)^4 * ((2:ℝ)^a)^4 * (2:ℝ)^3 := by
      gcongr
      norm_num
    _ = (2:ℝ)^(a*4+a*4+3) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold a
      have hge : h+1 ≤ (h+1)^2 := by nlinarith
      omega

private theorem before_replacement {n h : ℕ} {sc : ShortScope} {x : ShortCase sc n}
    (f : ShortFrame x) (t : JointTimes h) (hd : t ∈ jointDomain x.D h (· ≤ ·)) (hlt : ∀ l, t.1 l < t.2)
    (G : JointTest h x.D.N) (hG : shortTieIgnores x.D G) (i j : ℕ) (hij : i ≠ j)
    (aug : Bool) (r : Level) (hr : aug = true → t.2 < r) (hr' : aug = false → r = t.2) (hr₁ : r < 1) :
    |shortReplacement f t G i j aug .freshBefore r| ≤
      (2:ℝ)^(64*(h+1)^2) * Real.sqrt (shortEnergy x.D t G) * shortArm x.D t 0 .freshBefore := by
  let D := x.D
  let T := beforeTree t r aug
  have hN : 2 ≤ D.N := by rw [show D.N = f.m+1 from f.size]; exact Nat.succ_le_succ f.hm
  have hν : ∀ q, freeMeasure D {q} = 0 := actualFree_atomless x.geometry.2.1 x.geometry.2.2.1
  obtain ⟨_,hPast,hOrd⟩ := joint_before_domain D t hd hlt
  have hFor : T.forward 0 := by
    apply comb_forward _ _ _ _ hOrd
    cases aug with
    | false => exact ⟨trivial,trivial,trivial⟩
    | true => exact ⟨trivial,trivial,⟨(hr rfl).le,trivial,trivial,trivial⟩,trivial⟩
  let F := earlierPanel D f.ht.1 t G i j aug r
  have hZero (U : CompactTree (Name (OName h)))
      (hz : U.sharedLevel (mark i false) (mark i true) ∈ insert 1 T.forkNodes) : F U = 0 := by
    have hn : shortClass t (U.sharedLevel (mark i false) (mark i true)) ≠ .freshBefore := by
      intro he
      obtain ⟨ha,hb⟩ := (earlier_class t _).mp he
      have hpr : t.2 ≤ r := by cases aug <;> first | exact (hr rfl).le | exact (hr' rfl).symm.le
      rcases Finset.mem_insert.mp hz with hz|hz
      · rw [hz] at ha
        exact (not_lt_of_ge (show t.2 ≤ (1:Level) from t.2.property.2)) ha
      rcases (beforeTree_forks t r aug hr' _).mp hz with h|h|h
      · exact hb h
      · exact (lt_irrefl _ (h ▸ ha))
      · exact (not_lt_of_ge hpr) (h ▸ ha)
    exact ite_eq_right hn
  have hRun := run_budget D hN f.ht.1 hν T t.2 r (mark i false) (mark i true) (mark j false) (mark j true)
    F (earlierPanel_regular D f.ht.1 f.hc t G i j aug r) (6*Real.sqrt (shortEnergy D t G)) (by positivity) hZero
    (fun l R hl hu _ hR τ ha hFix hAvoid => before_point D hN f.ht.1 t G hG i j hij aug r hr hr' hr₁ hPast hFor
      l R (by simpa only [marks,List.cons_append,List.nil_append] using hl) hu hR τ ha hFix hAvoid)
  have hS : T.size ≤ 3*h+6 := by
    change (beforeTree t r aug).size ≤ _
    rw [beforeTree_comb t r aug hr',comb_size]
    cases aug <;> simp [beforeHistory,jointAugment,renameObservations,jointPast]
    all_goals omega
  have he : shortReplacement f t G i j aug .freshBefore r =
      T.run (.ofFree D.s (freeMeasure D)) 0 [mark i false,mark i true,mark j false,mark j true] F := by
    unfold shortReplacement
    dsimp only
    rw [show T = _ from beforeTree_comb t r aug hr']
    rfl
  have hi : (∫ z, beforeCost D t.2 z ∂freeMeasure D) = shortArm D t 0 .freshBefore :=
    integral_indicator measurableSet_Iio
  have hi₀ : 0 ≤ shortArm D t 0 .freshBefore := integral_nonneg fun _ => Real.sqrt_nonneg _
  rw [he]
  refine hRun.trans ?_
  rw [hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (degree_bound h T.size hS)
    (Real.sqrt_nonneg _)) hi₀)
  apply le_of_eq
  ring

public theorem ShortBeforeArm : SKSharp.ShortBeforeArmStatement := by
  intro hLim β _
  refine ⟨64,?_⟩
  intro s n x f _ h t hd hlt G hG L _ _ i hi j hj hij aug
  have hp := (joint_before_domain x.D t hd hlt).1
  cases aug with
  | false =>
    exact before_replacement f t hd hlt G hG i j hij false t.2 (by simp) (fun _ => rfl) hp
  | true =>
    let _ : (𝓝[>] t.2).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,hp⟩
    have hConv := (hLim f h t hd hlt G hG i hi j hj hij .freshBefore).abs
    change |shortResidual f t G i j true .freshBefore| ≤
      (2:ℝ)^(64*(h+1)^2)*Real.sqrt (shortEnergy x.D t G)*shortArm x.D t 0 .freshBefore
    apply le_of_tendsto hConv
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Iio hp)] with r hr hr₁
    exact before_replacement f t hd hlt G hG i j hij true r (fun _ => hr) (by simp) hr₁

end
end SKSharp.Short.Proofs
