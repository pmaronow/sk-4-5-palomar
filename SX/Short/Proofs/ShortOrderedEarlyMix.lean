module
public import SX.Short.Statements.OrderedCurrent
import ShortMixedJointFork
import ShortMixedAnchorForkRead
import ShortMixedEarlierDirect
import ShortMixedSlotStamp
import ShortMixedPrefixRetime
import ShortThermalOppositeArm
import UQSideDeparture
import UQArmIncrement
import UQClipExterior
import PlacementCombFrame

namespace SKSharp.Short.Proofs

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Multiset QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactTree Heat.CompactShape Heat.Placement Heat.Sites Heat.MarkedNames
open Heat.Cubic
open Cavity Thermal UpperFlank Scalar
open SpinGlass.Targets
open scoped Classical Topology ENNReal InnerProductSpace

set_option maxHeartbeats 700000

private theorem bounded_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {C : ℝ} (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ C) :
    MemLp f ⊤ P :=
  MemLp.of_bound hm.aestronglyMeasurable C (.of_forall hb)

private theorem probability_integral_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) :
    ‖∫ z, f z ∂P‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hb)

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law
  infer_instance

private def kernelOverlap {Ω : Type*} [MeasurableSpace Ω] (D : Trial)
    (K : Kernel Ω (Configuration D.N)) (z : Ω × Configuration D.N) : ℝ :=
  ∫ τ, overlap D.N z.2 τ ∂K z.1

private theorem kernelOverlap_measurable {Ω : Type*} [MeasurableSpace Ω] (D : Trial)
    (K : Kernel Ω (Configuration D.N)) [IsMarkovKernel K] : Measurable (kernelOverlap D K) := by
  let f (z : (Ω × Configuration D.N) × Configuration D.N) := overlap D.N z.1.2 z.2
  have hf : Measurable f :=
    (measurable_of_finite (fun z : Configuration D.N × Configuration D.N => overlap D.N z.1 z.2)).comp
      (measurable_fst.snd.prodMk measurable_snd)
  let L : Kernel (Ω × Configuration D.N) (Configuration D.N) :=
    K.comap Prod.fst measurable_fst
  let _ : IsMarkovKernel L := inferInstanceAs (IsMarkovKernel (K.comap Prod.fst measurable_fst))
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := L)).measurable

private abbrev nativeDraw (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    Kernel (AnisotropicDisorderBrownianSample D.N) (Configuration D.N) :=
  (nativeTerminal D ht p).comap (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p)
    (measurable_anisotropicNativeObservation (trialCompleted D ht) D.profile.val p)

private abbrev overlapMean (D : Trial) (ht : 0 < D.ρ) (p : Level) :=
  kernelOverlap D (nativeDraw D ht p)

private theorem overlapMean_measurable (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    Measurable (overlapMean D ht p) := kernelOverlap_measurable D _

private theorem overlapMean_bound (D : Trial) (ht : 0 < D.ρ) (p : Level) (z) :
    ‖overlapMean D ht p z‖ ≤ 1 := by
  change ‖∫ τ, overlap D.N z.2 τ ∂nativeDraw D ht p z.1‖ ≤ 1
  apply probability_integral_bound
  intro τ
  rw [Real.norm_eq_abs]
  exact abs_overlap_le_one D.positiveSize _ _

private def exteriorResidual {X : Type} (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (S : Spine X) (P : CompactForest X) (x y : X) (z : Spine.ForkSample D.N S P) : ℝ :=
  overlap D.N (S.readSide z.2.1 x) (Spine.readForkChild P z.2.2 y) -
    overlapMean D ht p (z.1, S.readSide z.2.1 x)

private theorem exteriorResidual_measurable {X : Type} (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (S : Spine X) (P : CompactForest X) (x y : X) :
    Measurable (exteriorResidual D ht p S P x y) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  have hx : Measurable (fun z : Spine.ForkSample D.N S P => S.readSide z.2.1 x) :=
    (measurable_of_finite (fun v : Spine.SideOutcome D.N S => S.readSide v x)).comp measurable_snd.fst
  have hy : Measurable (fun z : Spine.ForkSample D.N S P => Spine.readForkChild P z.2.2 y) :=
    (measurable_of_finite (fun v : Spine.ForkOutcome D.N P => Spine.readForkChild P v y)).comp measurable_snd.snd
  exact ((measurable_of_finite (fun z : Configuration D.N × Configuration D.N =>
    overlap D.N z.1 z.2)).comp (hx.prodMk hy)).sub
    ((overlapMean_measurable D ht p).comp (measurable_fst.prodMk hx))

private theorem exteriorResidual_bound {X : Type} (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (S : Spine X) (P : CompactForest X) (x y : X) (z : Spine.ForkSample D.N S P) :
    ‖exteriorResidual D ht p S P x y z‖ ≤ 2 := by
  unfold exteriorResidual
  have h : ‖overlap D.N (S.readSide z.2.1 x) (Spine.readForkChild P z.2.2 y)‖ ≤ 1 :=
    (Real.norm_eq_abs _).trans_le (abs_overlap_le_one D.positiveSize _ _)
  exact (norm_sub_le _ _).trans ((add_le_add h (overlapMean_bound D ht p _)).trans_eq (by norm_num))

private def spinResidual (D : Trial) (p : Level)
    (ω : Path.Point D) (σ τ : Configuration D.N) : ℝ :=
  overlap D.N σ τ - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ

private theorem spinResidual_bound (D : Trial) (p : Level) (ω : Path.Point D)
    (σ τ : Configuration D.N) : ‖spinResidual D p ω σ τ‖ ≤ 2 := by
  unfold spinResidual
  rw [Real.norm_eq_abs]
  have h : |⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [Path.unitSpin_norm, one_mul]; exact Path.meanNorm D p ω)
  exact (abs_sub _ _).trans ((add_le_add (abs_overlap_le_one D.positiveSize _ _) h).trans_eq (by norm_num))

private theorem spinResidual_terminal (D : Trial) (p : Level) (ω : Path.Point D)
    (σ : Configuration D.N) : spinResidual D p ω σ ω.2 = Path.partner D p (ω, σ) := by
  change overlap D.N σ ω.2 - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ =
    ⟪Path.unitSpin D σ, Path.unitSpin D ω.2 - Path.x D p ω⟫_ℝ
  rw [inner_sub_right, Path.spin_overlap]

private theorem redraw_exterior (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {t p : Level} (htp : t ≤ p) :
    (∫ ω : Path.Point D, ∫ σ, ∫ τ, (spinResidual D p ω σ τ)^2 ∂Path.draw D p ω
        ∂Path.draw D t ω ∂Path.law D) =
      ∫ z, (Path.partner D p z)^2 ∂Path.branchLaw D t := by
  let F : Path.Branch D → ℝ := fun z => ∫ σ, (spinResidual D p z.1 σ z.2)^2 ∂Path.draw D t z.1
  have hF (τ : Configuration D.N) : StronglyMeasurable[Path.past D p] (fun ω => F (ω,τ)) :=
    Path.read_known hN ht htp (F := fun z => (spinResidual D p z.1 z.2 τ)^2) (fun σ => by
      let _ : MeasurableSpace (Path.Point D) := Path.past D p
      change Measurable (fun ω => (overlap D.N σ τ - ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ)^2)
      exact ((measurable_const (a := overlap D.N σ τ)).sub
        ((measurable_const (a := Path.unitSpin D σ)).inner (𝕜 := ℝ)
        (Energy.x_past D hN ht p))).pow_const 2)
  have hb (τ : Configuration D.N) : MemLp (fun ω => F (ω,τ)) ⊤ (Path.law D) := by
    apply bounded_memLp (C := 4) ((hF τ).mono (Path.pastLe hN ht p)).measurable
    intro ω
    apply probability_integral_bound
    intro σ
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (spinResidual_bound D p ω σ τ) 2).trans_eq (by norm_num)
  have hi : Integrable (fun z => (Path.partner D p z)^2) (Path.branchLaw D t) := by
    apply Integrable.of_bound ((Energy.partner_measurable D p hN ht).pow_const 2).aestronglyMeasurable 4
    exact .of_forall fun z => by
      rw [norm_pow, Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D p z) 2).trans_eq (by norm_num)
  rw [Measure.integral_compProd hi]
  calc
    _ = ∫ ω, Path.read D p F ω ∂Path.law D := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      exact (integral_integral_swap (f := fun (σ : Configuration D.N) (τ : Configuration D.N) =>
        (spinResidual D p ω σ τ)^2) Integrable.of_finite)
    _ = ∫ ω, F (ω, ω.2) ∂Path.law D := by
      rw [integral_congr_ae (Path.redraw hN ht hF hb), integral_condExp (Path.pastLe hN ht p)]
    _ = _ := by simp only [F, spinResidual_terminal]

private theorem measurable_double_integral
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [Finite α] [Finite β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (K : Kernel Ω α) (L : Kernel Ω β) [IsMarkovKernel K] [IsMarkovKernel L]
    (f : Ω × (α × β) → ℝ) (hf : Measurable f) :
    Measurable (fun ω => ∫ a, ∫ b, f (ω,(a,b)) ∂L ω ∂K ω) := by
  have he (ω : Ω) : (∫ a, ∫ b, f (ω,(a,b)) ∂L ω ∂K ω) =
      ∫ z, f (ω,z) ∂(K ×ₖ L) ω := by
    rw [Kernel.prod_apply]
    exact (integral_prod (fun z => f (ω,z))
      (Integrable.of_finite (μ := (K ω).prod (L ω)))).symm
  simp_rw [he]
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := K ×ₖ L)).measurable

private theorem exteriorResidual_square {X : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (S : Spine X) (P : CompactForest X) (x y : X) {t p : Level} (htp : t ≤ p)
    (hS : S.sideOrdered) (hP : P.forward p)
    (hx : S.labels.count x = 1) (hy : (forestShapeLabels (forestShapeOf P).1).count y = 1)
    (hdeparture : exteriorDeparture 0 S x = t) :
    (∫ z, (exteriorResidual D ht p S P x y z)^2
      ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P) =
      ∫ z, (Path.partner D p z)^2 ∂Path.branchLaw D t := by
  let M := trialCompleted D ht
  let μ := D.profile.val
  let K := nativeDraw D ht p
  let L := terminalKernel D p
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ := S.sideKernel_markov M μ
  let _ := S.trialSideKernel_markov D
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (nativeDraw D ht p))
  let _ : IsMarkovKernel L := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  let F (ω : AnisotropicDisorderBrownianSample D.N) :=
    ∫ ζ, ∫ τ, (overlap D.N (S.readSide ζ x) τ - kernelOverlap D K (ω,S.readSide ζ x))^2 ∂K ω
      ∂S.sideKernel M μ ω
  let G (ω : Sample D) :=
    ∫ ζ, ∫ τ, (overlap D.N (S.readSide ζ x) τ - kernelOverlap D L (ω,S.readSide ζ x))^2 ∂L ω
      ∂S.trialSideKernel D ω
  have hmeas {Ω : Type} [MeasurableSpace Ω] (J : Kernel Ω (Configuration D.N)) [IsMarkovKernel J] :
      Measurable (fun z : Ω × (Spine.SideOutcome D.N S × Configuration D.N) =>
        (overlap D.N (S.readSide z.2.1 x) z.2.2 - kernelOverlap D J (z.1,S.readSide z.2.1 x))^2) := by
    have hr : Measurable (fun z : Ω × (Spine.SideOutcome D.N S × Configuration D.N) =>
        S.readSide z.2.1 x) :=
      (measurable_of_finite (fun v : Spine.SideOutcome D.N S => S.readSide v x)).comp measurable_snd.fst
    exact (((measurable_of_finite (fun u : Configuration D.N × Configuration D.N =>
      overlap D.N u.1 u.2)).comp (hr.prodMk measurable_snd.snd)).sub
      ((kernelOverlap_measurable D J).comp (measurable_fst.prodMk hr))).pow_const 2
  have hF : Measurable F := measurable_double_integral (S.sideKernel M μ) K _ (hmeas K)
  have hG : Measurable G := measurable_double_integral (S.trialSideKernel D) L _ (hmeas L)
  calc
    _ = ∫ ω, F ω ∂anisotropicMeasureSampleLaw M μ D.s := by
      rw [S.forkLaw_integral M μ D.s p P _ ((exteriorResidual_measurable D ht p S P x y).pow_const 2)
        (fun z => (norm_pow _ _).trans_le
          ((pow_le_pow_left₀ (norm_nonneg _) (exteriorResidual_bound D ht p S P x y z) 2).trans_eq
            (by norm_num : (2:ℝ)^2 = 4)))]
      apply integral_congr_ae (.of_forall fun ω => ?_)
      apply integral_congr_ae (.of_forall fun ζ => ?_)
      let f (τ : Configuration D.N) := (overlap D.N (S.readSide ζ x) τ -
        kernelOverlap D K (ω,S.readSide ζ x))^2
      let r := forestReadName (Configuration D.N) (forestShapeOf P).1 y
      have hr : Measurable r := measurable_of_finite _
      change (∫ σ, f (r σ) ∂forestKernel M μ p (forestShapeOf P).1 (forestShapeOf P).2
        (anisotropicNativeObservation M μ p ω)) = ∫ τ, f τ ∂K ω
      rw [← integral_map hr.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
        ← Kernel.map_apply _ hr, forestKernel_readName M μ p _ _ hP y hy]
      rfl
    _ = ∫ ω, G ω ∂physicalLaw D := by
      rw [← (measurePreserving_anisotropicMeasureSpinPathLaw_fst M μ D.s).map_eq,
        ← trialNativeLaw_compression D ht, integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
        integral_map measurable_standardSKMarkedCompression.aemeasurable hG.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [nativeTerminal_ae_eq_trialKernel D ht p] with z hz
      have hK : K z.1 = L (standardSKMarkedCompression z) := hz
      change F z.1 = G (standardSKMarkedCompression z)
      have hSide : S.sideKernel M μ z.1 = S.trialSideKernel D (standardSKMarkedCompression z) :=
        S.trialSideKernel_completed D ht hS z
      simp only [F, G, kernelOverlap, hK, hSide]
    _ = ∫ ω, G ω ∂Path.law D := (Energy.integral_measure_completion (physicalLaw D) G hG).symm
    _ = _ := by
      rw [← redraw_exterior D hN ht htp]
      apply integral_congr_ae
      filter_upwards [trialSideKernel_map_exterior D ht S hS 0 x hx,
        Path.draw_native D p, draw_overlap_mean D hN ht p] with ω hSide hDraw hMean
      let f (σ : Configuration D.N) := ∫ τ, (spinResidual D p ω σ τ)^2 ∂Path.draw D p ω
      let r := fun ζ : Spine.SideOutcome D.N S => S.readSide ζ x
      have hr : Measurable r := measurable_of_finite _
      have he : G ω = ∫ ζ, f (r ζ) ∂S.trialSideKernel D ω := by
        apply integral_congr_ae (.of_forall fun ζ => ?_)
        change (∫ τ, (overlap D.N (r ζ) τ - (∫ η, overlap D.N (r ζ) η ∂L ω))^2 ∂L ω) = f (r ζ)
        rw [← hDraw, hMean]
        rfl
      rw [he, ← integral_map hr.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
      change (∫ σ, f σ ∂(S.trialSideKernel D ω).map (fun ζ => sideSpin D S ζ x)) = _
      rw [hSide, hdeparture]

private theorem weighted_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F X Y : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ C)
    (hX : MemLp X ⊤ μ) (hY : MemLp Y ⊤ μ) :
    |∫ z, (F z * X z) * Y z ∂μ| ≤
      C * Real.sqrt (∫ z, (Y z)^2 ∂μ) * Real.sqrt (∫ z, (X z)^2 ∂μ) := by
  have hY₂ : MemLp Y 2 μ := hY.mono_exponent le_top
  have hXY : MemLp (fun z => F z * Y z) 2 μ :=
    ((bounded_memLp hF hb : MemLp F ⊤ μ).fun_mul hY).mono_exponent le_top
  have hI : (∫ z, (F z * Y z)^2 ∂μ) ≤ C^2 * ∫ z, (Y z)^2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hXY.integrable_sq (hY₂.integrable_sq.const_mul _)
    intro z
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb z) 2
    rw [Real.norm_eq_abs, sq_abs] at h
    exact (mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have he : (fun z => (F z * X z) * Y z) = fun z => (F z * Y z) * X z :=
    funext fun z => mul_right_comm _ _ _
  rw [he]
  refine (Thermal.abs_product_integral hXY (hX.mono_exponent le_top)).trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hI) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

private theorem fork_earlier_price {X : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (S : Spine X) (P : CompactForest X) (x y c d : X) {t p : Level} (htp : t ≤ p)
    (hS : S.sideOrdered) (hP : P.forward p) (hs : separatedAtFork c d P)
    (hc : (forestShapeLabels (forestShapeOf P).1).count c = 1)
    (hd : (forestShapeLabels (forestShapeOf P).1).count d = 1)
    (hx : S.labels.count x = 1) (hy : (forestShapeLabels (forestShapeOf P).1).count y = 1)
    (hz : exteriorDeparture 0 S x = t) (H : Spine.SideOutcome D.N S → ℝ)
    {C E : ℝ} (hC : 0 ≤ C) (hH : ∀ z, ‖H z‖ ≤ C)
    (hE : (∫ z, (Path.partner D p z)^2 ∂Path.branchLaw D t) ≤ E) :
    |∫ z, (H z.2.1 * centeredDrawOverlap D t (S.readSide z.2.1 x, Spine.readForkChild P z.2.2 y)) *
        forkResidual D ht p P c d (z.1,z.2.2) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P|
      ≤ C * Real.sqrt (physicalThermalSquare D p) * Real.sqrt E := by
  let μ := S.forkLaw (trialCompleted D ht) D.profile.val D.s p P
  let Ω := Spine.ForkSample D.N S P
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p P
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let F : Ω → ℝ := fun z => H z.2.1
  let Y : Ω → ℝ := fun z => forkResidual D ht p P c d (z.1,z.2.2)
  let A : Ω → ℝ := exteriorResidual D ht p S P x y
  let B (z : AnisotropicDisorderBrownianSample D.N × Spine.SideOutcome D.N S) :=
    overlapMean D ht p (z.1, S.readSide z.2 x) - expectedSelfOverlap D t
  have hF : Measurable F := (measurable_of_finite H).comp measurable_snd.fst
  have hFb : ∀ z, ‖F z‖ ≤ C := fun z => hH z.2.1
  have hY : MemLp Y ⊤ μ := bounded_memLp
    ((forkResidual_measurable D ht p P c d).comp (measurable_fst.prodMk measurable_snd.snd))
    (fun z => forkResidual_bound D ht p P c d (z.1,z.2.2))
  have hA : MemLp A ⊤ μ := bounded_memLp (exteriorResidual_measurable D ht p S P x y)
    (exteriorResidual_bound D ht p S P x y)
  have hBs : Measurable B := (overlapMean_measurable D ht p |>.comp
    (measurable_fst.prodMk
      ((measurable_of_finite (fun ζ : Spine.SideOutcome D.N S => S.readSide ζ x)).comp measurable_snd))).sub_const _
  have hBs' (z) : ‖B z‖ ≤ 1 + ‖expectedSelfOverlap D t‖ :=
    (norm_sub_le _ _).trans (add_le_add (overlapMean_bound D ht p _) le_rfl)
  have hP₀ : MemLp (fun z : Ω => B (z.1,z.2.1)) ⊤ μ :=
    bounded_memLp (hBs.comp (measurable_fst.prodMk measurable_snd.fst)) (fun z => hBs' (z.1,z.2.1))
  have hZero : (∫ z : Ω, (F z * B (z.1,z.2.1))*Y z ∂μ) = 0 :=
    S.forkResidual_known_integral_zero D ht p P hP c d hs hc hd
      (fun z => H z.2 * B z) (((measurable_of_finite H).comp measurable_snd).mul hBs)
      (fun z => (norm_mul _ _).trans_le (mul_le_mul (hH z.2) (hBs' z) (norm_nonneg _) hC))
  have hmF : MemLp F ⊤ μ := bounded_memLp hF hFb
  have hFA : MemLp (fun z => F z * A z) ⊤ μ := hmF.fun_mul hA
  have hFP : MemLp (fun z : Ω => F z * B (z.1,z.2.1)) ⊤ μ := hmF.fun_mul hP₀
  have hIAY : MemLp (fun z => (F z * A z)*Y z) ⊤ μ := hFA.fun_mul hY
  have hIBY : MemLp (fun z : Ω => (F z * B (z.1,z.2.1))*Y z) ⊤ μ := hFP.fun_mul hY
  have hIA : Integrable (fun z => (F z * A z)*Y z) μ := hIAY.integrable le_top
  have hIB : Integrable (fun z : Ω => (F z * B (z.1,z.2.1))*Y z) μ :=
    hIBY.integrable le_top
  have he : (∫ z, (H z.2.1 * centeredDrawOverlap D t (S.readSide z.2.1 x, Spine.readForkChild P z.2.2 y)) *
        forkResidual D ht p P c d (z.1,z.2.2) ∂μ) = ∫ z, (F z * A z)*Y z ∂μ := by
    rw [← add_zero (∫ z, (F z * A z)*Y z ∂μ), ← hZero, ← integral_add hIA hIB]
    apply integral_congr_ae (.of_forall fun z => ?_)
    dsimp only [F, A, B, Y, exteriorResidual, centeredDrawOverlap]
    ring
  have hYY : (∫ z, (Y z)^2 ∂μ) = physicalThermalSquare D p := by
    calc
      _ = ∫ z : Spine.ForkSample D.N S P, (1:ℝ)*(forkResidual D ht p P c d (z.1,z.2.2))^2 ∂μ := by
        simp only [Y, one_mul]
      _ = ∫ ω, (∫ _ζ, (1:ℝ)^2 ∂S.trialSideKernel D ω)*Energy.drawThermal D p ω ∂Path.law D :=
        by simpa only [one_pow] using S.forkResidual_square_path D ht hS p P hP c d hs hc hd (fun _ => 1)
      _ = _ := by
        let _ := S.trialSideKernel_markov D
        have he (ω : Path.Point D) : (∫ _ζ, (1:ℝ)^2 ∂S.trialSideKernel D ω) = 1 := by
          let _ : IsProbabilityMeasure (S.trialSideKernel D (show Sample D from ω)) :=
            (S.trialSideKernel_markov D).isProbabilityMeasure _
          rw [one_pow, integral_const, probReal_univ, one_smul]
        simp_rw [he, one_mul]
        exact Energy.drawThermal_integral_eq D p
  change |∫ z, (H z.2.1 * centeredDrawOverlap D t (S.readSide z.2.1 x, Spine.readForkChild P z.2.2 y)) *
    forkResidual D ht p P c d (z.1,z.2.2) ∂μ| ≤ _
  rw [he]
  refine (weighted_cauchy hC hF hFb hA hY).trans ?_
  rw [hYY, exteriorResidual_square D hN ht S P x y htp hS hP hx hy hz]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (mul_nonneg hC (Real.sqrt_nonneg _))

private theorem earlier_partner_bound (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {t q p : Level} (htp : t < p) (hqp : q ≤ p) {u : ℝ} (hu : 0 < u) (hu₁ : u < 1)
    (hq : u ≤ (q : ℝ)) (hcdf : u ≤ cdf D ((q : ℝ)/2)) :
    (∫ z, (Path.partner D p z)^2 ∂Path.branchLaw D t) ≤ earlierSquareEnvelope D u t := by
  unfold earlierSquareEnvelope
  split_ifs with h
  · let a := Energy.levelMidpoint q
    have hta : t ≤ a := by
      by_contra hn
      have hlt : (q : ℝ)/2 ≤ (t : ℝ) := (lt_of_not_ge hn).le
      have huSq : u^2 < u := by nlinarith only [mul_pos hu (sub_pos.mpr hu₁)]
      exact (not_le_of_gt huSq) ((hcdf.trans (Paper.parisiCDF_monotone _ hlt)).trans h)
    have hap : a < p := (half_lt_self (hu.trans_le hq)).trans_le hqp
    let M := clockMass D.N D.β D.ρ
    have hM : 0 < M := Energy.clockMass_pos D ht
    have hgap : u/2 ≤ (p : ℝ) - (a : ℝ) := by
      have hqp' : (q : ℝ) ≤ (p : ℝ) := hqp
      change u/2 ≤ (p : ℝ) - (q : ℝ)/2
      linarith only [hq, hqp']
    have hclock : M*u^3/2 ≤ elapsedClock D a p := by
      calc
        _ = M*u^2*(u/2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hgap (mul_nonneg hM.le (sq_nonneg u))).trans
          (Energy.elapsedClock_lower D ht hu.le a p hap.le hcdf)
    refine (Path.retainedExterior_prediction_delayed hN ht hta hap).trans ?_
    calc
      _ ≤ 8640 / (M*u^3/2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hclock
      _ = 17280 / (M*u^3) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · exact (Energy.retainedExterior_prediction_sq D hN ht htp.le).trans
      (by linarith only [(Energy.physicalThermalSquare_mem D t).1])

section RouteGeometry

variable {X : Type}

mutual
  private theorem forward_step (σ : Times) (z : X) (u a : Level) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps z u a T) (hT : (T.retimeClocks σ).forward (σ a))
      (ha : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨(show σ a < σ u from ha.1).le, trivial, trivial, trivial⟩
    | fork q P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨r, hr, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forward_step_forest σ z u q P hr hT.2 ha⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨(show σ a < σ u from ha.1).le,
          ⟨(show σ u < σ q from ha.2).le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forward_step_forest (σ : Times) (z : X) (u a : Level) (P : CompactForest X)
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps z u a P) (hP : (P.retimeClocks σ).forward (σ a))
      (ha : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
      · exact ⟨forward_step σ z u a T hr hP.1 ha, hP.2⟩
      · exact ⟨hP.1, forward_step_forest σ z u a P hr hP.2 ha⟩
  termination_by structural P
end

private theorem forward_route (σ : Times) {a : Level} {l : List (X × Level)} {T : CompactTree X}
    {R : Route X} (hR : R ∈ routes a l T) (hT : (T.retimeClocks σ).forward (σ a)) (h : R.allowed σ) :
    (R.tree.retimeClocks σ).forward (σ a) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons zu l ih =>
    obtain ⟨z,u⟩ := zu
    rw [routes] at hR
    obtain ⟨s,hs,hmap⟩ := List.mem_flatMap.mp hR
    obtain ⟨R,hnext,rfl⟩ := List.mem_map.mp hmap
    exact ih (R := R) hnext (forward_step σ z u a T hs hT (h _ (List.mem_cons_self ..)))
      (fun r hmem => h r (List.mem_cons_of_mem _ hmem))

mutual
  private theorem old_step_level {x y z : X} (u a : Level) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps z u a T)
      (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hxz : x ≠ z) (hyz : y ≠ z) :
      s.result.sharedLevel x y = T.sharedLevel x y := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rfl
      · exact ite_eq_left ⟨hx,hy⟩
    | fork q P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨r,hr,rfl⟩ | rfl | rfl
      · exact old_forest_level u q q P hr hxz hyz
      · simp [sharedLevel, sharedLevelForest, twig, labels, hxz]
      · exact ite_eq_left ⟨hx,hy⟩
  termination_by structural T

  private theorem old_forest_level {x y z : X} (u a q : Level) (P : CompactForest X)
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps z u a P) (hxz : x ≠ z) (hyz : y ≠ z) :
      sharedLevelForest x y q s.result = sharedLevelForest x y q P := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
      · simp only [Step.map, sharedLevelForest, step_names z u a T hr, Multiset.mem_cons, hxz, hyz, false_or]
        split_ifs with hb
        · exact old_step_level u a T hr hb.1 hb.2 hxz hyz
        · rfl
      · simp only [Step.map, sharedLevelForest, old_forest_level u a q P hr hxz hyz]
  termination_by structural P
end

private theorem old_route_level {x y : X} {a : Level} {l : List (X × Level)} {T : CompactTree X}
    {R : Route X} (hR : R ∈ routes a l T) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hxy : ∀ z ∈ l, x ≠ z.1 ∧ y ≠ z.1) : R.tree.sharedLevel x y = T.sharedLevel x y := by
  induction l generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    rfl
  | cons zu l ih =>
    obtain ⟨z,u⟩ := zu
    rw [routes] at hR
    obtain ⟨s,hs,hmap⟩ := List.mem_flatMap.mp hR
    obtain ⟨R,hnext,rfl⟩ := List.mem_map.mp hmap
    have hhead := hxy _ (List.mem_cons_self ..)
    have hnames := step_names z u a T hs
    exact (ih hnext (hnames ▸ Multiset.mem_cons_of_mem hx) (hnames ▸ Multiset.mem_cons_of_mem hy)
      (fun r hmem => hxy r (List.mem_cons_of_mem _ hmem))).trans (old_step_level u a T hs hx hy hhead.1 hhead.2)

mutual
  private theorem below_of_retime (σ : Times) (T : CompactTree X) (a : Level) (x : X) (W : Prop)
      (h : Below (σ a) x W (T.retimeClocks σ)) : Below a x W T := by
    cases T with
    | leaf _ => trivial
    | fork q P =>
      exact ⟨fun e => (CompactForest.retime_labels σ P ▸ h.1 (congrArg σ e)),
        below_forest_of_retime σ P a x W h.2⟩
  termination_by structural T

  private theorem below_forest_of_retime (σ : Times) (P : CompactForest X) (a : Level) (x : X) (W : Prop)
      (h : BelowForest (σ a) x W (P.retimeClocks σ)) : BelowForest a x W P := by
    cases P with
    | nil => trivial
    | cons T P =>
      exact ⟨below_of_retime σ T a x W h.1, below_forest_of_retime σ P a x W h.2⟩
  termination_by structural P
end

private theorem forest_separated {P : CompactForest X} {x y : X}
    (h : ∀ T ∈ P.trees, ¬(x ∈ T.labels ∧ y ∈ T.labels)) : separatedAtFork x y P := by
  cases P with
  | nil => trivial
  | cons T P =>
    exact ⟨h T (List.mem_cons_self ..), forest_separated (fun U hU => h U (List.mem_cons_of_mem _ hU))⟩
termination_by structural P

private theorem separated_retime (σ : Times) (P : CompactForest X) {x y : X}
    (h : separatedAtFork x y P) : separatedAtFork x y (P.retimeClocks σ) := by
  cases P with
  | nil => trivial
  | cons T P =>
    change ¬(x ∈ (T.retimeClocks σ).labels ∧ y ∈ (T.retimeClocks σ).labels) ∧ _
    rw [CompactTree.retime_labels]
    exact ⟨h.1, separated_retime σ P h.2⟩
termination_by structural P

private theorem exterior_level (S : Spine X) (T : CompactTree X) (a : Level) {x y : X}
    (hn : (S.plug T).labels.Nodup) (hx : x ∈ S.labels) (hy : y ∈ T.labels) :
    (S.plug T).sharedLevel x y = exteriorDeparture a S x := by
  induction S generalizing a with
  | hole => simp [Spine.labels] at hx
  | fork q L S R ih =>
    let U := S.plug T
    have hySide := (Spine.fork q L S R).omitsOutside_of_plug_nodup T hn hy
    have hyU := S.mem_plug T hy
    simp only [Spine.plug, labels, Spine.append_labels, forestLabels] at hn
    obtain ⟨_,hnUR,hdis⟩ := Multiset.nodup_add.mp hn
    obtain ⟨hnU,_,hdis'⟩ := Multiset.nodup_add.mp hnUR
    have hL : ¬(x ∈ forestLabels L ∧ y ∈ forestLabels L) := fun h => hySide.1 h.2
    have hR : ¬(x ∈ forestLabels R ∧ y ∈ forestLabels R) := fun h => hySide.2.2 h.2
    simp only [Spine.plug, sharedLevel, Rearranged.append_level, Rearranged.skip _ hL, sharedLevelForest,
      exteriorDeparture]
    by_cases hExt : x ∈ forestLabels L ∨ x ∈ forestLabels R
    · have hOut : x ∉ U.labels := by
        intro hxU
        rcases hExt with hl | hr
        · exact Multiset.disjoint_left.mp hdis hl (Multiset.mem_add.mpr (.inl hxU))
        · exact Multiset.disjoint_left.mp hdis' hxU hr
      rw [ite_eq_left hExt, ite_eq_right (fun h => hOut h.1), Rearranged.skip _ hR]
    · have hxS : x ∈ S.labels := by
        simpa only [Spine.labels, Multiset.mem_add, (not_or.mp hExt).1, (not_or.mp hExt).2,
          false_or, or_false] using hx
      have hxU : x ∈ U.labels := by
        change x ∈ (S.plug T).labels
        rw [Spine.plug_labels]
        exact Multiset.mem_add.mpr (.inl hxS)
      rw [ite_eq_right hExt, ite_eq_left ⟨hxU, hyU⟩]
      exact ih q hnU hxS

end RouteGeometry

open ShortOrderedData

private abbrev MixName := Name Label

local instance (priority := 2000) : DecidableEq MixName := Classical.decEq _

private def pastLabel (b : Bool) : MixName := .inl (e (some 0,b))

private def residualLabel (m : Mix) (b : Bool) : MixName :=
  if m.aug then .inl (.inr b) else mark m.j b

private theorem pastLabel_projected (i : ℕ) (b : Bool) :
    pastLabel b ∈ projectedNames e chosen i := by
  simp only [projectedNames, Finset.mem_union, Finset.mem_map]
  exact .inl ⟨(some 0,b), by simp [chosen], rfl⟩

private theorem projectedLabel_cases (i : ℕ) {x : MixName} (hx : x ∈ projectedNames e chosen i) :
    (∃ b, x = pastLabel b) ∨ (∃ b, x = mark i b) := by
  simp only [projectedNames, Finset.mem_union, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ⟨⟨j,b⟩,hj,rfl⟩ | h
  ·
    cases j with
    | none => simp [chosen] at hj
    | some j => exact .inl ⟨b, congrArg (fun r : Fin 1 => (Sum.inl (e (some r,b)) : MixName))
        (Subsingleton.elim j 0)⟩
  · rcases h with he | he
    · exact .inr ⟨false,he⟩
    · exact .inr ⟨true,he⟩

private theorem mark_projected (i : ℕ) (b : Bool) : mark (O := Label) i b ∈ projectedNames e chosen i := by
  simp only [projectedNames, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  cases b
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private abbrev forkNames {X : Type} {n : ℕ} (S : Spine X) (p : Level) (P : CompactForest X)
    (z : Spine.ForkSample n S P) : X → Configuration n :=
  readName (S.continuationShape (.fork p P)) (S.readFork p P z)

private theorem forkNames_side {X : Type} {n : ℕ} (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) {x : X} (h : x ∈ S.labels)
    (z : Spine.ForkSample n S P) :
    forkNames S p P z x = S.readSide z.2.1 x := by
  have hM : (shapeLabels (S.continuationShape (.fork p P))).count x ≤ 1 := by
    rw [Spine.continuationShape_labels]
    exact (Multiset.count_eq_one_of_mem hn (by rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl h))).le
  exact readName_leftChild _ _ _ x (by simpa only [shapeLabels, S.sideShape_labels] using h) hM

private theorem forkNames_active {X : Type} {n : ℕ} (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) {x : X} (h : x ∈ forestLabels P)
    (z : Spine.ForkSample n S P) :
    forkNames S p P z x = Spine.readForkChild P z.2.2 x := by
  have hM : (shapeLabels (S.continuationShape (.fork p P))).count x ≤ 1 := by
    rw [Spine.continuationShape_labels]
    exact (Multiset.count_eq_one_of_mem hn (S.mem_plug (.fork p P) h)).le
  apply readName_rightChild _ _ _ x _ hM
  rw [← labels_realize _ (shapeOf (.fork p P)).2, realize_shapeOf]
  exact h

private theorem namedEval_fork {X : Type} (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (p : Level)
    (P : CompactForest X) (hn : (S.plug (.fork p P)).labels.Nodup)
    (hS : S.ordered 0) (hp : S.cut 0 ≤ p) (F : (X → Configuration D.N) → ℝ) :
    (S.plug (.fork p P)).namedEval (trialCompleted D ht) D.profile.val D.s F =
      ∫ z, F (forkNames S p P z) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  let A : Finset X := ⟨(S.plug (.fork p P)).labels, hn⟩
  have hc (x : X) (hx : x ∈ A) : (S.plug (.fork p P)).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn hx
  have hL : shapeLabels (shapeOf (S.plug (.fork p P))).1 = A.val := by
    rw [← labels_realize _ (shapeOf (S.plug (.fork p P))).2, realize_shapeOf]
  have hR : shapeLabels (S.continuationShape (.fork p P)) = A.val := S.continuationShape_labels _
  unfold CompactTree.namedEval
  simpa only [Rearranged.complete_read hL, Rearranged.complete_read hR] using
    S.namedFork_integral (trialCompleted D ht) D.profile.val D.s hS hp P A
      (fun w => F (Rearranged.extend w)) hc

private theorem fork_label_count {X : Type} (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) {x : X} (h : x ∈ forestLabels P) :
    (forestShapeLabels (forestShapeOf P).1).count x = 1 := by
  have hc := Multiset.count_eq_one_of_mem hn (S.mem_plug (.fork p P) h)
  rw [Spine.plug_labels, Multiset.count_add] at hc
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
  have hx := Multiset.count_pos.mpr h
  change S.labels.count x + (forestLabels P).count x = 1 at hc
  omega

private abbrev stemClip {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (m : Mix)
    (S : Spine MixName) (z : Spine.SideOutcome d.D.N S) : ℝ :=
  centeredPairClipAt d.D d.H m.q (S.readSide z (pastLabel false)) (S.readSide z (pastLabel true))

private theorem row_read {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (m : Mix)
    (S : Spine MixName) (P : CompactForest MixName) (t : Level)
    (hF : (S.plug (.fork m.p P)).forward 0) (hn : (S.plug (.fork m.p P)).labels.Nodup)
    (hOld : ∀ b, pastLabel b ∈ S.labels) (ha : Sum.inl a ∈ forestLabels P)
    (hI : ∀ b, mark m.i b ∈ (S.plug (.fork m.p P)).labels)
    (hS : (S.plug (.fork m.p P)).sharedLevel (mark m.i false) (mark m.i true) = t)
    (hSep : ¬(S.plug (.fork m.p P)).shareLeaf (mark m.i false) (mark m.i true))
    (hCur : ∀ b, residualLabel m b ∈ forestLabels P)
    (hJ : m.aug = false → (S.plug (.fork m.p P)).sharedLevel (mark m.j false) (mark m.j true) = m.p)
    (hJS : m.aug = false → ¬(S.plug (.fork m.p P)).shareLeaf (mark m.j false) (mark m.j true)) :
    let U := S.plug (.fork m.p P)
    d.Mrow m U = projectedScalarFactor d.D a b m.i m.j U *
      (∫ z, (stemClip d m S z.2.1 *
        centeredDrawOverlap d.D t (forkNames S m.p P z (mark m.i false), forkNames S m.p P z (mark m.i true))) *
        forkResidual d.D d.f.ht.1 m.p P (residualLabel m false) (residualLabel m true) (z.1,z.2.2)
        ∂S.forkLaw (trialCompleted d.D d.f.ht.1) d.D.profile.val d.D.s m.p P) := by
  intro U
  let D := d.D
  let ht := d.f.ht.1
  let Ω := Spine.ForkSample D.N S P
  let μ := S.forkLaw (trialCompleted D ht) D.profile.val D.s m.p P
  let I : Ω → ℝ := fun z =>
    centeredDrawOverlap D t (forkNames S m.p P z (mark m.i false), forkNames S m.p P z (mark m.i true))
  let J : Ω → ℝ := fun z =>
    forkPairTest D m.p (forestShapeOf P).1 (residualLabel m false) (residualLabel m true) z.2.2
  let G := d.Mtest m
  let H := stemClip d m S
  let B := anchorPredictor D ht m.p
  let A := projectedNames e chosen m.i
  have hClock := (S.clockOrdered_plug 0 (.fork m.p P)).mp hF
  have hFl (w : MixName → Configuration D.N) : markedFluctuation D m.i U w =
      centeredDrawOverlap D t (w (mark m.i false),w (mark m.i true)) := by
    simp only [U, markedFluctuation, ite_eq_right hSep, hS, atPair, centeredDrawOverlap]
  have hClip (w : MixName → Configuration D.N) :
      G (old w) = centeredPairClipAt D d.H m.q (w (pastLabel false)) (w (pastLabel true)) := rfl
  have hH (z : Ω) : G (old (forkNames S m.p P z)) = H z.2.1 := by
    rw [hClip, forkNames_side S m.p P hn (hOld false), forkNames_side S m.p P hn (hOld true)]
  have hJread (z : Ω) :
      centeredDrawOverlap D m.p (forkNames S m.p P z (residualLabel m false),
        forkNames S m.p P z (residualLabel m true)) = J z := by
    rw [forkNames_active S m.p P hn (hCur false), forkNames_active S m.p P hn (hCur true)]
    rfl
  have hFull :
      clippedProductMoment D ht D.profile.val
        (if m.aug then augmentedMixedTest D G m.p (.inr false) (.inr true) else G)
        (if m.aug then {m.i} else {m.i,m.j}) U = ∫ z, (H z.2.1 * I z) * J z ∂μ := by
    rw [clippedProductMoment_eq D ht _ _ U hF, productMoment, namedEval_fork D ht S m.p P hn hClock.1 hClock.2.2.1]
    apply integral_congr_ae (.of_forall fun z => ?_)
    cases hv : m.aug with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [Finset.prod_insert (by simpa using m.neq), Finset.prod_singleton, hFl, hH]
      have haux : markedFluctuation D m.j U (forkNames S m.p P z) = J z := by
        simpa only [U, markedFluctuation, ite_eq_right (hJS hv), hJ hv, atPair, centeredDrawOverlap,
          residualLabel, hv, Bool.false_eq_true, ite_false] using hJread z
      rw [haux]
      exact (mul_assoc _ _ _).symm
    | true =>
      simp only [ite_true, Finset.prod_singleton, augmentedMixedTest, hFl, hH]
      have haux : centeredDrawOverlap D m.p
          (old (forkNames S m.p P z) (.inr false), old (forkNames S m.p P z) (.inr true)) = J z := by
        simpa only [residualLabel, hv, ite_true] using hJread z
      rw [haux]
      change (H z.2.1 * J z) * I z = (H z.2.1 * I z) * J z
      ring
  have hA (x : MixName) (hx : x ∈ A) : U.labels.count x = 1 := by
    apply Multiset.count_eq_one_of_mem hn
    rcases projectedLabel_cases m.i hx with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rw [Spine.plug_labels]
      exact Multiset.mem_add.mpr (.inl (hOld b))
    · exact hI b
  have hB : Measurable[anisotropicBrownianFiltration D.N (m.p : ℝ).toNNReal] B :=
    (nativePairRead_measurable D ht m.p _).comp
      (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val m.p)
  have hProj : mixedProjectedMoment D ht G m.p a m.i A U =
      ∫ z, B z.1 * (H z.2.1 * I z) ∂μ := by
    unfold mixedProjectedMoment
    rw [clippedAnchorNamed_eq _ _ _ _ U hF _ _ _ hn (S.mem_plug (.fork m.p P) ha),
      CompactTree.anchoredNamed_at_fork _ _ _ S m.p P _ ha hF hn A _ hA B hB (anchorPredictor_bound D ht m.p)]
    apply integral_congr_ae (.of_forall fun z => ?_)
    let w := readNames A (S.continuationShape (.fork m.p P)) (S.readFork m.p P z)
    change B z.1 * mixedProjectedTest D G m.i A U w = B z.1 * (H z.2.1 * I z)
    rw [mixedProjectedTest, hFl, hClip, read_mem _ (pastLabel_projected m.i false),
      read_mem _ (pastLabel_projected m.i true), read_mem _ (mark_projected m.i false),
      read_mem _ (mark_projected m.i true)]
    change B z.1 * (G (old (forkNames S m.p P z)) * I z) = _
    rw [hH]
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s m.p P
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let F (v : Spine.SideOutcome D.N S × Spine.ForkOutcome D.N P) :=
    H v.1 * I (default,v)
  have he (z : Ω) : F z.2 = H z.2.1 * I z := rfl
  have hF' : MemLp (fun z : Ω => F z.2) ⊤ μ := bounded_memLp
    ((measurable_of_finite F).comp measurable_snd) (C := ∑ v, ‖F v‖)
    (fun z => Finset.single_le_sum (fun v _ => norm_nonneg (F v)) (Finset.mem_univ z.2))
  have hJ' : MemLp (fun z : Ω => J z) ⊤ μ :=
    bounded_memLp ((measurable_of_finite (forkPairTest D m.p (forestShapeOf P).1
      (residualLabel m false) (residualLabel m true))).comp measurable_snd.snd)
      (fun z => centeredDrawOverlap_bound D m.p _)
  have hB' : MemLp (fun z : Ω => B z.1) ⊤ μ :=
    bounded_memLp ((anchorPredictor_measurable D ht m.p).comp measurable_fst)
      (fun z => anchorPredictor_bound D ht m.p z.1)
  have hi₁ : MemLp (fun z : Ω => (F z.2) * J z) ⊤ μ := hF'.fun_mul hJ'
  have hi₂ : MemLp (fun z : Ω => B z.1 * F z.2) ⊤ μ := hB'.fun_mul hF'
  unfold ShortOrderedData.Mrow mixedRowCharge mixedProjectedCharge
  change projectedScalarFactor D a b m.i m.j U * _ -
    projectedScalarFactor D a b m.i m.j U * mixedProjectedMoment D ht G m.p a m.i A U = _
  rw [hFull, hProj, ← mul_sub]
  congr 1
  simp only [← he]
  rw [← integral_sub (hi₁.integrable le_top) (hi₂.integrable le_top)]
  apply integral_congr_ae (.of_forall fun z => ?_)
  change F z.2 * J z - B z.1 * F z.2 = F z.2 * (J z - B z.1)
  ring

private theorem centeredDrawOverlap_swap (D : Trial) (t : Level) (σ τ : Configuration D.N) :
    centeredDrawOverlap D t (σ,τ) = centeredDrawOverlap D t (τ,σ) := by
  unfold centeredDrawOverlap
  rw [← Path.spin_overlap D σ τ, ← Path.spin_overlap D τ σ, real_inner_comm]

private theorem row_price {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (m : Mix)
    (S : Spine MixName) (P : CompactForest MixName) {t : Level} (htp : t < m.p)
    (hN : 2 ≤ d.D.N) (hH : 0 ≤ d.H)
    (hF : (S.plug (.fork m.p P)).forward 0) (hn : (S.plug (.fork m.p P)).labels.Nodup)
    (hOld : ∀ b, pastLabel b ∈ S.labels) (ha : Sum.inl a ∈ forestLabels P)
    (hI : ∀ b, mark m.i b ∈ (S.plug (.fork m.p P)).labels)
    (hS : (S.plug (.fork m.p P)).sharedLevel (mark m.i false) (mark m.i true) = t)
    (hCur : ∀ b, residualLabel m b ∈ forestLabels P)
    (hSep : separatedAtFork (residualLabel m false) (residualLabel m true) P)
    (hJ : m.aug = false → (S.plug (.fork m.p P)).sharedLevel (mark m.j false) (mark m.j true) = m.p)
    (hJS : m.aug = false → ¬(S.plug (.fork m.p P)).shareLeaf (mark m.j false) (mark m.j true))
    {E : ℝ} (hE : (∫ z, (Path.partner d.D m.p z)^2 ∂Path.branchLaw d.D t) ≤ E) :
    |d.Mrow m (S.plug (.fork m.p P))| ≤
      12*d.H*Real.sqrt (d.T m.p)*Real.sqrt E := by
  let U := S.plug (.fork m.p P)
  let D := d.D
  let ht := d.f.ht.1
  let H := stemClip d m S
  let Ω := Spine.ForkSample D.N S P
  let μ := S.forkLaw (trialCompleted D ht) D.profile.val D.s m.p P
  let c := residualLabel m false
  let f := residualLabel m true
  let Y : Ω → ℝ := fun z => forkResidual D ht m.p P c f (z.1,z.2.2)
  let I : Ω → ℝ := fun z => centeredDrawOverlap D t
    (forkNames S m.p P z (mark m.i false), forkNames S m.p P z (mark m.i true))
  have hClock := (S.clockOrdered_plug 0 (.fork m.p P)).mp hF
  have hP : P.forward m.p := hClock.2.2.2
  have hCp : (CompactTree.fork m.p P).forward m.p := ⟨le_rfl, hP⟩
  have hiSep : ¬U.shareLeaf (mark m.i false) (mark m.i true) := by
    intro h
    exact (ne_of_lt (htp.trans_le m.p.property.2))
      (hS.symm.trans (U.sharedLevel_eq_one_of_share _ _ hn h))
  have hc := fork_label_count S m.p P hn (hCur false)
  have hf := fork_label_count S m.p P hn (hCur true)
  have hHB (z) : ‖H z‖ ≤ 2*d.H :=
    (Real.norm_eq_abs _).trans_le (centeredPairClipAt_bound D hH m.q _ _)
  have hnS : (S.labels + forestLabels P).Nodup := by
    rwa [Spine.plug_labels] at hn
  have hOutside (b : Bool) (hh : mark m.i b ∉ forestLabels P) : mark m.i b ∈ S.labels := by
    have h := hI b
    rw [Spine.plug_labels] at h
    exact (Multiset.mem_add.mp h).resolve_right hh
  have hnotBoth (h₁ : mark m.i false ∈ forestLabels P) (h₂ : mark m.i true ∈ forestLabels P) : False := by
    have he := S.level_in_plug (.fork m.p P) hn h₁ h₂
    rw [hS] at he
    exact (not_le_of_gt htp) (he ▸ forward_sharedLevel_le (.fork m.p P) m.p hCp (mark m.i false) (mark m.i true))
  have hCross (b : Bool) (hx : mark m.i b ∈ S.labels) (hy : mark m.i (!b) ∈ forestLabels P) :
      |∫ z, (H z.2.1 * I z)*Y z ∂μ| ≤ 2*d.H*Real.sqrt (d.T m.p)*Real.sqrt E := by
    let x : MixName := mark m.i b
    let y : MixName := mark m.i (!b)
    have hxC : S.labels.count x = 1 := Multiset.count_eq_one_of_mem (Multiset.nodup_add.mp hnS).1 hx
    have hyC := fork_label_count S m.p P hn hy
    have ht' : U.sharedLevel x y = t := by
      cases b
      · exact hS
      · rw [CompactTree.sharedLevel_symm]
        exact hS
    have hDep : exteriorDeparture 0 S x = t :=
      (exterior_level S (.fork m.p P) 0 hn hx hy).symm.trans ht'
    have he (z : Ω) : I z = centeredDrawOverlap D t (S.readSide z.2.1 x, Spine.readForkChild P z.2.2 y) := by
      cases b
      · unfold I
        exact congrArg₂ (fun σ τ => centeredDrawOverlap D t (σ,τ))
          (forkNames_side S m.p P hn hx z) (forkNames_active S m.p P hn hy z)
      · unfold I
        rw [centeredDrawOverlap_swap]
        exact congrArg₂ (fun σ τ => centeredDrawOverlap D t (σ,τ))
          (forkNames_side S m.p P hn hx z) (forkNames_active S m.p P hn hy z)
    simp only [he]
    exact fork_earlier_price D hN ht S P x y c f htp.le hClock.2.1 hP hSep hc hf
      hxC hyC hDep H (mul_nonneg (by norm_num) hH) hHB hE
  have hPhys : |∫ z, (H z.2.1 * I z)*Y z ∂μ| ≤ 2*d.H*Real.sqrt (d.T m.p)*Real.sqrt E := by
    by_cases h₁ : mark m.i false ∈ forestLabels P
    · exact hCross true (hOutside true (hnotBoth h₁)) h₁
    by_cases h₂ : mark m.i true ∈ forestLabels P
    · exact hCross false (hOutside false h₁) h₂
    let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
    let V (z : Spine.SideOutcome D.N S) :=
      H z * centeredDrawOverlap D t (S.readSide z (mark m.i false), S.readSide z (mark m.i true))
    have he (z : Ω) : H z.2.1 * I z = V z.2.1 := by
      unfold I V
      rw [forkNames_side S m.p P hn (hOutside false h₁), forkNames_side S m.p P hn (hOutside true h₂)]
    simp only [he]
    have hz : (∫ z : Ω, V z.2.1 * Y z ∂μ) = 0 :=
      S.forkResidual_known_integral_zero D ht m.p P hP c f hSep hc hf
        (fun z => V z.2) ((measurable_of_finite V).comp measurable_snd)
        (fun z => (norm_mul _ _).trans_le (mul_le_mul (hHB z.2)
          (centeredDrawOverlap_bound D t _) (norm_nonneg _) (mul_nonneg (by norm_num) hH)))
    rw [hz, abs_zero]
    positivity
  rw [row_read d m S P t hF hn hOld ha hI hS hiSep hCur hJ hJS, abs_mul]
  calc
    _ ≤ 6 * (2*d.H*Real.sqrt (d.T m.p)*Real.sqrt E) := by
      apply mul_le_mul _ hPhys (abs_nonneg _) (by norm_num)
      exact (Real.norm_eq_abs _).symm.trans_le (projectedScalarFactor_bound D a b m.i m.j U)
    _ = _ := by ring

private abbrev addedLabel (b : Bool) : MixName := .inl (.inr b)

private def mixObservations (m : Mix) : Observations MixName :=
  (m.q,pastLabel false,pastLabel true) ::
    (if m.aug then [(m.p,addedLabel false,addedLabel true)] else [])

private theorem frame_tree (m : Mix) (r : Level) :
    m.frame.treeAt r = combTree (.inl a) (.inl b) r (mixObservations m) := by
  rw [m.eq]
  cases h : m.aug <;>
    simp [h, mixObservations, jointAugment, past, jointPast, List.ofFn_succ, List.ofFn_zero,
      renameObservations, renameObserved, pastLabel]

private theorem local_levels {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) {k : ℕ}
    {q p : Level} (h : d.Local k q p) :
    q < p ∧ p < 1 := by
  have he : List.Pairwise (· < ·) [q,p] ∧
      ∀ r ∈ [q,p], r ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    simpa only [jointDomain, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero,
      Matrix.cons_val_zero, List.cons_append, List.nil_append] using h.strict
  exact ⟨List.rel_of_pairwise_cons he.1 (by simp), (he.2 p (by simp)).1.2⟩

private theorem frame_forward (m : Mix) (hqp : m.q ≤ m.p) :
    (m.frame.treeAt m.p).forward 0 := by
  rw [frame_tree]
  by_cases h : m.aug = true
  · rw [mixObservations, ite_eq_left h]
    exact ⟨m.q.property.1, trivial, trivial,
      ⟨hqp, trivial, trivial, ⟨le_rfl, trivial, trivial, trivial⟩, trivial⟩, trivial⟩
  · rw [mixObservations, ite_eq_right h]
    exact ⟨m.q.property.1, trivial, trivial, ⟨hqp, trivial, trivial, trivial⟩, trivial⟩

private theorem frame_labels (m : Mix) : m.frame.tree.labels =
    (↑(if m.aug then [pastLabel false,pastLabel true,addedLabel false,addedLabel true,.inl a,.inl b]
      else [pastLabel false,pastLabel true,.inl a,.inl b]) : Multiset MixName) := by
  rw [← CompactTree.retime_labels m.start m.frame.tree]
  change (m.frame.treeAt m.p).labels = _
  rw [frame_tree]
  by_cases h : m.aug = true
  · simp only [mixObservations, ite_eq_left h]
    rfl
  · simp only [mixObservations, ite_eq_right h]
    rfl

private theorem route_labels_nodup (m : Mix) {R : Route MixName} (hR : R ∈ m.panels) :
    R.tree.labels.Nodup := by
  rw [route_names hR, m.frame.fresh, frame_labels, ← Multiset.coe_add]
  apply Multiset.coe_nodup.mpr
  cases m.aug <;> simp [marks, mark, pastLabel, a, b, e, jointInclusion, m.neq]

private theorem route_mark_mem (m : Mix) {R : Route MixName} (hR : R ∈ m.panels) (b : Bool) :
    mark m.i b ∈ R.tree.labels := by
  rw [route_names hR, m.frame.fresh]
  apply Multiset.mem_add.mpr
  left
  cases b <;> simp [marks]

private theorem route_old_mem (m : Mix) {R : Route MixName} (hR : R ∈ m.panels)
    {x : MixName} (hx : x ∈ m.frame.tree.labels) : x ∈ R.tree.labels := by
  rw [route_names hR]
  exact Multiset.mem_add.mpr (.inr hx)

private theorem pastLabel_mem (m : Mix) (b : Bool) : pastLabel b ∈ m.frame.tree.labels := by
  rw [frame_labels]
  cases m.aug <;> cases b <;> simp

private theorem frame_anchor_mem (m : Mix) : Sum.inl a ∈ m.frame.tree.labels := by
  rw [frame_labels]
  cases m.aug <;> simp

private theorem frame_aux_mem (m : Mix) (ha : m.aug = true) (b : Bool) :
    addedLabel b ∈ m.frame.tree.labels := by
  rw [frame_labels]
  cases b <;> simp [ha]

private theorem slots_new (m : Mix) {R : Route MixName} (hR : R ∈ m.panels) {z : Level}
    (hz : z ∈ R.freeSlots) : z ∉ m.frame.tree.forkNodes ∧ z ≠ m.frame.entrance ∧ z ≠ 1 := by
  have hm := (freeSlots_sub hR).subset hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  exact ⟨(m.frame.unused.2 _ hw).2, (m.frame.unused.2 _ hw).1,
    fun e => m.frame.top_preserved (e ▸ hm)⟩

private theorem old_label_not_inserted (m : Mix) (z : Label) {w : MixName × Level}
    (hw : w ∈ m.frame.slots) : (Sum.inl z : MixName) ≠ w.1 := by
  intro he
  have hm : w.1 ∈ m.frame.slots.map Prod.fst := List.mem_map_of_mem hw
  rw [m.frame.fresh, ← he] at hm
  simp [marks, mark] at hm

private abbrev currentSlot (m : Mix) : Level :=
  if m.aug then m.frame.tree.sharedLevel (addedLabel false) (addedLabel true) else m.frame.vertex

private theorem currentSlot_at_one (m : Mix) :
    Function.update m.frame.clocks m.frame.vertex 1 (currentSlot m) =
      if m.aug then m.p else 1 := by
  let ρ := Function.update m.frame.clocks m.frame.vertex (1:Level)
  have hTop : ρ 1 = 1 := (Function.update_of_ne m.frame.top_ne _ _).trans m.frame.atTop
  by_cases hv : m.aug = true
  · simp only [currentSlot, ite_eq_left hv]
    change ρ (m.frame.tree.sharedLevel (addedLabel false) (addedLabel true)) = m.p
    rw [← CompactTree.retime_sharedLevel ρ hTop]
    change (m.frame.treeAt 1).sharedLevel (addedLabel false) (addedLabel true) = m.p
    rw [frame_tree]
    simp [mixObservations, hv, comb_cons, comb_empty, scalarPairTree, sharedLevel, sharedLevelForest,
      twig, labels, forestLabels, a, b, pastLabel, e, jointInclusion]
  · simp [currentSlot, hv]

private theorem currentSlot_mem (m : Mix) (hp : m.p < 1) : currentSlot m ∈ m.frame.tree.forkNodes := by
  by_cases hv : m.aug = true
  · have hn : currentSlot m ≠ 1 := by
      intro he
      have h := currentSlot_at_one m
      rw [he, Function.update_of_ne m.frame.top_ne, m.frame.atTop, ite_eq_left hv] at h
      exact (ne_of_lt hp) h.symm
    have h := sharedLevel_in_slots (addedLabel false) (addedLabel true) m.frame.tree
    exact (Finset.mem_insert.mp (by simpa only [currentSlot, ite_eq_left hv] using h : currentSlot m ∈
      insert 1 m.frame.tree.forkNodes)).resolve_left hn
  · simpa only [currentSlot, ite_eq_right hv] using m.frame.point

private theorem currentSlot_start (m : Mix) (hp : m.p < 1) : m.start (currentSlot m) = m.p := by
  by_cases hv : m.aug = true
  · have hh := currentSlot_at_one m
    rw [ite_eq_left hv] at hh
    have hne : currentSlot m ≠ m.frame.vertex := by
      intro he
      rw [he, Function.update_self] at hh
      exact (ne_of_lt hp) hh.symm
    rw [Function.update_of_ne hne] at hh
    exact (Function.update_of_ne hne _ _).trans hh
  · simp [currentSlot, hv]

private theorem base_below_current (m : Mix) : Below (currentSlot m) (.inl a) True m.frame.tree := by
  apply below_of_retime (Function.update m.frame.clocks m.frame.vertex 1)
  rw [currentSlot_at_one]
  change Below (if m.aug then m.p else 1) (.inl a) True (m.frame.treeAt 1)
  rw [frame_tree]
  exact comb_current _ _ _ _ _

private theorem base_past_outside (m : Mix) (hqp : m.q < m.p) (hp : m.p < 1) (b₀ : Bool) :
    Below (currentSlot m) (pastLabel b₀) False m.frame.tree := by
  apply below_of_retime (Function.update m.frame.clocks m.frame.vertex 1)
  rw [currentSlot_at_one]
  change Below (if m.aug then m.p else 1) (pastLabel b₀) False (m.frame.treeAt 1)
  rw [frame_tree]
  cases hv : m.aug <;> cases b₀ <;>
    simp [hv, mixObservations, comb_cons, comb_empty, scalarPairTree, Below, BelowForest,
      labels, forestLabels, twig, pastLabel, a, b, e, jointInclusion, ne_of_lt (hqp.trans hp), ne_of_lt hqp]

private theorem gate_marks (m : Mix) (R : Route MixName)
    (h : clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree ≠ 0) :
    R.tree.sharedLevel (mark m.j false) (mark m.j true) = m.frame.vertex := by
  by_contra he
  apply h
  simp only [mixedSplitGates, clockGateProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    clockGateFactor, hardClockGate, ite_eq_right he, Bool.false_eq_true, ite_false, ite_true, mul_one]
  split <;> simp

private theorem current_pair_symbol (m : Mix) {R : Route MixName} (hR : R ∈ m.panels)
    (hg : clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree ≠ 0) :
    (∀ b, residualLabel m b ∈ R.tree.labels) ∧
      R.tree.sharedLevel (residualLabel m false) (residualLabel m true) = currentSlot m := by
  by_cases hv : m.aug = true
  · have hm (b : Bool) := frame_aux_mem m hv b
    simp only [residualLabel, currentSlot, ite_eq_left hv]
    exact ⟨fun b => route_old_mem m hR (hm b), old_route_level hR (hm false) (hm true)
      (fun z hz => ⟨old_label_not_inserted m (.inr false) hz, old_label_not_inserted m (.inr true) hz⟩)⟩
  · simp only [residualLabel, currentSlot, ite_eq_right hv]
    refine ⟨fun b => ?_, gate_marks m R hg⟩
    rw [route_names hR, m.frame.fresh]
    apply Multiset.mem_add.mpr
    left
    cases b <;> simp [marks]

private theorem mix_factor_bound (D : Trial) (m : Mix) {R : Route MixName}
    (hR : R ∈ m.panels) (σ : Times) (hA : R.allowed σ) :
    ‖R.factor (.ofFree D.s (freeMeasure D)) σ‖ ≤ 130321 := by
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hf : ‖D.s‖ + (freeMeasure D).real univ = 1 := by
    rw [Real.norm_of_nonneg D.floorRange.1.le]
    exact freeMass D
  have hw : (CompactWeights.ofFree D.s (freeMeasure D)).Bounded 1 ((freeMeasure D).real univ) := by
    simpa only [hf] using CompactWeights.ofFree_bounded D.s (freeMeasure D)
  have hLen : m.frame.slots.length = 4 := by
    rw [← List.length_map (f := Prod.fst) (as := m.frame.slots), m.frame.fresh]
    rfl
  have hSize : m.frame.tree.size ≤ 9 := by
    rw [← CompactTree.retimeClocks_size m.start m.frame.tree]
    change (m.frame.treeAt m.p).size ≤ 9
    rw [frame_tree, comb_size]
    cases h : m.aug <;> simp [mixObservations, h]
  rw [R.factor_eq, ite_eq_left hA]
  have hb := route_coeff_bound hw hR σ
  rw [hLen] at hb
  refine hb.trans ?_
  have he : ((m.frame.tree.size + 2*4 : ℕ) : ℝ) ≤ 17 := by exact_mod_cast (show m.frame.tree.size + 2*4 ≤ 17 by omega)
  calc
    _ ≤ (19:ℝ)^4 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [he]
    _ = _ := by norm_num

private theorem route_fork (m : Mix) {R : Route MixName} (hR : R ∈ m.panels)
    (hqp : m.q < m.p) (hp : m.p < 1) (τ : Times) (hfix : m.fixed R τ)
    (hg : clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree ≠ 0) :
    ∃ (S : Spine MixName) (P : CompactForest MixName),
      R.tree.retimeClocks τ = S.plug (.fork m.p P) ∧
      (∀ b, pastLabel b ∈ S.labels) ∧ (Sum.inl a ∈ forestLabels P) ∧
      (∀ b, residualLabel m b ∈ forestLabels P) ∧
      separatedAtFork (residualLabel m false) (residualLabel m true) P ∧
      (m.aug = false → (S.plug (.fork m.p P)).sharedLevel (mark m.j false) (mark m.j true) = m.p) ∧
      (m.aug = false → ¬(S.plug (.fork m.p P)).shareLeaf (mark m.j false) (mark m.j true)) := by
  let x := residualLabel m false
  let y := residualLabel m true
  have hn := route_labels_nodup m hR
  have hRoster : ((↑(m.frame.slots.map Prod.fst) : Multiset MixName) + m.frame.tree.labels).Nodup := by
    rwa [← route_names hR]
  have hTop : τ 1 = 1 := by
    refine (hfix 1 (fun h => (slots_new m hR h).2.2 rfl)).trans ?_
    exact (Function.update_of_ne m.frame.top_ne _ _).trans m.frame.atTop
  have hClock : τ (currentSlot m) = m.p :=
    (hfix _ (fun h => (slots_new m hR h).1 (currentSlot_mem m hp))).trans (currentSlot_start m hp)
  obtain ⟨hCur,hSlot⟩ := current_pair_symbol m hR hg
  have hLevel : (R.tree.retimeClocks τ).sharedLevel x y = m.p := by
    rw [CompactTree.retime_sharedLevel τ hTop, hSlot, hClock]
  have hNon : ¬R.tree.shareLeaf x y := by
    intro h
    have he : (R.tree.retimeClocks τ).shareLeaf x y := by rwa [CompactTree.retime_shareLeaf]
    have hN' : (R.tree.retimeClocks τ).labels.Nodup := by rwa [CompactTree.retime_labels]
    exact (ne_of_lt hp) (hLevel.symm.trans
      ((R.tree.retimeClocks τ).sharedLevel_eq_one_of_share _ _ hN' he))
  obtain ⟨S₀,z,P₀,V,W,hShape,hV,hW,hne,hx,hy,hz⟩ :=
    R.tree.splitPair_fork hn (hCur false) (hCur true) hNon
  have hz' : z = currentSlot m := hz.symm.trans hSlot
  rw [hz'] at hShape
  let S := S₀.retimeClocks τ
  let P := P₀.retimeClocks τ
  have hShape' : R.tree.retimeClocks τ = S.plug (.fork m.p P) := by
    rw [hShape, Spine.retime_plug, CompactTree.retimeClocks, hClock]
  have hBase (b : Bool) : Below (currentSlot m) (pastLabel b) False R.tree :=
    route_below m.frame.unused hR hRoster (currentSlot_mem m hp) (pastLabel_mem m b)
      (base_past_outside m hqp hp b)
  have hOld (b : Bool) : pastLabel b ∈ S.labels := by
    have hi := route_old_mem m hR (pastLabel_mem m b)
    have hb := hBase b
    rw [hShape] at hi hb
    rw [show S.labels = S₀.labels from S₀.retime_labels τ]
    exact hb.exterior S₀ hi
  have ha : Sum.inl a ∈ forestLabels P := by
    have hb := route_below m.frame.unused hR hRoster (currentSlot_mem m hp) (frame_anchor_mem m) (base_below_current m)
    rw [hShape] at hb
    rw [show forestLabels P = forestLabels P₀ from CompactForest.retime_labels τ P₀]
    exact (hb.in_fork S₀).mpr trivial
  have hCur' (b : Bool) : residualLabel m b ∈ forestLabels P := by
    rw [show forestLabels P = forestLabels P₀ from CompactForest.retime_labels τ P₀]
    cases b
    · exact (CompactForest.label_mem_trees P₀ x).mpr ⟨V,hV,hx⟩
    · exact (CompactForest.label_mem_trees P₀ y).mpr ⟨W,hW,hy⟩
  have hnP : (forestLabels P₀).Nodup := by
    rw [hShape, Spine.plug_labels, Multiset.nodup_add] at hn
    exact hn.2.1
  have hSep : separatedAtFork x y P :=
    separated_retime τ P₀ (forest_separated fun A hA hh => hne
      ((CompactForest.unique_label_child hnP hV hA hx hh.1).trans
        (CompactForest.unique_label_child hnP hA hW hh.2 hy)))
  refine ⟨S,P,hShape',hOld,ha,hCur',hSep,?_,?_⟩
  · intro hv
    rw [hShape'] at hLevel
    simpa only [x, y, residualLabel, hv, Bool.false_eq_true, ite_false] using hLevel
  · intro hv
    have hh : ¬(R.tree.retimeClocks τ).shareLeaf x y := by rwa [CompactTree.retime_shareLeaf]
    rw [hShape'] at hh
    simpa only [x, y, residualLabel, hv, Bool.false_eq_true, ite_false] using hh

private theorem early_panel {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {k : ℕ} (hk : 2000000 ≤ k) (hgood : d.Good k)
    (m : Mix) (hlocal : d.Local k m.q m.p) (R : Route MixName) (hR : R ∈ m.panels)
    (hslot : m.slot R ∈ R.freeSlots) (σ : Times) (hfixed : m.fixed R σ) {t : Level} (htp : t < m.p) :
    |d.charge m R (Function.update σ (m.slot R) t)| ≤
      k*d.H*Real.sqrt (d.T m.p)*Real.sqrt (earlierSquareEnvelope d.D (d.u k) t) := by
  let τ := Function.update σ (m.slot R) t
  let w := CompactWeights.ofFree d.D.s d.ν
  let U := R.tree.retimeClocks τ
  let E := earlierSquareEnvelope d.D (d.u k) t
  let g := clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree
  have hN := hgood.geom.trial.1
  have hρ := d.f.ht.1
  have hH : 0 ≤ d.H := by
    change 0 ≤ rankWidth d.x.r d.x.A
    unfold rankWidth
    exact mul_nonneg (radius_pos d.D.positiveSize).le (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)
  obtain ⟨hqp,hp⟩ := local_levels d hlocal
  have hfix : m.fixed R τ := by
    intro z hz
    have he : z ≠ m.slot R := by
      intro he
      apply hz
      rwa [he]
    exact (Function.update_of_ne he _ _).trans (hfixed z hz)
  change |g * (R.factor w τ * d.Mrow m U)| ≤ k*d.H*Real.sqrt (d.T m.p)*Real.sqrt E
  by_cases hg : g = 0
  · rw [hg, zero_mul, abs_zero]
    positivity
  by_cases hAllow : R.allowed τ
  · have hTop : τ 1 = 1 :=
      (hfix 1 (fun h => (slots_new m hR h).2.2 rfl)).trans
        ((Function.update_of_ne m.frame.top_ne _ _).trans m.frame.atTop)
    have hEntrance : τ m.frame.entrance = 0 :=
      (hfix _ (fun h => (slots_new m hR h).2.1 rfl)).trans
        ((Function.update_of_ne m.frame.entrance_ne _ _).trans m.frame.atEntrance)
    have hRoot : m.frame.tree.retimeClocks τ = m.frame.treeAt m.p := by
      apply CompactTree.retime_congr_forkNodes
      exact fun z hz => hfix z (fun he => (slots_new m hR he).1 hz)
    have hF : U.forward 0 := by
      have hr : (m.frame.tree.retimeClocks τ).forward (τ m.frame.entrance) := by
        rw [hRoot, hEntrance]
        exact frame_forward m hqp.le
      simpa only [hEntrance] using forward_route τ hR hr hAllow
    have hNodup : U.labels.Nodup := by
      simpa only [U, CompactTree.retime_labels] using route_labels_nodup m hR
    have hMarks (b : Bool) : mark m.i b ∈ U.labels := by
      simpa only [U, CompactTree.retime_labels] using route_mark_mem m hR b
    have hSplit : U.sharedLevel (mark m.i false) (mark m.i true) = t := by
      change (R.tree.retimeClocks τ).sharedLevel (mark m.i false) (mark m.i true) = t
      rw [CompactTree.retime_sharedLevel τ hTop]
      exact Function.update_self _ _ _
    have hu : 0 < d.u k :=
      div_pos (SKUpper.Geometry.bandValue_pos d.D d.x.i) (by exact_mod_cast (show 0 < k by omega))
    have hu₁ : d.u k < 1 := hlocal.mid.1.trans_lt (show (m.q : ℝ) < 1 from hqp.trans hp)
    have hE : (∫ z, (Path.partner d.D m.p z)^2 ∂Path.branchLaw d.D t) ≤ E :=
      earlier_partner_bound d.D hN hρ htp hqp.le hu hu₁ hlocal.mid.1 hlocal.mid.2
    obtain ⟨S,P,hShape,hOld,ha,hCur,hSep,hJ,hJS⟩ := route_fork m hR hqp hp τ hfix hg
    change U = _ at hShape
    have hBound : |d.Mrow m U| ≤ 12*d.H*Real.sqrt (d.T m.p)*Real.sqrt E := by
      rw [hShape] at hF hNodup hMarks hSplit ⊢
      exact row_price d m S P htp hN hH hF hNodup hOld ha hMarks hSplit hCur hSep hJ hJS hE
    have hgBound : |g| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le
      (norm_clockGateProduct_le_one (hardClockGate_range _) _ _)
    have hWBound : |R.factor w τ| ≤ 130321 := (Real.norm_eq_abs _).symm.trans_le
      (mix_factor_bound d.D m hR τ hAllow)
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 1*(130321*(12*d.H*Real.sqrt (d.T m.p)*Real.sqrt E)) := by
        exact mul_le_mul hgBound (mul_le_mul hWBound hBound (abs_nonneg _) (by norm_num))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = (1563852:ℝ)*d.H*Real.sqrt (d.T m.p)*Real.sqrt E := by ring
      _ ≤ _ := by
        have hK : (1563852:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1563852 ≤ k by omega)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hH)
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · rw [R.factor_eq, ite_eq_right hAllow, zero_mul, mul_zero, abs_zero]
    positivity

public theorem ShortOrderedEarlyMix : SKSharp.ShortOrderedEarlyMixStatement := by
  intro s
  filter_upwards [eventually_ge_atTop (2000000:ℕ)] with k hk
  refine .of_forall fun n d _ hgood => ?_
  intro m hlocal R hR hSlot σ hFixed
  exact (ae_restrict_mem measurableSet_Iio).mono fun _ ht =>
    early_panel d hk hgood m hlocal R hR hSlot σ hFixed ht

end
end SKSharp.Short.Proofs
