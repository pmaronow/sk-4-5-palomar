module
public import SX.Short.Statements.OrderedSlope

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

private theorem clip_continuous_aux (H : ℝ) : Continuous (SKUpper.clip H) := by
  unfold SKUpper.clip
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem expSelf_measurable_aux (D : Trial) :
    Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)).measurable

private theorem centered_measurable_aux (D : Trial) (hρ : 0 < D.ρ) (H : ℝ)
    (σ τ : Configuration D.N) :
    Measurable (fun q : Level => UpperFlank.centeredPairClipAt D H q σ τ) := by
  unfold UpperFlank.centeredPairClipAt
  exact ((clip_continuous_aux H).measurable.comp
    (measurable_const.sub (expSelf_measurable_aux D))).sub
      (UpperFlank.clipMeanAt_measurable D hρ H)

private theorem G_meas {α : Type*} [MeasurableSpace α] (D : Trial) (hρ : 0 < D.ρ) (H : ℝ)
    {g : α → Level} (hg : Measurable g) :
    Measurable (fun a : α => fun w : SKSharp.JointName 1 → Configuration D.N =>
      SKSharp.shortTieClip D H (g a) w / H) := by
  refine measurable_pi_iff.2 (fun w => ?_)
  exact ((centered_measurable_aux D hρ H (w (some 0, false)) (w (some 0, true))).comp hg).div_const H

private theorem meas_vec1 {α : Type*} [MeasurableSpace α] {a : α → Level}
    (ha : Measurable a) : Measurable (fun z => ![a z]) := by
  refine Measurable.of_eval (fun i => ?_)
  fin_cases i
  exact ha

private theorem measurableSet_freeOverlap (D : Trial) :
    MeasurableSet (Ioo (0:Level) 1 ∩ freeSupport D) :=
  isOpen_Ioo.measurableSet.inter
    (Measure.isClosed_support (μ := freeMeasure D)).measurableSet

private theorem measurableSet_cont (D : Trial) :
    MeasurableSet (SKSharp.jointContinuation D 0 (· ≤ ·)) := by
  have hm : Measurable (fun x : SKSharp.JointTimes 1 => x.1 (Fin.last 0)) :=
    (measurable_pi_apply _).comp measurable_fst
  have hset : SKSharp.jointContinuation D 0 (· ≤ ·) =
      ((fun x : SKSharp.JointTimes 1 => x.1 (Fin.last 0)) ⁻¹' (Ioo (0:Level) 1 ∩ freeSupport D)) ∩
        ({x : SKSharp.JointTimes 1 | x.1 (Fin.last 0) ≤ x.2} ∩
          {x : SKSharp.JointTimes 1 | x.2 < 1}) := by
    ext x
    simp [SKSharp.jointContinuation, List.ofFn_succ, and_assoc]
  rw [hset]
  exact (hm (measurableSet_freeOverlap D)).inter
    ((measurableSet_le hm measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))

private theorem cont_mem (D : Trial) (a x : Level) (ha : a ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hax : a ≤ x) (hx : x < 1) (G : SKSharp.JointTest 1 D.N) :
    ((![a], x), G) ∈ SKSharp.jointContinuation D 0 (· ≤ ·) ×ˢ
      (univ : Set (SKSharp.JointTest 1 D.N)) := by
  refine ⟨?_, mem_univ _⟩
  have hl : ∀ p ∈ List.ofFn (![a] : Fin 1 → Level), p ∈ Ioo (0:Level) 1 ∩ freeSupport D := by
    intro p hp
    rw [show List.ofFn (![a] : Fin 1 → Level) = [a] by simp] at hp
    rw [List.mem_singleton.1 hp]
    exact ha
  show (List.ofFn (![a] : Fin 1 → Level)).Pairwise (· ≤ ·) ∧
    (∀ p ∈ List.ofFn (![a] : Fin 1 → Level), p ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
    (![a] : Fin 1 → Level) (Fin.last 0) ≤ x ∧ x < 1
  exact ⟨by simp, hl, hax, hx⟩

private theorem aesm_of_cont (D : Trial) {Ω : Type*} [MeasurableSpace Ω] (μ0 : Measure Ω)
    (Z : SKSharp.JointTimes 1 × SKSharp.JointTest 1 D.N → ℝ)
    (hZ : ContinuousOn Z (SKSharp.jointContinuation D 0 (· ≤ ·) ×ˢ
      (univ : Set (SKSharp.JointTest 1 D.N))))
    (f : Ω → SKSharp.JointTimes 1 × SKSharp.JointTest 1 D.N) (hf : Measurable f)
    (hfa : ∀ᵐ ω ∂μ0, f ω ∈ SKSharp.jointContinuation D 0 (· ≤ ·) ×ˢ
      (univ : Set (SKSharp.JointTest 1 D.N))) :
    AEStronglyMeasurable (fun ω => Z (f ω)) μ0 := by
  have hS : MeasurableSet (SKSharp.jointContinuation D 0 (· ≤ ·) ×ˢ
      (univ : Set (SKSharp.JointTest 1 D.N))) :=
    (measurableSet_cont D).prod MeasurableSet.univ
  have hmap : ∀ᵐ y ∂(μ0.map f), y ∈ (SKSharp.jointContinuation D 0 (· ≤ ·) ×ˢ
      (univ : Set (SKSharp.JointTest 1 D.N))) :=
    (ae_map_iff (p := fun y => y ∈ (SKSharp.jointContinuation D 0 (· ≤ ·) ×ˢ
      (univ : Set (SKSharp.JointTest 1 D.N)))) hf.aemeasurable hS).2 hfa
  have hZS := hZ.aestronglyMeasurable (μ := μ0.map f) hS
  rw [Measure.restrict_eq_self_of_ae_mem hmap] at hZS
  exact hZS.comp_measurable hf

private theorem ae_of_le_meas {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ ≤ ν)
    {p : α → Prop} (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x := by
  rw [ae_iff] at hp ⊢
  exact le_antisymm ((Measure.le_iff'.1 h _).trans (le_of_eq hp)) zero_le

private theorem ae_prod_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {χ : Measure α} {ν : Measure β} [SFinite χ] [SFinite ν] {P : α → Prop} {Q : β → Prop}
    {R : α → β → Prop} (hP : ∀ᵐ a ∂χ, P a) (hQ : ∀ᵐ b ∂ν, Q b)
    (h : ∀ a b, P a → Q b → R a b) : ∀ᵐ ω ∂(χ.prod ν), R ω.1 ω.2 := by
  rw [ae_iff] at hP hQ ⊢
  have hsub : {ω : α × β | ¬ R ω.1 ω.2} ⊆
      ({a | ¬P a} ×ˢ (univ : Set β)) ∪ ((univ : Set α) ×ˢ {b | ¬Q b}) := by
    intro ω hω
    by_cases hp : P ω.1
    · right
      exact ⟨mem_univ _, fun hq => hω (h _ _ hp hq)⟩
    · left
      exact ⟨hp, mem_univ _⟩
  refine measure_mono_null hsub (le_antisymm ((measure_union_le _ _).trans ?_) zero_le)
  rw [Measure.prod_prod, Measure.prod_prod, hP, hQ]
  simp

private theorem integrable_fraction_prod {α : Type*} [MeasurableSpace α] (χ : Measure α)
    [SFinite χ] (F : α → ℝ → ℝ) (C : ℝ)
    (hm : AEStronglyMeasurable (fun ω : α × ℝ => F ω.1 ω.2)
      (χ.prod (volume.restrict (Ioc (0:ℝ) 1))))
    (hθ : ∀ᵐ θ ∂(volume.restrict (Ioc (0:ℝ) 1)), Integrable (fun z => F z θ) χ)
    (hb : ∀ᵐ θ ∂(volume.restrict (Ioc (0:ℝ) 1)), ∫ z, |F z θ| ∂χ ≤ C) :
    Integrable (fun ω : α × ℝ => F ω.1 ω.2)
      (χ.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [integrable_prod_iff' hm]
  refine ⟨hθ, Integrable.of_bound ?_ C ?_⟩
  · exact (hm.norm.prod_swap).integral_prod_right'
  · filter_upwards [hb] with θ hθ'
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using hθ'

private theorem variance_val_meas (D : Trial) (hc : WeakClock D) :
    Measurable (fun q : Level => (varianceMap D q : ℝ)) := by
  have h1 : Measurable (varianceMap D) := by
    rw [← trialClockEquiv_eq D hc]
    exact (trialClockEquiv D hc).continuous.measurable
  exact measurable_subtype_coe.comp h1

private theorem lin_meas {α : Type*} [MeasurableSpace α] (D : Trial) (hc : WeakClock D)
    {a b : α → Level} (ha : Measurable a) (hb : Measurable b) {t : α → ℝ} (ht : Measurable t) :
    Measurable (fun x => (varianceMap D (a x) : ℝ) +
      ((varianceMap D (b x) : ℝ) - (varianceMap D (a x) : ℝ)) * t x) :=
  ((variance_val_meas D hc).comp ha).add
    ((((variance_val_meas D hc).comp hb).sub ((variance_val_meas D hc).comp ha)).mul ht)

private theorem frac_comp_meas {α : Type*} [MeasurableSpace α] (D : Trial) (hc : WeakClock D)
    {u : α → ℝ} (hu : Measurable u) :
    Measurable (fun x => (trialClockEquiv D hc).symm (kernelLevel (u x))) :=
  (trialClockEquiv D hc).symm.continuous.measurable.comp (continuous_projIcc.measurable.comp hu)

private theorem frac_meas (D : Trial) (hc : WeakClock D) :
    Measurable (fun ω : (Level × Level) × ℝ =>
      (trialClockEquiv D hc).symm (kernelLevel ((varianceMap D ω.1.2 : ℝ) +
        ((varianceMap D ω.1.1 : ℝ) - (varianceMap D ω.1.2 : ℝ)) * ω.2))) :=
  frac_comp_meas D hc (lin_meas D hc (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_fst) measurable_snd)

private theorem frac_fixed_meas (D : Trial) (hc : WeakClock D) (θ : ℝ) :
    Measurable (fun z : Level × Level => (trialClockEquiv D hc).symm (kernelLevel
      ((varianceMap D z.2 : ℝ) + ((varianceMap D z.1 : ℝ) - (varianceMap D z.2 : ℝ)) * θ))) :=
  frac_comp_meas D hc (lin_meas D hc measurable_snd measurable_fst
    (measurable_const : Measurable fun _ : Level × Level => θ))

private theorem kernel_val (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    ((kernelLevel u : Level) : ℝ) = u :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hu)

private theorem varianceMap_eq (D : Trial) (hc : WeakClock D) (q : Level) :
    trialClockEquiv D hc q = varianceMap D q :=
  congrFun (trialClockEquiv_eq D hc) q

private theorem frac_mem (D : Trial) (hc : WeakClock D) {a b : Level} (hab : a ≤ b)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    (trialClockEquiv D hc).symm (kernelLevel ((varianceMap D a : ℝ) +
      ((varianceMap D b : ℝ) - (varianceMap D a : ℝ)) * θ)) ∈ Icc a b := by
  have hψ := trialClockEquiv_strictMono D hc
  have hVab : varianceMap D a ≤ varianceMap D b := by
    rw [← varianceMap_eq D hc, ← varianceMap_eq D hc]
    exact hψ.monotone hab
  have hla : (varianceMap D a : ℝ) ≤ (varianceMap D b : ℝ) := Subtype.coe_le_coe.2 hVab
  have hA0 : (0:ℝ) ≤ (varianceMap D a : ℝ) := (varianceMap D a).2.1
  have hB1 : (varianceMap D b : ℝ) ≤ 1 := (varianceMap D b).2.2
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2
  have hu : ((varianceMap D a : ℝ) + ((varianceMap D b : ℝ) - (varianceMap D a : ℝ)) * θ) ∈
      Icc (0:ℝ) 1 := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hla) hθ0]
    · nlinarith [mul_nonneg (sub_nonneg.2 hla) (sub_nonneg.2 hθ1)]
  have hpsi := Homeomorph.apply_symm_apply (trialClockEquiv D hc)
    (kernelLevel ((varianceMap D a : ℝ) + ((varianceMap D b : ℝ) - (varianceMap D a : ℝ)) * θ))
  constructor
  · rw [← hψ.le_iff_le, hpsi, ← Subtype.coe_le_coe, kernel_val _ hu, varianceMap_eq]
    nlinarith [mul_nonneg (sub_nonneg.2 hla) hθ0]
  · rw [← hψ.le_iff_le, hpsi, ← Subtype.coe_le_coe, kernel_val _ hu, varianceMap_eq]
    nlinarith [mul_nonneg (sub_nonneg.2 hla) (sub_nonneg.2 hθ1)]

private theorem integral_change (f : ℝ → ℝ) (H l h : ℝ) :
    H * (∫ y in l..h, f y) = -(h - l) * ∫ θ in (0:ℝ)..1, (-H) * f (l + (h - l) * θ) := by
  by_cases hne : h - l = 0
  · have hl : h = l := by linarith
    subst hl
    simp
  · rw [intervalIntegral.integral_const_mul]
    have hfun : (fun θ : ℝ => f (l + (h - l) * θ)) = (fun θ => f ((h - l) * θ + l)) := by
      funext θ
      rw [add_comm]
    rw [hfun, intervalIntegral.integral_comp_mul_add f hne l]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel]
    field_simp

private theorem moving_identity (D : Trial) (hc : WeakClock D) (T : ShortTieCharts D)
    (H : ℝ) (a b : Level) :
    H * shortTieVariation D hc T ![a] (fun w => shortTieClip D H a w / H) a a b =
      -((varianceMap D b : ℝ) - (varianceMap D a : ℝ)) *
        ∫ θ, (H * T.slope 1 ((![a], a), fun w => shortTieClip D H a w / H) -
          H * T.slope 1 ((![a], (trialClockEquiv D hc).symm (kernelLevel ((varianceMap D a : ℝ) +
            ((varianceMap D b : ℝ) - (varianceMap D a : ℝ)) * θ))),
            fun w => shortTieClip D H a w / H)) ∂(volume.restrict (Ioc (0:ℝ) 1)) := by
  have hθ : (∫ θ, (H * T.slope 1 ((![a], a), fun w => shortTieClip D H a w / H) -
          H * T.slope 1 ((![a], (trialClockEquiv D hc).symm (kernelLevel ((varianceMap D a : ℝ) +
            ((varianceMap D b : ℝ) - (varianceMap D a : ℝ)) * θ))),
            fun w => shortTieClip D H a w / H)) ∂(volume.restrict (Ioc (0:ℝ) 1))) =
      ∫ θ in (0:ℝ)..1, (-H) * (fun y : ℝ => T.slope 1 ((![a],
          (trialClockEquiv D hc).symm (kernelLevel y)), fun w => shortTieClip D H a w / H) -
          T.slope 1 ((![a], a), fun w => shortTieClip D H a w / H))
          ((varianceMap D a : ℝ) + ((varianceMap D b : ℝ) - (varianceMap D a : ℝ)) * θ) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    congr 1
    funext θ
    ring
  rw [hθ]
  exact integral_change _ H _ _

private theorem ordered_ae {s : SKSharp.ShortScope} {n k : ℕ} (d : SKSharp.ShortOrderedData s n)
    (hG : d.Good k) :
    ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ z.2 < z.1 := by
  have hdom : d.χ ≤ d.π := d.pair.history.dominated
  have hord : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    ae_of_le_meas hdom (d.pair.actual.pair.mono fun z hz => hz.1)
  have hPset := measurableSet_freeOverlap d.D
  have hsnd : ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    have hle : d.χ.map Prod.snd ≤ d.x.η :=
      le_trans (Measure.map_mono hdom measurable_snd) d.pair.actual.earlier
    have h1 : ∀ᵐ q ∂d.x.η, q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D :=
      hG.geom.carrier.mono fun q hq => hq.1
    exact (ae_map_iff (p := fun q : Level => q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D)
      measurable_snd.aemeasurable hPset).1 (ae_of_le_meas hle h1)
  have hfst : ∀ᵐ z ∂d.χ, z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    have hle : d.χ.map Prod.fst ≤ (2:ENNReal) • d.x.η :=
      le_trans (Measure.map_mono hdom measurable_fst) d.pair.actual.later
    have h1 : ∀ᵐ q ∂d.x.η, q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D :=
      hG.geom.carrier.mono fun q hq => hq.1
    have h2 : ∀ᵐ q ∂((2:ENNReal) • d.x.η), q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D :=
      Measure.ae_smul_measure h1 (2:ENNReal)
    exact (ae_map_iff (p := fun q : Level => q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D)
      measurable_fst.aemeasurable hPset).1 (ae_of_le_meas hle h2)
  exact hsnd.and (hfst.and hord)

private theorem ordered_between {s : SKSharp.ShortScope} {n : ℕ} (d : SKSharp.ShortOrderedData s n)
    (hall : ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ z.2 < z.1)
    (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : d.between (d.fraction θ) := by
  unfold SKSharp.ShortOrderedData.between
  refine ⟨?_, ?_⟩
  · exact frac_fixed_meas d.D d.f.hc θ
  · filter_upwards [hall] with z hz
    exact frac_mem d.D d.f.hc (le_of_lt hz.2.2) hθ

private theorem slope_plain_meas {s : SKSharp.ShortScope} {n : ℕ}
    (d : SKSharp.ShortOrderedData s n) [IsFiniteMeasure d.χ]
    (hZc : ContinuousOn (d.f.T.slope 1)
      (SKSharp.jointContinuation d.D 0 (· ≤ ·) ×ˢ (univ : Set (SKSharp.JointTest 1 d.D.N))))
    (hall : ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ z.2 < z.1) :
    AEStronglyMeasurable (fun ω : (Level × Level) × ℝ =>
      d.f.T.slope 1 ((![ω.1.2], ω.1.2), fun w => SKSharp.shortTieClip d.D d.H ω.1.2 w / d.H))
      (d.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have hρ : 0 < d.D.ρ := d.f.ht.1
  refine aesm_of_cont d.D (d.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) (d.f.T.slope 1) hZc
    (fun ω => ((![ω.1.2], ω.1.2), fun w => SKSharp.shortTieClip d.D d.H ω.1.2 w / d.H)) ?_ ?_
  · exact ((meas_vec1 (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk
      (G_meas d.D hρ d.H (measurable_snd.comp measurable_fst))
  · refine ae_prod_of_ae (P := fun z : Level × Level => z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ z.2 < z.1)
      (Q := fun θ : ℝ => θ ∈ Icc (0:ℝ) 1) (R := fun z θ =>
        ((![z.2], z.2), fun w => SKSharp.shortTieClip d.D d.H z.2 w / d.H) ∈
          SKSharp.jointContinuation d.D 0 (· ≤ ·) ×ˢ
            (univ : Set (SKSharp.JointTest 1 d.D.N))) hall
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => Ioc_subset_Icc_self hθ) ?_
    intro z θ hz _
    exact cont_mem d.D z.2 z.2 hz.1 le_rfl hz.1.1.2 _

private theorem slope_frac_meas {s : SKSharp.ShortScope} {n : ℕ}
    (d : SKSharp.ShortOrderedData s n) [IsFiniteMeasure d.χ]
    (hZc : ContinuousOn (d.f.T.slope 1)
      (SKSharp.jointContinuation d.D 0 (· ≤ ·) ×ˢ (univ : Set (SKSharp.JointTest 1 d.D.N))))
    (hall : ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ z.2 < z.1) :
    AEStronglyMeasurable (fun ω : (Level × Level) × ℝ =>
      d.f.T.slope 1 ((![ω.1.2], (trialClockEquiv d.D d.f.hc).symm (kernelLevel
          ((varianceMap d.D ω.1.2 : ℝ) + ((varianceMap d.D ω.1.1 : ℝ) -
            (varianceMap d.D ω.1.2 : ℝ)) * ω.2))),
        fun w => SKSharp.shortTieClip d.D d.H ω.1.2 w / d.H))
      (d.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have hρ : 0 < d.D.ρ := d.f.ht.1
  refine aesm_of_cont d.D (d.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) (d.f.T.slope 1) hZc
    (fun ω => ((![ω.1.2], (trialClockEquiv d.D d.f.hc).symm (kernelLevel
        ((varianceMap d.D ω.1.2 : ℝ) + ((varianceMap d.D ω.1.1 : ℝ) -
          (varianceMap d.D ω.1.2 : ℝ)) * ω.2))),
        fun w => SKSharp.shortTieClip d.D d.H ω.1.2 w / d.H)) ?_ ?_
  · exact ((meas_vec1 (measurable_snd.comp measurable_fst)).prodMk
      (frac_meas d.D d.f.hc)).prodMk
      (G_meas d.D hρ d.H (measurable_snd.comp measurable_fst))
  · refine ae_prod_of_ae (P := fun z : Level × Level => z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ z.2 < z.1)
      (Q := fun θ : ℝ => θ ∈ Icc (0:ℝ) 1) (R := fun z θ =>
        ((![z.2], (trialClockEquiv d.D d.f.hc).symm (kernelLevel
          ((varianceMap d.D z.2 : ℝ) + ((varianceMap d.D z.1 : ℝ) -
            (varianceMap d.D z.2 : ℝ)) * θ))),
          fun w => SKSharp.shortTieClip d.D d.H z.2 w / d.H) ∈
          SKSharp.jointContinuation d.D 0 (· ≤ ·) ×ˢ
            (univ : Set (SKSharp.JointTest 1 d.D.N))) hall
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => Ioc_subset_Icc_self hθ) ?_
    intro z θ hz hθ
    have hm := frac_mem d.D d.f.hc (le_of_lt hz.2.2) hθ
    exact cont_mem d.D z.2 _ hz.1 hm.1 (lt_of_le_of_lt hm.2 hz.2.1.1.2) _

public theorem ShortOrderedFractions : SKSharp.ShortOrderedFractionsStatement := by
  intro s n d k hG hU
  have hZc : ContinuousOn (d.f.T.slope 1)
      (SKSharp.jointContinuation d.D 0 (· ≤ ·) ×ˢ (univ : Set (SKSharp.JointTest 1 d.D.N))) :=
    (d.f.ready 0).2.2.2.2.1
  have hall := ordered_ae d hG
  have : IsFiniteMeasure d.χ := hG.geom.finite
  have hbet : ∀ θ ∈ Icc (0:ℝ) 1, d.between (d.fraction θ) :=
    fun θ hθ => ordered_between d hall θ hθ
  have hcost : ∀ θ ∈ Icc (0:ℝ) 1, Integrable (fun z => d.slopeDiff (d.fraction θ) z) d.χ ∧
      listAbs d.χ (fun z => d.slopeDiff (d.fraction θ) z) ≤ (k:ℝ)^10 * d.err k 1 :=
    fun θ hθ => hU _ (hbet θ hθ)
  have hθint : ∀ᵐ θ ∂(volume.restrict (Ioc (0:ℝ) 1)),
      Integrable (fun z => d.slopeDiff (d.fraction θ) z) d.χ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => (hcost θ (Ioc_subset_Icc_self hθ)).1
  have hθbd : ∀ᵐ θ ∂(volume.restrict (Ioc (0:ℝ) 1)),
      ∫ z, |d.slopeDiff (d.fraction θ) z| ∂d.χ ≤ (k:ℝ)^10 * d.err k 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => (hcost θ (Ioc_subset_Icc_self hθ)).2
  have hA := slope_plain_meas d hZc hall
  have hB := slope_frac_meas d hZc hall
  have hFm : AEStronglyMeasurable (fun ω : (Level × Level) × ℝ =>
      d.slopeDiff (d.fraction ω.2) ω.1) (d.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) :=
    (hA.const_mul d.H).sub (hB.const_mul d.H)
  have hint : Integrable (fun ω : (Level × Level) × ℝ => d.slopeDiff (d.fraction ω.2) ω.1)
      (d.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) :=
    integrable_fraction_prod d.χ (fun z θ => d.slopeDiff (d.fraction θ) z)
      ((k:ℝ)^10 * d.err k 1) hFm hθint hθbd
  dsimp only [SKSharp.ShortOrderedData.Fractions]
  refine ⟨hint, ?_, ?_⟩
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ =>
      hU _ (hbet θ (Ioc_subset_Icc_self hθ))
  · filter_upwards [hint.prod_right_ae] with z hz
    exact ⟨hz, moving_identity d.D d.f.hc d.f.T d.H z.2 z.1⟩

end SKSharp.Short.Proofs
