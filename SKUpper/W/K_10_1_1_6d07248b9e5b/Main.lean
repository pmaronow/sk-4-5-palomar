module
public import SKUpper.Statements.II.RestartInnovation
public import SKUpper.Statements.II.ElapsedPredictionParts
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import StochasticCalculus.MartingaleFourthMoment

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace RealInnerProductSpace

namespace SKUpper

private theorem entry_le_elapsedPast {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : X.entry ≤ X.past a q := by
  unfold ElapsedExperiment.past augmentedPast
  split_ifs
  · exact le_sup_left.trans le_sup_left
  · exact le_iInf fun _ => le_sup_left.trans le_sup_left

private theorem eventInnovationScore_of_restart
    (h : RestartInnovationStatement)
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (a b : Level) (hab : a < b) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) :
    ∃ p ζ, X.HasEventInnovation a E p ζ ∧ X.HasStrictFutureScore a b E p ζ := by
  obtain ⟨p, ζ, hp⟩ := h.2.2.1 D hN hρ Ω X a (hab.trans_le b.property.2) hX E hE
  exact ⟨p, ζ, hp, h.2.2.2 D hN hρ Ω X a b hab hX E hE p ζ hp⟩

private theorem elapsedMeasure_ae_mem_Icc (a b : Level) :
    ∀ᵐ q ∂elapsedMeasure a b, q ∈ Icc a b := by
  unfold elapsedMeasure
  apply (ae_map_iff continuous_projIcc.measurable.aemeasurable measurableSet_Icc).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩
  change (a : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ) ∧
    (projIcc 0 1 zero_le_one r : ℝ) ≤ (b : ℝ)
  rw [projIcc_of_mem _ hr']
  exact ⟨hr.1, hr.2⟩

private theorem elapsedMeasure_finite (a b : Level) : IsFiniteMeasure (elapsedMeasure a b) := by
  unfold elapsedMeasure
  let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  exact Measure.isFiniteMeasure_map _ _

private theorem completion_id_preserving {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) :
    MeasurePreserving (fun x : NullMeasurableSpace Ω μ => (show Ω from x)) μ.completion μ := by
  have hm : Measurable (fun x : NullMeasurableSpace Ω μ => (show Ω from x)) :=
    fun _ hs => hs.nullMeasurableSet
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  rfl

private theorem elapsed_completion_prod_ae {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Level) [IsFiniteMeasure ν]
    {p : Level × Ω → Prop} (h : ∀ᵐ z ∂ν.prod μ, p z) :
    ∀ᵐ z ∂(@Measure.prod Level (NullMeasurableSpace Ω μ) inferInstance inferInstance
      ν μ.completion), p (z.1, z.2) := by
  have : IsFiniteMeasure μ.completion := ⟨measure_lt_top μ univ⟩
  exact ((MeasurePreserving.id ν).prod (completion_id_preserving μ)).quasiMeasurePreserving.ae h

private theorem integrable_of_ae_norm_le {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {K : ℝ}
    (hf : AEStronglyMeasurable f μ) (hK : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable f μ :=
  (integrable_const K).mono' hf hK

end SKUpper

namespace SKUpper

private theorem condExp_event_sign {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {I f : Ω → ℝ} (hI : Integrable I μ) (hf : Integrable f μ)
    (hIf : Integrable (fun x => I x * f x) μ) (c : ℝ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ I x) (h1 : ∀ᵐ x ∂μ, I x ≤ 1)
    (hlo : ∀ᵐ x ∂μ, c * I x ≤ I x * f x)
    (hhi : ∀ᵐ x ∂μ, f x - I x * f x ≤ c * (1 - I x)) :
    ∀ᵐ x ∂μ,
      c * μ[I | G] x ≤ μ[(fun x => I x * f x) | G] x ∧
      0 ≤ μ[(fun x => I x * f x) | G] x - μ[I | G] x * μ[f | G] x := by
  have hpl := condExp_nonneg (μ := μ) (m := G) h0
  have hpu := (condExp_mono (m := G) hI (integrable_const (1 : ℝ)) h1).trans_eq
    (condExp_const hG 1).eventuallyEq
  have hA := (condExp_smul c I G).symm.le.trans
    (condExp_mono (m := G) (hI.const_mul c) hIf hlo)
  let J : Ω → ℝ := fun _ => 1
  have hJ : Integrable J μ := integrable_const 1
  have hB : (μ[f | G] - μ[(fun x => I x * f x) | G]) ≤ᵐ[μ] μ[c • (J - I) | G] :=
    (condExp_sub hf hIf G).symm.le.trans
      (condExp_mono (m := G) (hf.sub hIf) ((hJ.sub hI).const_mul c) hhi)
  filter_upwards [hpl, hpu, hA, hB, condExp_smul c (J - I) G,
    condExp_sub hJ hI G] with x hpl hpu hA hB hmul hsub
  change _ ≤ _ at hpu
  have hB' : μ[f | G] x - μ[(fun x => I x * f x) | G] x ≤ c * (1 - μ[I | G] x) := by
    simpa only [hmul, hsub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, J, condExp_const hG] using hB
  refine ⟨hA, ?_⟩
  have hleft := mul_nonneg (sub_nonneg.mpr hpu) (sub_nonneg.mpr hA)
  have hright := mul_nonneg hpl (sub_nonneg.mpr hB')
  dsimp only [Pi.zero_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul] at hleft hright hA hpl
  linarith only [show
    μ[(fun x => I x * f x) | G] x - μ[I | G] x * μ[f | G] x =
    (1 - μ[I | G] x) * (μ[(fun x => I x * f x) | G] x - c * μ[I | G] x) +
    μ[I | G] x * (c * (1 - μ[I | G] x) -
      (μ[f | G] x - μ[(fun x => I x * f x) | G] x)) by ring, hleft, hright]

private theorem condExp_weighted_sum {Ω ι : Type} [m : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω}
    {f v : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hv : ∀ i, StronglyMeasurable[G] (v i))
    (hvf : ∀ i, Integrable (v i * f i) μ) :
    μ[(fun x => ∑ i, v i x * f i x) | G] =ᵐ[μ]
      (fun x => ∑ i, v i x * μ[f i | G] x) := by
  classical
  have hsum := condExp_finsetSum (μ := μ) (m := G)
    (s := Finset.univ) (f := fun i => v i * f i) (fun i _ => hvf i)
  have hp := ae_all_iff.mpr (fun i =>
    condExp_mul_of_stronglyMeasurable_left (hv i) (hvf i) (hf i))
  have he : (∑ i : ι, v i * f i) = (fun x => ∑ i, v i x * f i x) := by
    funext x
    simp only [Finset.sum_apply, Pi.mul_apply]
  rw [← he]
  refine hsum.trans ?_
  filter_upwards [hp] with x hx
  simp only [Finset.sum_apply, hx, Pi.mul_apply]

private theorem weighted_covariance {Ω ι : Type} [m : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω}
    {I : Ω → ℝ} {s v : ι → Ω → ℝ}
    (hs : ∀ i, Integrable (s i) μ) (hIs : ∀ i, Integrable (I * s i) μ)
    (hv : ∀ i, StronglyMeasurable[G] (v i)) (hvs : ∀ i, Integrable (v i * s i) μ)
    (hvIs : ∀ i, Integrable (v i * (I * s i)) μ) :
    let f : Ω → ℝ := fun x => ∑ i, v i x * s i x
    (fun x => ∑ i, v i x * (μ[I * s i | G] x - μ[I | G] x * μ[s i | G] x)) =ᵐ[μ]
      fun x => μ[(fun y => I y * f y) | G] x - μ[I | G] x * μ[f | G] x := by
  classical
  dsimp only
  have h₁ := condExp_weighted_sum (m := m) (G := G) (μ := μ) hs hv hvs
  have h₂ := condExp_weighted_sum (m := m) (G := G) (μ := μ) hIs hv hvIs
  have he : (fun x => ∑ i, v i x * (I * s i) x) =
      (fun x => I x * ∑ i, v i x * s i x) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply]; ring
  rw [he] at h₂
  filter_upwards [h₁, h₂] with x h₁ h₂
  rw [h₁, h₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end SKUpper

namespace SKUpper

private theorem norm_condExp_le_of_bound {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {f : Ω → ℝ} (hf : Integrable f μ) {K : ℝ} (hK : ∀ᵐ x ∂μ, |f x| ≤ K) :
    ∀ᵐ x ∂μ, |μ[f | G] x| ≤ K := by
  have hU : μ[f | G] ≤ᵐ[μ] (fun _ => K) := by
    refine (condExp_mono hf (integrable_const K) ?_).trans_eq
      (condExp_const hG K).eventuallyEq
    exact hK.mono fun x hx => (abs_le.mp hx).2
  have hL : (fun _ => -K) ≤ᵐ[μ] μ[f | G] := by
    refine (condExp_const hG (-K)).eventuallyEq.symm.le.trans
      (condExp_mono (integrable_const (-K)) hf ?_)
    exact hK.mono fun x hx => (abs_le.mp hx).1
  filter_upwards [hL, hU] with x hx hy
  exact abs_le.mpr ⟨hx, hy⟩

private theorem condExp_prob_bounds {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {f : Ω → ℝ} (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, μ[f | G] x ∈ Icc (0 : ℝ) 1 := by
  have hl := condExp_nonneg (m := G) (h.mono fun x hx => hx.1)
  have hu := (condExp_mono (m := G) hf (integrable_const (1 : ℝ))
    (h.mono fun x hx => hx.2)).trans_eq (condExp_const hG 1).eventuallyEq
  filter_upwards [hl, hu] with x hx hy using ⟨hx, hy⟩

private def testSpin {n : ℕ} (v : Field n) (σ : Configuration n) : ℝ :=
  (∑ i : Fin n, v i * Paper.spinSign (σ i)) / Real.sqrt n

private def tailEvent {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (V : Ω → Field D.N) (c : ℝ) (upper : Bool) (ω : Ω) (σ : Configuration D.N) : Bool :=
  if upper then decide (c ≤ testSpin (V ω) σ) else decide (testSpin (V ω) σ ≤ c)

private theorem measurable_tailEvent {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {V : Ω → Field D.N}
    (hV : X.Direction V) (c : ℝ) (upper : Bool) : X.Event (tailEvent V c upper) := by
  intro σ
  have hc : Continuous (fun v : Field D.N => testSpin v σ) := by
    unfold testSpin
    exact (continuous_finsetSum _ (fun i _ => (PiLp.continuous_apply 2 _ i).mul
      continuous_const)).div_const _
  have hm := hc.measurable.comp hV.1
  have decide_meas (P : Ω → Prop) [dp : DecidablePred P]
      (hP : MeasurableSet[X.entry] {x | P x}) : Measurable[X.entry] (fun x => decide (P x)) := by
    have hm' : Measurable[X.entry] (fun x : Ω => if P x then true else false) :=
      Measurable.ite (p := P) hP measurable_const measurable_const
    convert hm' using 1
    funext x
    by_cases h : P x <;> simp [h]
  cases upper
  · exact decide_meas _ (measurableSet_le hm measurable_const)
  · exact decide_meas _ (measurableSet_le measurable_const hm)

private theorem tailEvent_indicator {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (V : Ω → Field D.N) (c : ℝ) (upper : Bool) :
    X.eventIndicator (tailEvent V c upper) =
      elapsedIndicator (if upper then {x | c ≤ X.spinDot V x} else {x | X.spinDot V x ≤ c}) := by
  funext ω
  cases upper <;> simp [tailEvent, ElapsedExperiment.eventIndicator, elapsedIndicator,
    ElapsedExperiment.spinDot, testSpin]

private theorem measurable_eventIndicator {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a : Level} (hX : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) :
    Measurable (X.eventIndicator E) := by
  have hσ : Measurable (fun x => (X.sample x).2) := measurable_snd.comp hX.1
  have hmeas : ∀ σ, MeasurableSet {x | E x σ = true} :=
    fun σ => (((hE σ).mono hX.2.2.2.1 le_rfl) (measurableSet_singleton true))
  have hset : {x | E x (X.sample x).2 = true} =
      ⋃ σ : Configuration D.N, {x | (X.sample x).2 = σ} ∩ {x | E x σ = true} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun hx => ⟨(X.sample x).2, rfl, hx⟩, fun ⟨σ, hσ, hEσ⟩ => hσ ▸ hEσ⟩
  exact Measurable.ite (hset.symm ▸ MeasurableSet.iUnion (fun σ =>
    (hσ (measurableSet_singleton σ)).inter (hmeas σ))) measurable_const measurable_const

end SKUpper

namespace SKUpper

open StochasticCalculus

private theorem martingale_weighted_difference {Ω ι : Type} [m : MeasurableSpace Ω]
    [Preorder ι] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ι m}
    {M : ι → Ω → ℝ} (hM : Martingale M F μ) {s t : ι} (hst : s ≤ t)
    {w : Ω → ℝ} (hw : StronglyMeasurable[F s] w)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (K : ℝ)
    (hK : ∀ᵐ x ∂μ, ‖w x‖ ≤ K) :
    (∫ x in A, w x * M t x ∂μ) = ∫ x in A, w x * M s x ∂μ := by
  have h₁ := (hM.integrable t).bdd_mul (hw.mono (F.le s)).aestronglyMeasurable hK
  have h₂ := (hM.integrable s).bdd_mul (hw.mono (F.le s)).aestronglyMeasurable hK
  have he : (fun x => A.indicator w x * (M t x - M s x)) =
      A.indicator ((fun x => w x * M t x) - fun x => w x * M s x) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx, mul_sub]
  have hz := integral_weighted_martingale_increment_eq_zero hM hst
    (hw.indicator hA) (he.symm ▸ (h₁.sub h₂).indicator (F.le s _ hA))
  rw [he, integral_indicator (F.le s _ hA)] at hz
  simp only [Pi.sub_apply] at hz
  rwa [integral_sub h₁.integrableOn h₂.integrableOn, sub_eq_zero] at hz

private theorem martingale_weighted_square {Ω ι : Type} [m : MeasurableSpace Ω]
    [Preorder ι] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ι m}
    {M B : ι → Ω → ℝ} (hM : Martingale M F μ)
    (hB : Martingale (fun r x => (M r x)^2 - B r x) F μ)
    {s t : ι} (hst : s ≤ t)
    {w : Ω → ℝ} (hw : StronglyMeasurable[F s] w)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (K L : ℝ)
    (hK : ∀ᵐ x ∂μ, ‖w x‖ ≤ K)
    (hs : ∀ᵐ x ∂μ, ‖M s x‖ ≤ L) (ht : ∀ᵐ x ∂μ, ‖M t x‖ ≤ L) :
    (∫ x in A, w x * (M t x - M s x)^2 ∂μ) =
      ∫ x in A, w x * (B t x - B s x) ∂μ := by
  have hbₛ : Integrable (fun x => B s x) μ := by
    have h := (MemLp.of_bound (hM.integrable s).aestronglyMeasurable L hs :
      MemLp (M s) 2 μ).integrable_sq.sub (hB.integrable s)
    convert h using 1
    ext x
    dsimp
    ring
  have hbₜ : Integrable (fun x => B t x) μ := by
    have h := (MemLp.of_bound (hM.integrable t).aestronglyMeasurable L ht :
      MemLp (M t) 2 μ).integrable_sq.sub (hB.integrable t)
    convert h using 1
    ext x
    dsimp
    ring
  have hwm : ∀ᵐ x ∂μ, ‖w x * M s x‖ ≤ K * L := by
    filter_upwards [hK, hs] with x hx hx'
    rw [norm_mul]
    exact mul_le_mul hx hx' (norm_nonneg _) ((norm_nonneg _).trans hx)
  have hzero := martingale_weighted_difference hM hst
    (hw.mul (hM.stronglyAdapted s)) hA (K * L) hwm
  have heq := martingale_weighted_difference hB hst hw hA K hK
  let g₁ (x : Ω) := w x * (((M t x)^2 - B t x) - ((M s x)^2 - B s x))
  let g₂ (x : Ω) := (w x * M s x) * (M t x - M s x)
  let g₃ (x : Ω) := w x * (B t x - B s x)
  have h₁ : Integrable g₁ μ := ((hB.integrable t).sub (hB.integrable s)).bdd_mul
    (hw.mono (F.le s)).aestronglyMeasurable hK
  have h₂ : Integrable g₂ μ := ((hM.integrable t).sub (hM.integrable s)).bdd_mul
    ((hw.mul (hM.stronglyAdapted s)).mono (F.le s)).aestronglyMeasurable hwm
  have h₃ : Integrable g₃ μ := (hbₜ.sub hbₛ).bdd_mul (hw.mono (F.le s)).aestronglyMeasurable hK
  have hg₁ : (∫ x in A, g₁ x ∂μ) = 0 := by
    dsimp [g₁]
    rw [show (fun x => w x * (M t x ^ 2 - B t x - (M s x ^ 2 - B s x))) =
      (fun x => w x * (M t x^2 - B t x) - w x * (M s x^2 - B s x)) by
        funext x; rw [mul_sub]]
    rw [integral_sub, heq, sub_self]
    all_goals exact ((hB.integrable _).bdd_mul
      (hw.mono (F.le s)).aestronglyMeasurable hK).integrableOn
  have hg₂ : (∫ x in A, g₂ x ∂μ) = 0 := by
    dsimp [g₂]
    rw [show (fun x => w x * M s x * (M t x - M s x)) =
      (fun x => (w * M s) x * M t x - (w * M s) x * M s x) by
        funext x; simp only [Pi.mul_apply, mul_sub]]
    rw [integral_sub, hzero, sub_self]
    all_goals exact ((hM.integrable _).bdd_mul
      ((hw.mul (hM.stronglyAdapted s)).mono (F.le s)).aestronglyMeasurable hwm).integrableOn
  have he : (fun x => w x * (M t x - M s x)^2) = (g₁ - (2 : ℝ) • g₂) + g₃ := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, g₁, g₂, g₃]
    ring
  calc
    _ = (∫ x in A, (g₁ - (2 : ℝ) • g₂ + g₃) x ∂μ) := by
      apply congrArg (integral (μ.restrict A))
      exact he.trans rfl
    _ = (∫ x in A, (g₁ - (2 : ℝ) • g₂) x ∂μ) + ∫ x in A, g₃ x ∂μ :=
      integral_add' (h₁.sub (h₂.smul (2 : ℝ))).integrableOn h₃.integrableOn
    _ = _ := by
      have hs' := integral_sub' (μ := μ.restrict A) h₁.integrableOn (h₂.smul (2 : ℝ)).integrableOn
      have hm' := integral_smul (μ := μ.restrict A) (2 : ℝ) g₂
      rw [hg₁] at hs'
      rw [hg₂, smul_zero] at hm'
      have hh : (∫ x in A, (g₁ - (2 : ℝ) • g₂) x ∂μ) = 0 := by
        calc
          _ = 0 - (∫ x in A, (2 : ℝ) • g₂ x ∂μ) := hs'
          _ = _ := by rw [hm', sub_zero]
      change (∫ x in A, (g₁ - (2 : ℝ) • g₂) x ∂μ) + (∫ x in A, g₃ x ∂μ) =
        (∫ x in A, g₃ x ∂μ)
      rw [hh, zero_add]

private theorem sqrt_mul_increment_bound {x y x' y' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 ≤ x') (hy' : 0 ≤ y') :
    let d := (x' - x) / x
    let e := (y' - y) / y
    Real.sqrt (x' * y') - Real.sqrt (x * y) ≤
      Real.sqrt (x * y) *
        ((d + e) / 2 - (d - e)^2 / 8 + (|d| + |e|) * (d - e)^2 / 16) := by
  dsimp only
  let d := (x' - x) / x
  let e := (y' - y) / y
  have hd : 1 + d = x' / x := by dsimp [d]; field_simp; ring
  have he : 1 + e = y' / y := by dsimp [e]; field_simp; ring
  let u := Real.sqrt (1 + d)
  let v := Real.sqrt (1 + e)
  have hu : u^2 = 1 + d := Real.sq_sqrt (hd ▸ div_nonneg hx' hx.le)
  have hv : v^2 = 1 + e := Real.sq_sqrt (he ▸ div_nonneg hy' hy.le)
  have hprod : Real.sqrt (x' * y') = Real.sqrt (x * y) * (u * v) := by
    dsimp only [u, v]
    rw [hd, he, ← Real.sqrt_mul (div_nonneg hx' hx.le), div_mul_div_comm,
      Real.sqrt_div (mul_nonneg hx' hy')]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (mul_pos hx hy))]
  have hS : (u + v)^2 ≤ 4 + 2 * (|d| + |e|) := by
    nlinarith [sq_nonneg (u - v), le_abs_self d, le_abs_self e]
  have hD : (d - e)^2 = (u - v)^2 * (u + v)^2 := by
    rw [show d - e = u^2 - v^2 by linarith only [hu, hv]]
    ring
  have hl : (d - e)^2 * (1 / 4 - (|d| + |e|) / 8) ≤ (u - v)^2 := by
    by_cases h : 0 ≤ 1 / 4 - (|d| + |e|) / 8
    · calc
        _ = (u - v)^2 * ((u + v)^2 * (1 / 4 - (|d| + |e|) / 8)) := by rw [hD]; ring
        _ ≤ (u - v)^2 * ((4 + 2 * (|d| + |e|)) * (1 / 4 - (|d| + |e|) / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS h) (sq_nonneg _)
        _ ≤ (u - v)^2 := by
          nth_rw 2 [← mul_one ((u - v)^2)]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|d| + |e|)]) (sq_nonneg _)
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge h)).trans (sq_nonneg _)
  change _ ≤ Real.sqrt (x * y) * ((d + e) / 2 - (d - e)^2 / 8 +
    (|d| + |e|) * (d - e)^2 / 16)
  rw [hprod, ← mul_sub_one]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  nlinarith only [hl, hu, hv]

end SKUpper

namespace SKUpper

open StochasticCalculus

private def elapsedGrid (a b : Level) (n i : ℕ) : Level :=
  projIcc 0 1 zero_le_one ((a : ℝ) + ((b : ℝ) - a) * ((i : ℝ) / n))

private theorem elapsedGrid_mono {a b : Level} (hab : a ≤ b) (n : ℕ) :
    Monotone (elapsedGrid a b n) := by
  intro i j hij
  apply monotone_projIcc
  gcongr
  exact sub_nonneg.mpr hab

private theorem elapsedGrid_zero (a b : Level) (n : ℕ) : elapsedGrid a b n 0 = a := by
  apply Subtype.ext
  simp [elapsedGrid, projIcc_of_mem _ a.property]

private theorem elapsedGrid_end (a b : Level) {n : ℕ} (hn : n ≠ 0) :
    elapsedGrid a b n n = b := by
  apply Subtype.ext
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp [elapsedGrid, div_self hn', projIcc_of_mem _ b.property]

private theorem elapsedGrid_mem {a b : Level} (hab : a ≤ b) {n i : ℕ}
    (hn : n ≠ 0) (hi : i ≤ n) : elapsedGrid a b n i ∈ Icc a b := by
  have hm := elapsedGrid_mono hab n
  exact ⟨(elapsedGrid_zero a b n).ge.trans (hm (Nat.zero_le _)),
    (hm hi).trans (elapsedGrid_end a b hn).le⟩

private theorem elapsedGrid_val {a b : Level} (hab : a ≤ b) {n i : ℕ}
    (hn : n ≠ 0) (hi : i ≤ n) :
    (elapsedGrid a b n i : ℝ) = (a : ℝ) + ((b : ℝ) - a) * ((i : ℝ) / n) := by
  unfold elapsedGrid
  have h₀ : (0 : ℝ) ≤ (i : ℝ) / n := by positivity
  have h₁ : (i : ℝ) / n ≤ 1 := (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
    (by exact_mod_cast hi)
  have hba : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.mpr hab
  have hmem : (a : ℝ) + ((b : ℝ) - a) * ((i : ℝ) / n) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [a.property.1, mul_nonneg hba h₀],
      by nlinarith [b.property.2, mul_le_mul_of_nonneg_left h₁ hba]⟩
  rw [projIcc_of_mem _ hmem]

private theorem elapsedGrid_mesh {a b : Level} (hab : a ≤ b) {n i : ℕ}
    (hi : i < n) :
    dist (elapsedGrid a b n i) (elapsedGrid a b n (i + 1)) ≤ 1 / (n : ℝ) := by
  have hn : 0 < n := (Nat.zero_le i).trans_lt hi
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [dist_comm]
  change dist (elapsedGrid a b n (i + 1) : ℝ) (elapsedGrid a b n i : ℝ) ≤ _
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (show (elapsedGrid a b n i : ℝ) ≤ (elapsedGrid a b n (i + 1) : ℝ) from
      elapsedGrid_mono hab n (Nat.le_succ _))),
    elapsedGrid_val hab hn.ne' (Nat.succ_le_of_lt hi),
    elapsedGrid_val hab hn.ne' (Nat.le_of_lt hi)]
  have he : ((a : ℝ) + ((b : ℝ) - a) * ((↑(i + 1) : ℝ) / n)) -
      ((a : ℝ) + ((b : ℝ) - a) * ((i : ℝ) / n)) = ((b : ℝ) - a) / n := by
    push_cast
    field_simp
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith [a.property.1, b.property.2]) (by positivity)

private theorem elapsedGrid_partition {a b : Level} (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0)
    {ν : Measure Level} {g : Level → ℝ} (hg : IntegrableOn g (Ioc a b) ν) :
    (∑ i ∈ Finset.range n, ∫ r in Ioc (elapsedGrid a b n i) (elapsedGrid a b n (i + 1)),
      g r ∂ν) = ∫ r in Ioc a b, g r ∂ν := by
  let t := elapsedGrid a b n
  have hu : (⋃ i ∈ Finset.range n, Ioc (t i) (t (i + 1))) = Ioc a b := by
    rw [biUnion_Ioc_succ_eq_Ioc t (elapsedGrid_mono hab n) n,
      show t 0 = a from elapsedGrid_zero a b n, show t n = b from elapsedGrid_end a b hn]
  rw [← hu]
  symm
  exact integral_biUnion_finset (Finset.range n) (fun _ _ => measurableSet_Ioc)
    (fun i _ j _ hij => (elapsedGrid_mono hab n).pairwise_disjoint_on_Ioc_succ hij)
    (fun i hi => hg.mono_set (Ioc_subset_Ioc
      (elapsedGrid_mem hab hn (Nat.le_of_lt (Finset.mem_range.mp hi))).1
      (elapsedGrid_mem hab hn (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2))

private theorem elapsedGrid_oscillation {a b : Level} (hab : a ≤ b)
    {g : Level → ℝ} (hg : ContinuousOn g (Icc a b)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i < n + 1,
      ∀ r ∈ Icc (elapsedGrid a b (n + 1) i) (elapsedGrid a b (n + 1) (i + 1)),
        |g (elapsedGrid a b (n + 1) i) - g r| < ε ∧
        |g (elapsedGrid a b (n + 1) (i + 1)) - g r| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  have hd : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat 1)
  filter_upwards [hd.eventually_lt_const hδ] with n hn i hi r hr
  let s := elapsedGrid a b (n + 1) i
  let t := elapsedGrid a b (n + 1) (i + 1)
  have hs : s ∈ Icc a b := elapsedGrid_mem hab n.succ_ne_zero hi.le
  have ht : t ∈ Icc a b := elapsedGrid_mem hab n.succ_ne_zero (Nat.succ_le_of_lt hi)
  have hrt : r ∈ Icc a b := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hbound : dist s t < δ := (elapsedGrid_mesh hab hi).trans_lt hn
  have h₁ : dist s r ≤ dist s t := by
    rw [dist_comm s r, dist_comm s t]
    change dist (r : ℝ) s ≤ dist (t : ℝ) s
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ r from hr.1)),
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hr.1.trans hr.2))]
    exact sub_le_sub_right (show (r : ℝ) ≤ t from hr.2) _
  have h₂ : dist t r ≤ dist s t := by
    rw [dist_comm s t]
    change dist (t : ℝ) r ≤ dist (t : ℝ) s
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ t from hr.2)),
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hr.1.trans hr.2))]
    exact sub_le_sub_left (show (s : ℝ) ≤ r from hr.1) _
  exact ⟨by simpa only [Real.dist_eq] using hδ' s hs r hrt (h₁.trans_lt hbound),
    by simpa only [Real.dist_eq] using hδ' t ht r hrt (h₂.trans_lt hbound)⟩

end SKUpper

namespace SKUpper

private theorem grid_integral_tendsto {a b : Level} (hab : a ≤ b) {ν : Measure Level}
    {w q : Level → ℝ} (hw : ContinuousOn w (Icc a b))
    (hq : IntegrableOn q (Ioc a b) ν) (hwq : IntegrableOn (fun r => w r * q r) (Ioc a b) ν)
    (right : Bool) :
    Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
        w (elapsedGrid a b (n + 1) (if right then i + 1 else i)) *
          ∫ r in Ioc (elapsedGrid a b (n + 1) i) (elapsedGrid a b (n + 1) (i + 1)), q r ∂ν)
      atTop (𝓝 (∫ r in Ioc a b, w r * q r ∂ν)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let Q := ∫ r in Ioc a b, ‖q r‖ ∂ν
  have hQ : 0 ≤ Q := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (Q + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (elapsedGrid_oscillation hab hw δ hδ)
  refine ⟨N, ?_⟩
  intro n hn
  let t := elapsedGrid a b (n + 1)
  let cell := fun i => Ioc (t i) (t (i + 1))
  let x := fun i => t (if right then i + 1 else i)
  have hs (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : cell i ⊆ Ioc a b :=
    Ioc_subset_Ioc (elapsedGrid_mem hab n.succ_ne_zero (Finset.mem_range.mp hi).le).1
      (elapsedGrid_mem hab n.succ_ne_zero (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2
  have hdiff (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      |w (x i) * (∫ r in cell i, q r ∂ν) - ∫ r in cell i, w r * q r ∂ν| ≤
        ∫ r in cell i, δ * ‖q r‖ ∂ν := by
    rw [← integral_const_mul,
      ← integral_sub ((hq.mono_set (hs i hi)).const_mul _) (hwq.mono_set (hs i hi)),
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (((hq.mono_set (hs i hi)).norm).const_mul δ)
    filter_upwards [ae_restrict_mem (show MeasurableSet (cell i) from measurableSet_Ioc)]
      with r hr
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (w (x i) - w r)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hclose := hN n hn i (Finset.mem_range.mp hi) r (Ioc_subset_Icc_self hr)
    cases right
    · simpa [x, t] using hclose.1.le
    · simpa [x, t] using hclose.2.le
  change dist (∑ i ∈ Finset.range (n + 1), w (x i) * ∫ r in cell i, q r ∂ν) _ < _
  rw [Real.dist_eq, ← elapsedGrid_partition hab n.succ_ne_zero hwq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        |w (x i) * (∫ r in cell i, q r ∂ν) - ∫ r in cell i, w r * q r ∂ν| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), ∫ r in cell i, δ * ‖q r‖ ∂ν :=
      Finset.sum_le_sum hdiff
    _ = δ * Q := by
      rw [elapsedGrid_partition hab n.succ_ne_zero (hq.norm.const_mul δ), integral_const_mul]
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < Q + 1)]
      nlinarith only [hε]

end SKUpper

namespace SKUpper

open StochasticCalculus

private theorem grid_expected_integral_tendsto {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Level) [IsFiniteMeasure ν]
    {a b : Level} (hab : a ≤ b) (A : Set Ω)
    (w q : Level → Ω → ℝ) (W Q : ℝ) (hW : 0 ≤ W) (_hQ : 0 ≤ Q)
    (hwm : Measurable (Function.uncurry w)) (hqm : Measurable (Function.uncurry q))
    (hw : ∀ᵐ x ∂μ, ContinuousOn (fun r => w r x) (Icc a b))
    (hwb : ∀ᵐ x ∂μ, ∀ r ∈ Icc a b, ‖w r x‖ ≤ W)
    (hqb : ∀ᵐ x ∂μ, ∀ᵐ r ∂ν, ‖q r x‖ ≤ Q) (right : Bool) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      ∫ x in A, w (elapsedGrid a b (n + 1) (if right then i + 1 else i)) x *
        (∫ r in Ioc (elapsedGrid a b (n + 1) i) (elapsedGrid a b (n + 1) (i + 1)),
          q r x ∂ν) ∂μ)
      atTop (𝓝 (∫ x in A, ∫ r in Ioc a b, w r x * q r x ∂ν ∂μ)) := by
  let t := fun n i => elapsedGrid a b (n + 1) i
  let term (n i : ℕ) (x : Ω) := w (t n (if right then i + 1 else i)) x *
    ∫ r in Ioc (t n i) (t n (i + 1)), q r x ∂ν
  have hm (n i : ℕ) : StronglyMeasurable (term n i) :=
    (hwm.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.mul
      (hqm.stronglyMeasurable.integral_prod_left' (μ := ν.restrict (Ioc (t n i) (t n (i + 1)))))
  have bound (n i : ℕ) (hi : i < n + 1) (x : Ω)
      (hxw : ∀ r ∈ Icc a b, ‖w r x‖ ≤ W) (hxq : ∀ᵐ r ∂ν, ‖q r x‖ ≤ Q) :
      ‖term n i x‖ ≤ W * Q * ν.real (Ioc (t n i) (t n (i + 1))) := by
    have hti : (if right then i + 1 else i) ≤ n + 1 := by split <;> omega
    dsimp only [term]
    rw [norm_mul, mul_assoc]
    apply mul_le_mul (hxw _ (elapsedGrid_mem hab n.succ_ne_zero hti)) _ (norm_nonneg _) hW
    exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
      (ae_restrict_of_ae hxq)
  have hbound (n i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ∀ᵐ x ∂μ, ‖term n i x‖ ≤ W * Q * ν.real (Ioc (t n i) (t n (i + 1))) := by
    filter_upwards [hwb, hqb] with x hx hx'
    exact bound n i (Finset.mem_range.mp hi) x hx hx'
  have hInt (n i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      Integrable (term n i) (μ.restrict A) :=
    (integrable_of_ae_norm_le (hm n i).aestronglyMeasurable (hbound n i hi)).integrableOn
  have hDCT : Tendsto (fun n : ℕ => ∫ x in A, (∑ i ∈ Finset.range (n + 1), term n i) x ∂μ)
      atTop (𝓝 (∫ x in A, ∫ r in Ioc a b, w r x * q r x ∂ν ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => W * Q * ν.real (Ioc a b)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (Finset.stronglyMeasurable_sum _ (fun i _ => hm n i)).aestronglyMeasurable
    · intro n
      apply ae_restrict_of_ae
      filter_upwards [hwb, hqb] with x hx hx'
      simp only [Finset.sum_apply]
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), ‖term n i x‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (n + 1), W * Q * ν.real (Ioc (t n i) (t n (i + 1))) :=
          Finset.sum_le_sum fun i hi => bound n i (Finset.mem_range.mp hi) x hx hx'
        _ = _ := by
          rw [← Finset.mul_sum]
          congr 1
          simpa only [setIntegral_const, smul_eq_mul, mul_one] using elapsedGrid_partition hab
            n.succ_ne_zero (ν := ν) (integrable_const (1 : ℝ)).integrableOn
    · apply ae_restrict_of_ae
      filter_upwards [hw, hwb, hqb] with x hx hxw hxq
      have hq : Integrable (fun r => q r x) ν :=
        integrable_of_ae_norm_le (hqm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hxq
      have hwq : IntegrableOn (fun r => w r x * q r x) (Ioc a b) ν := by
        refine hq.integrableOn.bdd_mul (c := W)
          (hwm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact hxw r (Ioc_subset_Icc_self hr)
      simpa only [Finset.sum_apply, term, t] using grid_integral_tendsto hab hx hq.integrableOn hwq right
  convert hDCT using 1
  funext n
  simpa only [Finset.sum_apply, term, t] using (integral_finsetSum _ (fun i hi => hInt n i hi)).symm

end SKUpper

namespace SKUpper

private theorem measurable_spinCoordinate {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a : Level} (hX : X.IsCompatible a) (i : Fin D.N) :
    Measurable (X.spinCoordinate i) := by
  exact (measurable_of_finite
    (fun σ : Configuration D.N => Paper.spinSign (σ i) / Real.sqrt D.N)).comp
    (measurable_snd.comp hX.1)

private theorem spinCoordinate_bound {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (i : Fin D.N) (x : Ω) : |X.spinCoordinate i x| ≤ 1 := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hsq : (1 : ℝ) ≤ Real.sqrt D.N := by
    simpa using Real.sqrt_le_sqrt hN
  simp only [ElapsedExperiment.spinCoordinate, abs_div, Paper.abs_spinSign,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_one (zero_lt_one.trans_le hsq)).mpr hsq

private theorem tail_covariance_at_level
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] {X : ElapsedExperiment D Ω}
    {a q : Level} (hX : X.IsCompatible a)
    (hq : X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {V : Ω → Field D.N} (hV : X.Direction V) (c : ℝ) (upper : Bool) :
    let d : ℝ := if upper then 1 else -1
    let E := tailEvent V c upper
    let I := X.eventIndicator E
    let C := fun x => ∑ i, (d * V x i) * X.eventCovariance a q E i x
    ∀ᵐ x ∂(X.law : Measure Ω), 0 ≤ C x ∧
      X.project a q I x * (d * c - d * X.project a q (X.spinDot V) x) ≤ C x := by
  dsimp only
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let mc : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (μ := P)
  let Q := P.completion
  have : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  let G : MeasurableSpace Ωc := X.past a q
  letI : MeasurableSpace Ωc := mc
  let d : ℝ := if upper then 1 else -1
  let E := tailEvent V c upper
  let I : Ωc → ℝ := X.eventIndicator E
  let v (i : Fin D.N) (x : Ωc) := d * V x i
  let s (i : Fin D.N) : Ωc → ℝ := X.spinCoordinate i
  let F (x : Ωc) := ∑ i, v i x * s i x
  let f : Ωc → ℝ := X.spinDot V
  have hd : |d| = 1 := by cases upper <;> simp [d]
  have hF : F = d • f := by
    funext x
    change (∑ i, (d * V x i) * (Paper.spinSign ((X.sample x).2 i) / Real.sqrt D.N)) =
      d * ((∑ i, V x i * Paper.spinSign ((X.sample x).2 i)) / Real.sqrt D.N)
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmI : @Measurable Ωc ℝ mc inferInstance I :=
    ((@measurable_eventIndicator D Ω m X a hX E (measurable_tailEvent hV c upper)).comp
      (completion_id_preserving P).measurable)
  have hI (x : Ωc) : I x = 0 ∨ I x = 1 := by
    dsimp [I, ElapsedExperiment.eventIndicator]
    split <;> simp
  have hs (i : Fin D.N) : @Measurable Ωc ℝ mc inferInstance (s i) :=
    (@measurable_spinCoordinate D Ω m X a hX i).comp (completion_id_preserving P).measurable
  have hv (i : Fin D.N) : StronglyMeasurable[G] (v i) := by
    have hx := ((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp hV.1).mono
      (entry_le_elapsedPast X a q) le_rfl
    exact (measurable_const.mul hx).stronglyMeasurable
  have hvs (i : Fin D.N) : ∀ᵐ x ∂Q, ‖v i x‖ ≤ 1 :=
    hV.2.mono fun x hx => by
      rw [Real.norm_eq_abs, show v i x = d * V x i from rfl, abs_mul, hd, one_mul,
        ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (V x) i).trans hx
  have hIs (x : Ωc) : ‖I x‖ ≤ 1 := (hI x).elim (by simp_all) (by simp_all)
  have hss (i : Fin D.N) (x : Ωc) : ‖s i x‖ ≤ 1 := spinCoordinate_bound X i x
  have hII : Integrable I Q :=
    integrable_of_ae_norm_le (μ := Q) hmI.aestronglyMeasurable (ae_of_all Q hIs)
  have hsi (i : Fin D.N) : Integrable (s i) Q :=
    integrable_of_ae_norm_le (μ := Q) (hs i).aestronglyMeasurable (ae_of_all Q (hss i))
  have hIsi (i : Fin D.N) : Integrable (I * s i) Q :=
    (hsi i).bdd_mul hmI.aestronglyMeasurable (ae_of_all Q hIs)
  have hvsi (i : Fin D.N) : Integrable (v i * s i) Q :=
    (hsi i).bdd_mul ((hv i).mono hq).aestronglyMeasurable (hvs i)
  have hvIsi (i : Fin D.N) : Integrable (v i * (I * s i)) Q :=
    (hIsi i).bdd_mul ((hv i).mono hq).aestronglyMeasurable (hvs i)
  have hFi : Integrable F Q := by
    simpa only [F, Finset.sum_apply, Pi.mul_apply] using
      integrable_finsetSum Finset.univ (fun i _ => hvsi i)
  have hIFi : Integrable (fun x => I x * F x) Q :=
    hFi.bdd_mul hmI.aestronglyMeasurable (ae_of_all Q hIs)
  have hcut (x : Ωc) :
      (d * c) * I x ≤ I x * F x ∧ F x - I x * F x ≤ (d * c) * (1 - I x) := by
    have he := congrFun (tailEvent_indicator X V c upper) x
    have hf' := congrFun hF x
    change I x = _ at he
    change F x = d * f x at hf'
    rw [he, hf']
    cases upper
    · have he' : elapsedIndicator {y | X.spinDot V y ≤ c} x =
          if f x ≤ c then 1 else 0 := rfl
      change (d * c) * elapsedIndicator {y | X.spinDot V y ≤ c} x ≤
        elapsedIndicator {y | X.spinDot V y ≤ c} x * (d * f x) ∧
        d * f x - elapsedIndicator {y | X.spinDot V y ≤ c} x * (d * f x) ≤
          (d * c) * (1 - elapsedIndicator {y | X.spinDot V y ≤ c} x)
      rw [he']
      by_cases hx : f x ≤ c <;> simp [d, hx] <;> try linarith
    · have he' : elapsedIndicator {y | c ≤ X.spinDot V y} x =
          if c ≤ f x then 1 else 0 := rfl
      change (d * c) * elapsedIndicator {y | c ≤ X.spinDot V y} x ≤
        elapsedIndicator {y | c ≤ X.spinDot V y} x * (d * f x) ∧
        d * f x - elapsedIndicator {y | c ≤ X.spinDot V y} x * (d * f x) ≤
          (d * c) * (1 - elapsedIndicator {y | c ≤ X.spinDot V y} x)
      rw [he']
      by_cases hx : c ≤ f x <;> simp [d, hx] <;> try linarith
  have hsign := condExp_event_sign (m := mc) (μ := Q) (G := G) hq hII hFi hIFi (d * c)
    (ae_of_all Q fun x => (hI x).elim (by simp_all) (by simp_all))
    (ae_of_all Q fun x => (hI x).elim (by simp_all) (by simp_all))
    (ae_of_all Q fun x => (hcut x).1) (ae_of_all Q fun x => (hcut x).2)
  have hcov := weighted_covariance (m := mc) (μ := Q) (G := G) hsi hIsi hv hvsi hvIsi
  have hexp : Q[F | G] =ᵐ[Q] d • Q[f | G] := by
    rw [hF]
    exact condExp_smul d f G
  change ∀ᵐ x ∂Q, _
  filter_upwards [hsign, hcov, hexp] with x hx hc he
  change (∑ i, v i x * X.eventCovariance a q E i x) = _ at hc
  change 0 ≤ (∑ i, v i x * X.eventCovariance a q E i x) ∧
    Q[I | G] x * (d * c - d * Q[f | G] x) ≤ _
  rw [hc]
  refine ⟨hx.2, ?_⟩
  have hh := sub_le_sub_right hx.1 (Q[I | G] x * Q[F | G] x)
  change Q[F | G] x = d * Q[f | G] x at he
  change Q[I | G] x * (d * c - d * Q[f | G] x) ≤
    Q[(fun x => I x * F x) | G] x - Q[I | G] x * Q[F | G] x
  rw [← he]
  linarith only [hh, show Q[I | G] x * (d * c - Q[F | G] x) =
    d * c * Q[I | G] x - Q[I | G] x * Q[F | G] x by ring]

end SKUpper

namespace SKUpper

open StochasticCalculus

private def gridOscillation {Ω : Type} (a b : Level) (p q : Level → Ω → ℝ)
    (n : ℕ) (x : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr n.succ_ne_zero) fun i =>
    |p (elapsedGrid a b (n + 1) (i + 1)) x - p (elapsedGrid a b (n + 1) i) x| +
    |q (elapsedGrid a b (n + 1) (i + 1)) x - q (elapsedGrid a b (n + 1) i) x|

private theorem gridOscillation_nonneg {Ω : Type} (a b : Level) (p q : Level → Ω → ℝ)
    (n : ℕ) (x : Ω) : 0 ≤ gridOscillation a b p q n x := by
  unfold gridOscillation
  apply le_trans _ (Finset.le_sup' _ (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  positivity

private theorem gridOscillation_limit {Ω : Type} {a b : Level} (hab : a ≤ b)
    {p q : Level → Ω → ℝ} {x : Ω}
    (hp : ContinuousOn (fun t => p t x) (Icc a b))
    (hq : ContinuousOn (fun t => q t x) (Icc a b)) :
    Tendsto (fun n => gridOscillation a b p q n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [elapsedGrid_oscillation hab hp (ε / 2) (by positivity),
    elapsedGrid_oscillation hab hq (ε / 2) (by positivity)] with n hp' hq'
  have h0 : 0 ≤ gridOscillation a b p q n x :=
    gridOscillation_nonneg a b p q n x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  apply (Finset.sup'_lt_iff _).mpr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hc : elapsedGrid a b (n + 1) (i + 1) ∈
      Icc (elapsedGrid a b (n + 1) i) (elapsedGrid a b (n + 1) (i + 1)) :=
    ⟨elapsedGrid_mono hab (n + 1) (Nat.le_succ _), le_rfl⟩
  rw [abs_sub_comm (p _ x), abs_sub_comm (q _ x)]
  linarith only [(hp' i hi' _ hc).1, (hq' i hi' _ hc).1]

private theorem gridOscillation_measurable {Ω : Type} [MeasurableSpace Ω]
    (a b : Level) {p q : Level → Ω → ℝ}
    (hp : ∀ r, Measurable (p r)) (hq : ∀ r, Measurable (q r)) (n : ℕ) :
    Measurable (gridOscillation a b p q n) := by
  let f (i : ℕ) (x : Ω) :=
    |p (elapsedGrid a b (n+1) (i+1)) x - p (elapsedGrid a b (n+1) i) x| +
      |q (elapsedGrid a b (n+1) (i+1)) x - q (elapsedGrid a b (n+1) i) x|
  have h (i : ℕ) : Measurable (f i) :=
    (((hp _).sub (hp _)).abs).add (((hq _).sub (hq _)).abs)
  let hn := Finset.nonempty_range_iff.mpr n.succ_ne_zero
  have he : gridOscillation a b p q n = (Finset.range (n+1)).sup' hn f := by
    funext x
    exact (Finset.sup'_apply hn f x).symm
  rw [he]
  exact Finset.measurable_sup' hn (fun i _ => h i)

private theorem grid_error_limit {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration Level m}
    {a b : Level} (hab : a ≤ b) {p q : Level → Ω → ℝ}
    (hp : Martingale p F μ) (hq : Martingale q F μ)
    (hpC : ∀ᵐ x ∂μ, ContinuousOn (fun t => p t x) (Icc a b))
    (hqC : ∀ᵐ x ∂μ, ContinuousOn (fun t => q t x) (Icc a b))
    (hpB : ∀ t, ∀ᵐ x ∂μ, p t x ∈ Icc (0 : ℝ) 1)
    (hqB : ∀ t, ∀ᵐ x ∂μ, q t x ∈ Icc (0 : ℝ) 1) (A : Set Ω) :
    Tendsto (fun n : ℕ =>
      ∫ x in A, gridOscillation a b p q n x *
        (discreteQuadraticSum (p ∘ elapsedGrid a b (n + 1)) (n + 1) x +
          discreteQuadraticSum (q ∘ elapsedGrid a b (n + 1)) (n + 1) x) ∂μ)
      atTop (𝓝 0) := by
  let M := gridOscillation a b p q
  let P n := discreteQuadraticSum (p ∘ elapsedGrid a b (n + 1)) (n + 1)
  let Q n := discreteQuadraticSum (q ∘ elapsedGrid a b (n + 1)) (n + 1)
  have hpM (t : Level) := (hp.stronglyAdapted t).mono (F.le t)
  have hqM (t : Level) := (hq.stronglyAdapted t).mono (F.le t)
  have hm (n : ℕ) : Measurable (M n) := gridOscillation_measurable a b
    (fun r => (hpM r).measurable) (fun r => (hqM r).measurable) n
  have hm0 (n : ℕ) (x : Ω) : 0 ≤ M n x :=
    gridOscillation_nonneg a b p q n x
  have hmB (n : ℕ) : ∀ᵐ x ∂μ, ‖M n x‖ ≤ 2 := by
    filter_upwards [ae_all_iff.mpr (fun i : ℕ => hpB (elapsedGrid a b (n+1) i)),
      ae_all_iff.mpr (fun i : ℕ => hqB (elapsedGrid a b (n+1) i))] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hm0 n x)]
    apply (Finset.sup'_le_iff _ _).mpr
    intro i _
    have h₁ : |p (elapsedGrid a b (n+1) (i+1)) x - p (elapsedGrid a b (n+1) i) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hx (i+1)).1, (hx i).2], by linarith [(hx (i+1)).2, (hx i).1]⟩
    have h₂ : |q (elapsedGrid a b (n+1) (i+1)) x - q (elapsedGrid a b (n+1) i) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hy (i+1)).1, (hy i).2], by linarith [(hy (i+1)).2, (hy i).1]⟩
    linarith only [h₁, h₂]
  have mp (r : Level) : MemLp (p r) 4 μ :=
    .of_bound (hpM r).aestronglyMeasurable 1 ((hpB r).mono fun x hx =>
      by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have mq (r : Level) : MemLp (q r) 4 μ :=
    .of_bound (hqM r).aestronglyMeasurable 1 ((hqB r).mono fun x hx =>
      by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hP2 (n : ℕ) : MemLp (P n) 2 μ :=
    memLp_two_discreteQuadraticSum (fun i => mp (elapsedGrid a b (n+1) i)) _
  have hQ2 (n : ℕ) : MemLp (Q n) 2 μ :=
    memLp_two_discreteQuadraticSum (fun i => mq (elapsedGrid a b (n+1) i)) _
  have hup {r : Level} :
      (∫ x, p r x ^ 4 ∂μ) ≤ μ.real univ := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      integral_mono_ae (integrable_pow_four_of_memLp_four (mp r)) (integrable_const (1 : ℝ))
        ((hpB r).mono fun x hx => pow_le_one₀ hx.1 hx.2)
  have huq {r : Level} :
      (∫ x, q r x ^ 4 ∂μ) ≤ μ.real univ := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      integral_mono_ae (integrable_pow_four_of_memLp_four (mq r)) (integrable_const (1 : ℝ))
        ((hqB r).mono fun x hx => pow_le_one₀ hx.1 hx.2)
  have hPbound (n : ℕ) : (∫ x, P n x ^ 2 ∂μ) ≤ 10 * μ.real univ :=
    (Martingale.integral_sq_discreteQuadraticSum_le
      (martingale_comp_monotone hp _ (elapsedGrid_mono hab (n+1)))
      (fun i => mp _) (n+1)).trans (by gcongr; exact hup)
  have hQbound (n : ℕ) : (∫ x, Q n x ^ 2 ∂μ) ≤ 10 * μ.real univ :=
    (Martingale.integral_sq_discreteQuadraticSum_le
      (martingale_comp_monotone hq _ (elapsedGrid_mono hab (n+1)))
      (fun i => mq _) (n+1)).trans (by gcongr; exact huq)
  have hsumBound (n : ℕ) : (∫ x in A, (P n x + Q n x)^2 ∂μ) ≤ 40 * μ.real univ := by
    have hI : Integrable (fun x => (P n x + Q n x)^2) μ := ((hP2 n).add (hQ2 n)).integrable_sq
    calc
      _ ≤ ∫ x, (P n x + Q n x)^2 ∂μ :=
        setIntegral_le_integral hI (ae_of_all μ fun _ => sq_nonneg _)
      _ ≤ ∫ x, 2 * ((P n x)^2 + (Q n x)^2) ∂μ :=
        integral_mono hI (((hP2 n).integrable_sq.add (hQ2 n).integrable_sq).const_mul 2)
          (fun x => by nlinarith [sq_nonneg (P n x - Q n x)])
      _ ≤ _ := by
        rw [integral_const_mul, integral_add (hP2 n).integrable_sq (hQ2 n).integrable_sq]
        linarith only [hPbound n, hQbound n]
  have hmT : Tendsto (fun n => ∫ x in A, (M n x)^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := Ω) (μ := μ.restrict A) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 4)
    · exact fun n => ((hm n).pow_const _).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply ae_restrict_of_ae
      filter_upwards [hmB n] with x hx
      have hm := hm0 n x
      rw [Real.norm_of_nonneg hm] at hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ hm hx 2
    · apply ae_restrict_of_ae
      filter_upwards [hpC, hqC] with x hx hy
      simpa using (gridOscillation_limit hab hx hy).pow 2
  let Z n := Real.sqrt (∫ x in A, (M n x)^2 ∂μ) * Real.sqrt (40 * μ.real univ)
  have hZ : Tendsto Z atTop (𝓝 0) := by
    simpa [Z] using (Real.continuous_sqrt.continuousAt.tendsto.comp hmT).mul_const
      (Real.sqrt (40 * μ.real univ))
  apply squeeze_zero _ _ hZ
  · intro n
    apply integral_nonneg
    intro x
    exact mul_nonneg (hm0 n x) (add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro n
    have hmL : MemLp (M n) 2 (μ.restrict A) :=
      (MemLp.of_bound (hm n).aestronglyMeasurable 2 (hmB n) : MemLp (M n) 2 μ).restrict A
    have hL : MemLp (P n + Q n) 2 (μ.restrict A) := ((hP2 n).add (hQ2 n)).restrict A
    have hraw := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict A)
      (show (2 : ℝ).HolderConjugate 2 from by norm_num [Real.holderConjugate_iff])
      (ae_of_all _ (hm0 n)) (ae_of_all _ fun x =>
        add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (show MemLp (M n) (ENNReal.ofReal 2) (μ.restrict A) by simpa using hmL)
      (show MemLp (P n + Q n) (ENNReal.ofReal 2) (μ.restrict A) by simpa using hL)
    have hc := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsumBound n))
      (Real.sqrt_nonneg (∫ x in A, (M n x)^2 ∂μ))
    have hraw' : (∫ x in A, M n x * (P n x + Q n x) ∂μ) ≤
        Real.sqrt (∫ x in A, (M n x)^2 ∂μ) * Real.sqrt (∫ x in A, (P n x + Q n x)^2 ∂μ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      simpa [P, Q, Real.rpow_two, Pi.add_apply, discreteQuadraticSum] using hraw
    exact hraw'.trans hc

end SKUpper

namespace SKUpper

private theorem covariance_bounded_integrable {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a r : Level} (hX : X.IsCompatible a)
    (hr : X.past a r ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) (i : Fin D.N) :
    Integrable (X.eventCovariance a r E i) (X.law : Measure Ω).completion ∧
      ∀ᵐ x ∂(X.law : Measure Ω), |X.eventCovariance a r E i x| ≤ 2 := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let Q := P.completion
  let mc : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (μ := P)
  let G : MeasurableSpace Ωc := X.past a r
  letI : MeasurableSpace Ωc := mc
  have : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  let I : Ωc → ℝ := X.eventIndicator E
  let S : Ωc → ℝ := X.spinCoordinate i
  have hmI : @Measurable Ωc ℝ mc inferInstance I :=
    (@measurable_eventIndicator D Ω m X a hX E hE).comp (completion_id_preserving P).measurable
  have hmS : @Measurable Ωc ℝ mc inferInstance S :=
    (@measurable_spinCoordinate D Ω m X a hX i).comp (completion_id_preserving P).measurable
  have hIb (x : Ωc) : |I x| ≤ 1 := by dsimp [I, ElapsedExperiment.eventIndicator]; split <;> norm_num
  have hSb (x : Ωc) : |S x| ≤ 1 := spinCoordinate_bound X i x
  have hISb (x : Ωc) : |(I * S) x| ≤ 1 := by
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_one₀ (hIb x) (abs_nonneg _) (hSb x)
  have hI : Integrable I Q :=
    integrable_of_ae_norm_le (μ := Q) hmI.aestronglyMeasurable (ae_of_all Q hIb)
  have hS : Integrable S Q :=
    integrable_of_ae_norm_le (μ := Q) hmS.aestronglyMeasurable (ae_of_all Q hSb)
  have hIS : Integrable (I * S) Q :=
    integrable_of_ae_norm_le (μ := Q) (hmI.mul hmS).aestronglyMeasurable (ae_of_all Q hISb)
  have hbound : ∀ᵐ x ∂Q, |Q[I * S | G] x - Q[I | G] x * Q[S | G] x| ≤ 2 := by
    filter_upwards [norm_condExp_le_of_bound (m := mc) hr hI (ae_of_all Q hIb),
      norm_condExp_le_of_bound (m := mc) hr hS (ae_of_all Q hSb),
      norm_condExp_le_of_bound (m := mc) hr hIS (ae_of_all Q hISb)] with x h₁ h₂ h₃
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_one₀ h₁ (abs_nonneg _) h₂
    linarith only [h, h₃]
  refine ⟨?_, hbound⟩
  change Integrable (fun x => Q[I * S | G] x - Q[I | G] x * Q[S | G] x) Q
  exact integrable_of_ae_norm_le (μ := Q) ((stronglyMeasurable_condExp.mono hr).sub
    ((stronglyMeasurable_condExp.mono hr).mul (stronglyMeasurable_condExp.mono hr))).aestronglyMeasurable
    hbound

private theorem strict_future_has_directional_sign
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] {X : ElapsedExperiment D Ω} {a z : Level}
    (hX : X.IsCompatible a) (haz : a ≤ z)
    (hPast : ∀ r : Level, a ≤ r →
      X.past a r ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {V : Ω → Field D.N} (hV : X.Direction V) (c : ℝ) (upper : Bool)
    {J : Level × Level × Ω → Field D.N} (hJ : Measurable J)
    (hJver : ∀ r : Level, z < r → ∀ i : Fin D.N,
      (fun x => J (z,r,x) i) =ᵐ[(X.law : Measure Ω)]
        X.project a z (X.eventCovariance a r (tailEvent V c upper) i)) :
    let d : ℝ := if upper then 1 else -1
    ∀ᵐ x ∂(X.law : Measure Ω),
      0 ≤ ∑ i, (d * V x i) * ∫ r in Ioi z, J (z,r,x) i ∂freeMeasure D := by
  dsimp only
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let mc : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (μ := P)
  let Q := P.completion
  let G : MeasurableSpace Ωc := X.past a z
  letI : MeasurableSpace Ωc := mc
  let ν := (freeMeasure D).restrict (Ioi z)
  let d : ℝ := if upper then 1 else -1
  let E := tailEvent V c upper
  let v (i : Fin D.N) (x : Ω) := d * V x i
  have : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  have : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hG : G ≤ mc := hPast z haz
  have hE := measurable_tailEvent hV c upper
  have hv (i : Fin D.N) : @StronglyMeasurable Ωc ℝ _ G (v i) := by
    have hh := ((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp hV.1).mono
      (entry_le_elapsedPast X a z) le_rfl
    exact (measurable_const.mul hh).stronglyMeasurable
  have hvb (i : Fin D.N) : ∀ᵐ x ∂Q, ‖v i x‖ ≤ 1 := hV.2.mono fun x hx => by
    have hd : |d| = 1 := by cases upper <;> simp [d]
    rw [Real.norm_eq_abs, show v i x = d * V x i from rfl, abs_mul, hd, one_mul, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (V x) i).trans hx
  have hvm (i : Fin D.N) : @Measurable Ω ℝ m inferInstance (v i) :=
    (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp
      hV.1)).mono hX.2.2.2.1 le_rfl
  let j (i : Fin D.N) (u : Level × Ω) := J (z,u.1,u.2) i
  have hjm (i : Fin D.N) : @Measurable (Level × Ω) ℝ (.prod inferInstance m) inferInstance (j i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp
      (hJ.comp (measurable_const.prodMk measurable_id))
  have hsec (r : Level) (hzr : z < r) :
      ∀ᵐ x ∂P, (∀ i, |j i (r,x)| ≤ 2) ∧ 0 ≤ ∑ i, v i x * j i (r,x) := by
    let f (i : Fin D.N) := X.eventCovariance a r E i
    have hfr (i : Fin D.N) := covariance_bounded_integrable hX (hPast r (haz.trans hzr.le)) hE i
    have hfi (i : Fin D.N) : Integrable (f i) Q := (hfr i).1
    have hvfi (i : Fin D.N) : Integrable (v i * f i) Q :=
      (hfi i).bdd_mul ((hv i).mono hG).aestronglyMeasurable (hvb i)
    have hnonneg : 0 ≤ᵐ[Q] (fun x => ∑ i, v i x * f i x) :=
      (tail_covariance_at_level hX (hPast r (haz.trans hzr.le)) hV c upper).mono
        fun _ h => h.1
    have hnonneg' := (condExp_nonneg (m := G) hnonneg).trans_eq
      (condExp_weighted_sum (m := mc) (μ := Q) (G := G) hfi hv hvfi)
    have hb (i : Fin D.N) : ∀ᵐ x ∂Q, |Q[f i | G] x| ≤ 2 :=
      norm_condExp_le_of_bound (m := mc) hG (hfi i) (hfr i).2
    have hve (i : Fin D.N) : (fun x : Ωc => j i (r,x)) =ᵐ[Q] Q[f i | G] :=
      hJver r hzr i
    change ∀ᵐ x ∂Q, _
    filter_upwards [ae_all_iff.mpr hb, ae_all_iff.mpr hve, hnonneg'] with x hb hv hx
    simp_rw [hv]
    exact ⟨hb, hx⟩
  have hprod : ∀ᵐ u ∂ν.prod P, (∀ i, |j i u| ≤ 2) ∧ 0 ≤ ∑ i, v i u.2 * j i u := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hsec r hr
    · apply MeasurableSet.inter
      · have hset : {u : Level × Ω | ∀ i, |j i u| ≤ 2} =
            ⋂ i : Fin D.N, {u | |j i u| ≤ (2 : ℝ)} := by
          ext u
          simp
        change MeasurableSet ({u : Level × Ω | ∀ i, |j i u| ≤ (2:ℝ)} : Set (Level × Ω))
        rw [hset]
        exact MeasurableSet.iInter (fun i => measurableSet_le (hjm i).abs measurable_const)
      · exact measurableSet_le (measurable_const (a := (0 : ℝ)))
          (Finset.measurable_sum _ fun i _ => ((hvm i).comp measurable_snd).mul (hjm i))
  have hsec' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  filter_upwards [hsec'] with x hx
  have hji (i : Fin D.N) : Integrable (fun r => j i (r,x)) ν :=
    integrable_of_ae_norm_le ((hjm i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (hx.mono fun _ h => h.1 i)
  have hpos := integral_nonneg_of_ae (μ := ν) (hx.mono fun _ h => h.2)
  change 0 ≤ ∫ r, ∑ i, v i x * j i (r,x) ∂ν at hpos
  rw [integral_finsetSum _ (fun i _ => (hji i).const_mul (v i x))] at hpos
  simpa only [integral_const_mul, j, ν, v, d] using hpos

end SKUpper

namespace SKUpper

private theorem contrast_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : ℝ) (x y : E) :
    ‖u • x - v • y‖ ^ 2 =
      (u^2 + u*v) * ‖x‖^2 + (v^2 + u*v) * ‖y‖^2 - (u*v) * ‖x+y‖^2 := by
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private theorem sqrt_mul_increment_weighted {p q p' q' w w' k B ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hw : 0 ≤ w) (hB : w ≤ B) (hW : w' - w ≤ w' * k) :
    let H := Real.sqrt ((p+ε)*(q+ε))
    let H' := Real.sqrt ((p'+ε)*(q'+ε))
    let d := (p'-p)/(p+ε)
    let e := (q'-q)/(q+ε)
    w' * H' - w * H ≤
      w * H * d / 2 + w * H * e / 2 - w * H * (d-e)^2 / 8 +
        (B / ε^3) * ((|p'-p| + |q'-q|) * ((p'-p)^2 + (q'-q)^2)) +
        w' * H' * k := by
  dsimp only
  let H := Real.sqrt ((p+ε)*(q+ε))
  let H' := Real.sqrt ((p'+ε)*(q'+ε))
  let d := (p'-p)/(p+ε)
  let e := (q'-q)/(q+ε)
  have hB₀ := hw.trans hB
  have hH := Real.sqrt_nonneg ((p+ε)*(q+ε))
  have hH' := Real.sqrt_nonneg ((p'+ε)*(q'+ε))
  have hU : H ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by
      have h := mul_le_mul (show p+ε ≤ 2 by linarith [hp.2])
        (show q+ε ≤ 2 by linarith [hq.2]) (by linarith [hq.1]) (by norm_num : (0:ℝ) ≤ 2)
      norm_num at h ⊢
      exact h⟩
  have hd : |d| ≤ |p'-p| / ε := by
    dsimp only [d]
    rw [abs_div, abs_of_nonneg (add_nonneg hp.1 hε.le)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith [hp.1])
  have he : |e| ≤ |q'-q| / ε := by
    dsimp only [e]
    rw [abs_div, abs_of_nonneg (add_nonneg hq.1 hε.le)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith [hq.1])
  have hde : |d|+|e| ≤ (|p'-p|+|q'-q|)/ε := by
    rw [add_div]
    exact add_le_add hd he
  have hd2 : d^2 ≤ (p'-p)^2 / ε^2 := by
    simpa only [div_pow, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg d) hd 2
  have he2 : e^2 ≤ (q'-q)^2 / ε^2 := by
    simpa only [div_pow, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg e) he 2
  have hD : (d-e)^2 ≤ 2 * (((p'-p)^2 + (q'-q)^2) / ε^2) := by
    rw [add_div]
    nlinarith only [hd2, he2, sq_nonneg (d+e)]
  have hR : w*H*(|d|+|e|)*(d-e)^2/16 ≤
      B / ε^3 * ((|p'-p|+|q'-q|)*((p'-p)^2+(q'-q)^2)) := by
    calc
      _ ≤ (B*2)*((|p'-p|+|q'-q|)/ε)*
          (2*(((p'-p)^2 + (q'-q)^2)/ε^2))/16 := by
        gcongr
      _ = (B / ε^3 * ((|p'-p|+|q'-q|)*((p'-p)^2+(q'-q)^2)))/4 := by
        field_simp
        ring
      _ ≤ _ := by
        have hn : 0 ≤ B / ε^3 * ((|p'-p|+|q'-q|)*((p'-p)^2+(q'-q)^2)) := by positivity
        linarith only [hn]
  have hS := mul_le_mul_of_nonneg_left
    (sqrt_mul_increment_bound (x := p+ε) (y := q+ε) (x' := p'+ε) (y' := q'+ε)
      (by linarith [hp.1]) (by linarith [hq.1]) (by linarith [hp'.1]) (by linarith [hq'.1])) hw
  simp only [add_sub_add_right_eq_sub] at hS
  change w * (H'-H) ≤ w * (H * ((d+e)/2-(d-e)^2/8+(|d|+|e|)*(d-e)^2/16)) at hS
  have hTime := mul_le_mul_of_nonneg_right hW hH'
  change w' * H' - w * H ≤ _
  linarith only [hS, hTime, hR]

end SKUpper

namespace SKUpper

open StochasticCalculus

private theorem contrast_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {u v w c₁ c₂ c₃ f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (he₁ : ∀ x, f₁ x = w x * (u x ^ 2 + u x * v x) * c₁ x)
    (he₂ : ∀ x, f₂ x = w x * (v x ^ 2 + u x * v x) * c₂ x)
    (he₃ : ∀ x, f₃ x = w x * (u x * v x) * c₃ x) :
    (∫ x, w x * ((u x ^ 2 + u x*v x)*c₁ x +
      (v x ^ 2 + u x*v x)*c₂ x - (u x*v x)*c₃ x) ∂μ) =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) - (∫ x, f₃ x ∂μ) := by
  calc
    _ = ∫ x, f₁ x + f₂ x - f₃ x ∂μ := by
      congr 1
      funext x
      rw [he₁, he₂, he₃]
      ring
    _ = (∫ x, f₁ x + f₂ x ∂μ) - (∫ x, f₃ x ∂μ) := integral_sub (h₁.add h₂) h₃
    _ = _ := congrArg (· - ∫ x, f₃ x ∂μ) (integral_add h₁ h₂)

private theorem condExp_le_of_past_integrals {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hgG : StronglyMeasurable[G] g)
    (hle : ∀ A, MeasurableSet[G] A →
      (∫ x in A, f x ∂μ) ≤ ∫ x in A, g x ∂μ) :
    μ[f | G] ≤ᵐ[μ] g := by
  let ν := μ.trim hG
  have hfg : Integrable (μ[f | G]) ν :=
    Integrable.trim hG integrable_condExp stronglyMeasurable_condExp
  have hgg : Integrable g ν := hg.trim hG hgG
  have hcond (A : Set Ω) (hA : MeasurableSet[G] A) :
      (∫ x in A, μ[f | G] x ∂ν) ≤ ∫ x in A, g x ∂ν := by
    change (∫ x in A, μ[f | G] x ∂μ.trim hG) ≤ ∫ x in A, g x ∂μ.trim hG
    rw [← setIntegral_trim hG (stronglyMeasurable_condExp : StronglyMeasurable[G] (μ[f | G])) hA,
      ← setIntegral_trim hG hgG hA, setIntegral_condExp hG hf hA]
    exact hle A hA
  exact ae_of_ae_trim hG (@ae_le_of_forall_setIntegral_le Ω G ν _ _ hfg hgg
    (fun A hA _ => hcond A hA))

end SKUpper

namespace SKUpper

open StochasticCalculus

private theorem weighted_contrast_increment
    {Ω E : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Level} [IsFiniteMeasure ν]
    {F : Filtration Level m} {a b : Level} {p q : Level → Ω → ℝ}
    {ζ η : Level → Ω → E}
    (hp : Martingale p F μ) (hq : Martingale q F μ)
    (hpB : ∀ r x, ‖p r x‖ ≤ 1) (hqB : ∀ r x, ‖q r x‖ ≤ 1)
    (hpm : Measurable (Function.uncurry ζ)) (hqm : Measurable (Function.uncurry η))
    (L : ℝ) (hζB : ∀ r x, ‖ζ r x‖ ≤ L) (hηB : ∀ r x, ‖η r x‖ ≤ L)
    (hP : Martingale (fun r x => (p r x)^2 - ∫ t in Ioc a r, ‖ζ t x‖^2 ∂ν) F μ)
    (hQ : Martingale (fun r x => (q r x)^2 - ∫ t in Ioc a r, ‖η t x‖^2 ∂ν) F μ)
    (hSum : Martingale (fun r x => (p r x + q r x)^2 -
      ∫ t in Ioc a r, ‖ζ t x + η t x‖^2 ∂ν) F μ)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {A : Set Ω} (hA : MeasurableSet[F s] A)
    (u v w : Ω → ℝ) (hu : StronglyMeasurable[F s] u) (hv : StronglyMeasurable[F s] v)
    (hw : StronglyMeasurable[F s] w) (K : ℝ) (hK : 0 ≤ K)
    (hUb : ∀ x, ‖u x‖ ≤ K) (hVb : ∀ x, ‖v x‖ ≤ K) (hWb : ∀ x, ‖w x‖ ≤ K) :
    (∫ x in A, w x * (u x * (p t x - p s x) - v x * (q t x - q s x))^2 ∂μ) =
      (∫ x in A, w x * (u x ^ 2 + u x*v x) * (∫ r in Ioc s t, ‖ζ r x‖^2 ∂ν) ∂μ) +
      (∫ x in A, w x * (v x ^ 2 + u x*v x) * (∫ r in Ioc s t, ‖η r x‖^2 ∂ν) ∂μ) -
      (∫ x in A, w x * (u x*v x) * (∫ r in Ioc s t, ‖ζ r x + η r x‖^2 ∂ν) ∂μ) := by
  let w₁ (x : Ω) := w x * (u x ^ 2 + u x*v x)
  let w₂ (x : Ω) := w x * (v x ^ 2 + u x*v x)
  let w₃ (x : Ω) := w x * (u x*v x)
  have hm₁ : StronglyMeasurable[F s] w₁ := hw.mul ((hu.pow 2).add (hu.mul hv))
  have hm₂ : StronglyMeasurable[F s] w₂ := hw.mul ((hv.pow 2).add (hu.mul hv))
  have hm₃ : StronglyMeasurable[F s] w₃ := hw.mul (hu.mul hv)
  have hwb₁ (x : Ω) : ‖w₁ x‖ ≤ 2*K^3 := by
    change ‖w x * (u x^2+u x*v x)‖ ≤ _
    calc
      _ ≤ ‖w x‖ * (‖u x ^ 2‖ + ‖u x * v x‖) := by
        rw [norm_mul (w x)]
        exact mul_le_mul_of_nonneg_left (norm_add_le (u x ^ 2) (u x*v x)) (norm_nonneg (w x))
      _ ≤ K*(K^2+K*K) := by rw [norm_pow, norm_mul]; gcongr <;> first | exact hWb _ | exact hUb _ | exact hVb _
      _ = _ := by ring
  have hwb₂ (x : Ω) : ‖w₂ x‖ ≤ 2*K^3 := by
    change ‖w x * (v x^2+u x*v x)‖ ≤ _
    calc
      _ ≤ ‖w x‖ * (‖v x ^ 2‖ + ‖u x * v x‖) := by
        rw [norm_mul (w x)]
        exact mul_le_mul_of_nonneg_left (norm_add_le (v x ^ 2) (u x*v x)) (norm_nonneg (w x))
      _ ≤ K*(K^2+K*K) := by rw [norm_pow, norm_mul]; gcongr <;> first | exact hWb _ | exact hUb _ | exact hVb _
      _ = _ := by ring
  have hwb₃ (x : Ω) : ‖w₃ x‖ ≤ K^3 := by
    change ‖w x * (u x*v x)‖ ≤ _
    simp only [norm_mul]
    calc
      _ ≤ K*(K*K) := by gcongr <;> first | exact hWb _ | exact hUb _ | exact hVb _
      _ = _ := by ring
  let p₃ := p + q
  have h₃B (r : Level) (x : Ω) : ‖p₃ r x‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith only [hpB r x, hqB r x])
  have hb₁ := martingale_weighted_square hp hP hst hm₁ hA (2*K^3) 1
    (ae_of_all _ hwb₁) (ae_of_all _ (hpB s)) (ae_of_all _ (hpB t))
  have hb₂ := martingale_weighted_square hq hQ hst hm₂ hA (2*K^3) 1
    (ae_of_all _ hwb₂) (ae_of_all _ (hqB s)) (ae_of_all _ (hqB t))
  have hb₃ := martingale_weighted_square (hp.add hq) hSum hst hm₃ hA (K^3) 2
    (ae_of_all _ hwb₃) (ae_of_all _ (h₃B s)) (ae_of_all _ (h₃B t))
  have hN (f : Level → Ω → E) (hf : Measurable (Function.uncurry f))
      (B : ℝ) (hB : ∀ r x, ‖f r x‖ ≤ B) (x : Ω) :
      Integrable (fun r => ‖f r x‖^2) ν := integrable_of_ae_norm_le
    (((hf.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB r x) 2)
  have hBadd (r : Level) (x : Ω) : ‖ζ r x + η r x‖ ≤ 2*L :=
    (norm_add_le _ _).trans (by linarith only [hζB r x, hηB r x])
  have hJ₁ (x : Ω) := integral_Ioc_sub_integral_Ioc_eq_integral_Ioc has hst htb
    (hN ζ hpm L hζB x).integrableOn
  have hJ₂ (x : Ω) := integral_Ioc_sub_integral_Ioc_eq_integral_Ioc has hst htb
    (hN η hqm L hηB x).integrableOn
  have hJ₃ (x : Ω) := integral_Ioc_sub_integral_Ioc_eq_integral_Ioc has hst htb
    (hN (fun r x => ζ r x + η r x) (hpm.add hqm) (2*L) hBadd x).integrableOn
  simp_rw [hJ₁] at hb₁
  simp_rw [hJ₂] at hb₂
  simp_rw [hJ₃] at hb₃
  let f₁ (x : Ω) := w₁ x * (p t x-p s x)^2
  let f₂ (x : Ω) := w₂ x * (q t x-q s x)^2
  let f₃ (x : Ω) := w₃ x * (p₃ t x-p₃ s x)^2
  have hI {M : Level → Ω → ℝ} (hM : Martingale M F μ) (C : ℝ) (hMb : ∀ r x, ‖M r x‖ ≤ C)
      {w : Ω → ℝ} (hw : StronglyMeasurable[F s] w) (K : ℝ) (hwB : ∀ x, ‖w x‖ ≤ K) :
      Integrable (fun x => w x * (M t x - M s x)^2) (μ.restrict A) := by
    refine (integrable_of_ae_norm_le (μ := μ) ?_ (K := K*(2*C)^2) ?_).integrableOn
    · exact ((hw.mono (F.le s)).mul
        ((((hM.stronglyAdapted t).mono (F.le t)).sub ((hM.stronglyAdapted s).mono (F.le s))).pow
          2)).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hwB x) (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith only [hMb t x, hMb s x])) 2)
        (sq_nonneg _) ((norm_nonneg _).trans (hwB x))
  have hI₁ : Integrable f₁ (μ.restrict A) := hI hp 1 hpB hm₁ _ hwb₁
  have hI₂ : Integrable f₂ (μ.restrict A) := hI hq 1 hqB hm₂ _ hwb₂
  have hI₃ : Integrable f₃ (μ.restrict A) := hI (hp.add hq) 2 h₃B hm₃ _ hwb₃
  have h₁ (x : Ω) : f₁ x = w x * (u x^2+u x*v x) * (p t x - p s x)^2 := rfl
  have h₂ (x : Ω) : f₂ x = w x * (v x^2+u x*v x) * (q t x - q s x)^2 := rfl
  have h₃ (x : Ω) : f₃ x = w x * (u x*v x) * (p₃ t x - p₃ s x)^2 := rfl
  calc
    _ = (∫ x in A, w x * ((u x^2+u x*v x)*(p t x-p s x)^2 +
        (v x^2+u x*v x)*(q t x-q s x)^2 - (u x*v x)*(p₃ t x-p₃ s x)^2) ∂μ) := by
      congr 1
      funext x
      simp only [p₃, Pi.add_apply]
      ring
    _ = (∫ x in A, f₁ x ∂μ) + (∫ x in A, f₂ x ∂μ) - (∫ x in A, f₃ x ∂μ) :=
      contrast_integral _ hI₁ hI₂ hI₃ h₁ h₂ h₃
    _ = _ := by
      change (∫ x in A, w₁ x * (p t x-p s x)^2 ∂μ) +
        (∫ x in A, w₂ x * (q t x-q s x)^2 ∂μ) -
        (∫ x in A, w₃ x * (p₃ t x-p₃ s x)^2 ∂μ) = _
      rw [hb₁, hb₂]
      exact congrArg (fun x : ℝ =>
        (∫ x in A, w₁ x * (∫ r in Ioc s t, ‖ζ r x‖^2 ∂ν) ∂μ) +
        (∫ x in A, w₂ x * (∫ r in Ioc s t, ‖η r x‖^2 ∂ν) ∂μ) - x) hb₃

end SKUpper

namespace SKUpper

open StochasticCalculus

private theorem terminal_difference_of_grid_bounds {a b : Level} (hab : a ≤ b)
    (g : Level → ℝ) (u v e : Level → Level → ℝ) (U V : ℝ)
    (hstep : ∀ s t, a ≤ s → s ≤ t → t ≤ b → g t - g s ≤ u s t - v s t + e s t)
    (hu : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n+1),
      u (elapsedGrid a b (n+1) i) (elapsedGrid a b (n+1) (i+1))) atTop (𝓝 U))
    (hv : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n+1),
      v (elapsedGrid a b (n+1) i) (elapsedGrid a b (n+1) (i+1))) atTop (𝓝 V))
    (he : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n+1),
      e (elapsedGrid a b (n+1) i) (elapsedGrid a b (n+1) (i+1))) atTop (𝓝 0)) :
    g b - g a ≤ U - V := by
  have h (n : ℕ) : g b - g a ≤
      (∑ i ∈ Finset.range (n+1), u (elapsedGrid a b (n+1) i) (elapsedGrid a b (n+1) (i+1))) -
      (∑ i ∈ Finset.range (n+1), v (elapsedGrid a b (n+1) i) (elapsedGrid a b (n+1) (i+1))) +
      (∑ i ∈ Finset.range (n+1), e (elapsedGrid a b (n+1) i) (elapsedGrid a b (n+1) (i+1))) := by
    let t := elapsedGrid a b (n+1)
    have hh := Finset.sum_le_sum (s := Finset.range (n+1)) (fun i hi =>
      hstep (t i) (t (i+1))
        (elapsedGrid_mem hab n.succ_ne_zero (Finset.mem_range.mp hi).le).1
        (elapsedGrid_mono hab (n+1) (Nat.le_succ i))
        (elapsedGrid_mem hab n.succ_ne_zero (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2)
    have htel := Finset.sum_range_sub (g ∘ t) (n+1)
    simp only [Function.comp_apply] at htel
    rw [htel, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show t 0 = a from elapsedGrid_zero a b _,
      show t (n+1) = b from elapsedGrid_end a b n.succ_ne_zero] at hh
    exact hh
  exact ge_of_tendsto (by simpa only [add_zero] using (hu.sub hv).add he) (Eventually.of_forall h)

private theorem scaled_probability_limit
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) {p : ℝ} (hp : 0 ≤ p) {K : ℝ} (hz : ‖z‖ ≤ K*p) :
    Tendsto (fun n : ℕ => ((p+1/((n+1 : ℕ) : ℝ))⁻¹) • z) atTop (𝓝 (p⁻¹ • z)) := by
  rcases hp.eq_or_lt with h | h
  · have hzero : z = 0 := norm_le_zero_iff.mp (by simpa only [← h, mul_zero] using hz)
    simp [hzero]
  · have he : Tendsto (fun n : ℕ => (1 : ℝ)/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat 1)
    have hpe : Tendsto (fun n : ℕ => p+(1 : ℝ)/((n+1 : ℕ) : ℝ)) atTop (𝓝 p) := by
      simpa only [add_zero] using tendsto_const_nhds.add he
    exact (hpe.inv₀ h.ne').smul tendsto_const_nhds

private theorem scaled_probability_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K)
    (hz : ‖z‖ ≤ K*p) :
    ‖(p+ε)⁻¹ • z‖ ≤ K := by
  have hpe := add_pos_of_nonneg_of_pos hp hε
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpe.le), ← div_eq_inv_mul]
  exact (div_le_iff₀ hpe).2 (hz.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hK))

end SKUpper

namespace SKUpper

open StochasticCalculus

private theorem step_cubic_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (p q p' q' : Ω → ℝ)
    (hp : Measurable p) (hq : Measurable q) (hp' : Measurable p') (hq' : Measurable q')
    (hb : ∀ x, ‖p x‖ ≤ 1 ∧ ‖q x‖ ≤ 1 ∧ ‖p' x‖ ≤ 1 ∧ ‖q' x‖ ≤ 1) :
    Integrable (fun x => (|p' x-p x|+|q' x-q x|)*((p' x-p x)^2+(q' x-q x)^2)) μ := by
  have hf := (((hp'.sub hp).abs).add ((hq'.sub hq).abs)).mul
    (((hp'.sub hp).pow_const (2:ℕ)).add ((hq'.sub hq).pow_const (2:ℕ)))
  refine integrable_of_ae_norm_le (μ := μ) hf.aestronglyMeasurable (K := 32) (ae_of_all _ ?_)
  intro x
  have hx := hb x
  have h₁ : |p' x-p x| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith only [hx.1,hx.2.2.1])
  have h₂ : |q' x-q x| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith only [hx.2.1,hx.2.2.2])
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (show |p' x-p x|+|q' x-q x| ≤ 4 by linarith only [h₁,h₂])
    (show (p' x-p x)^2+(q' x-q x)^2 ≤ 8 by linarith only [h₃,h₄])
    (by positivity) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by norm_num)

private theorem regularized_hellinger_integral
    {Ω E : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Level} [IsFiniteMeasure ν]
    {F : Filtration Level m} {a b : Level} (hab : a ≤ b) {p q : Level → Ω → ℝ}
    {ζ η : Level → Ω → E}
    (hp : Martingale p F μ) (hq : Martingale q F μ)
    (hpB : ∀ r x, p r x ∈ Icc (0 : ℝ) 1) (hqB : ∀ r x, q r x ∈ Icc (0 : ℝ) 1)
    (hpC : ∀ x, Continuous (fun r => p r x)) (hqC : ∀ x, Continuous (fun r => q r x))
    (hζm : Measurable (Function.uncurry ζ)) (hηm : Measurable (Function.uncurry η))
    (L : ℝ) (hζB : ∀ r x, ‖ζ r x‖ ≤ L) (hηB : ∀ r x, ‖η r x‖ ≤ L)
    (hP : Martingale (fun r x => (p r x)^2 - ∫ t in Ioc a r, ‖ζ t x‖^2 ∂ν) F μ)
    (hQ : Martingale (fun r x => (q r x)^2 - ∫ t in Ioc a r, ‖η t x‖^2 ∂ν) F μ)
    (hSum : Martingale (fun r x => (p r x + q r x)^2 -
      ∫ t in Ioc a r, ‖ζ t x + η t x‖^2 ∂ν) F μ)
    (w k : Level → ℝ) (hwC : Continuous w) (hkM : Measurable k)
    (B C : ℝ) (hwB : ∀ r, w r ∈ Icc (0 : ℝ) B) (hkB : ∀ r, ‖k r‖ ≤ C)
    (hwStep : ∀ s t, a ≤ s → s ≤ t → t ≤ b → w t - w s ≤ w t * ∫ r in Ioc s t, k r ∂ν)
    {A : Set Ω} (hA : MeasurableSet[F a] A) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let U (t : Level) (x : Ω) := w t * Real.sqrt ((p t x+ε)*(q t x+ε))
    (∫ x in A, U b x ∂μ) - (∫ x in A, U a x ∂μ) ≤
      ∫ x in A, ∫ r in Ioc a b, U r x *
        (k r - ‖((p r x+ε)⁻¹) • ζ r x - ((q r x+ε)⁻¹) • η r x‖^2/8) ∂ν ∂μ := by
  dsimp only
  let u (r : Level) (x : Ω) := (p r x + ε)⁻¹
  let v (r : Level) (x : Ω) := (q r x + ε)⁻¹
  let U (r : Level) (x : Ω) := w r * Real.sqrt ((p r x+ε)*(q r x+ε))
  let W₁ (r : Level) (x : Ω) := U r x * (u r x ^ 2 + u r x * v r x)
  let W₂ (r : Level) (x : Ω) := U r x * (v r x ^ 2 + u r x * v r x)
  let W₃ (r : Level) (x : Ω) := U r x * (u r x * v r x)
  let S₁ (r : Level) (x : Ω) := ‖ζ r x‖ ^ 2
  let S₂ (r : Level) (x : Ω) := ‖η r x‖ ^ 2
  let S₃ (r : Level) (x : Ω) := ‖ζ r x + η r x‖ ^ 2
  let g (r : Level) := ∫ x in A, U r x ∂μ
  let timeTerm (s t : Level) := ∫ x in A, U t x * (∫ r in Ioc s t, k r ∂ν) ∂μ
  let quadTerm (s t : Level) :=
    ((∫ x in A, W₁ s x * (∫ r in Ioc s t, S₁ r x ∂ν) ∂μ) +
      (∫ x in A, W₂ s x * (∫ r in Ioc s t, S₂ r x ∂ν) ∂μ) -
      (∫ x in A, W₃ s x * (∫ r in Ioc s t, S₃ r x ∂ν) ∂μ))/8
  let δ (s t : Level) (x : Ω) := |p t x - p s x| + |q t x - q s x|
  let Q (s t : Level) (x : Ω) := (p t x - p s x)^2 + (q t x - q s x)^2
  let err (s t : Level) := (B/ε^3) * ∫ x in A, δ s t x * Q s t x ∂μ
  have hB₀ := (hwB a).1.trans (hwB a).2

  let K := max ε⁻¹ (2*B)
  have hK : 0 ≤ K := (inv_nonneg.mpr hε.le).trans (le_max_left _ _)
  have hu (r : Level) : StronglyMeasurable[F r] (u r) :=
    ((hp.stronglyAdapted r).measurable.add_const _).inv.stronglyMeasurable
  have hv (r : Level) : StronglyMeasurable[F r] (v r) :=
    ((hq.stronglyAdapted r).measurable.add_const _).inv.stronglyMeasurable
  have hU (r : Level) : StronglyMeasurable[F r] (U r) :=
    (measurable_const.mul (((hp.stronglyAdapted r).measurable.add_const _).mul
      ((hq.stronglyAdapted r).measurable.add_const _)).sqrt).stronglyMeasurable
  have hUb (r : Level) (x : Ω) : ‖U r x‖ ≤ 2*B := by
    have hnonneg := mul_nonneg (hwB r).1 (Real.sqrt_nonneg ((p r x+ε)*(q r x+ε)))
    change ‖w r * Real.sqrt ((p r x+ε)*(q r x+ε))‖ ≤ _
    rw [Real.norm_of_nonneg hnonneg]
    have h : (p r x+ε)*(q r x+ε) ≤ (2:ℝ)^2 :=
      (mul_le_mul (show p r x+ε ≤ 2 by linarith [(hpB r x).2])
        (show q r x+ε ≤ 2 by linarith [(hqB r x).2])
        (add_nonneg (hqB r x).1 hε.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)
    have hh : Real.sqrt ((p r x+ε)*(q r x+ε)) ≤ 2 := by simpa using Real.sqrt_le_sqrt h
    exact (mul_le_mul (hwB r).2 hh (Real.sqrt_nonneg _) hB₀).trans_eq (mul_comm _ _)
  have hub (r : Level) (x : Ω) : ‖u r x‖ ≤ K := by
    have hh := add_pos_of_nonneg_of_pos (hpB r x).1 hε
    have hle : ε ≤ p r x + ε := le_add_of_nonneg_left (hpB r x).1
    exact (by
      change ‖(p r x + ε)⁻¹‖ ≤ K
      rw [Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
      exact (inv_le_inv₀ hh hε).2 hle |>.trans (le_max_left _ _))
  have hvb (r : Level) (x : Ω) : ‖v r x‖ ≤ K := by
    have hh := add_pos_of_nonneg_of_pos (hqB r x).1 hε
    have hle : ε ≤ q r x + ε := le_add_of_nonneg_left (hqB r x).1
    change ‖(q r x + ε)⁻¹‖ ≤ K
    rw [Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
    exact ((inv_le_inv₀ hh hε).2 hle).trans (le_max_left _ _)
  have hUbb (r : Level) (x : Ω) : ‖U r x‖ ≤ K := (hUb r x).trans (le_max_right _ _)
  have hpb (r : Level) (x : Ω) : ‖p r x‖ ≤ 1 := by simpa [Real.norm_of_nonneg (hpB r x).1] using (hpB r x).2
  have hqb (r : Level) (x : Ω) : ‖q r x‖ ≤ 1 := by simpa [Real.norm_of_nonneg (hqB r x).1] using (hqB r x).2
  have huC (x : Ω) : Continuous (fun r => u r x) :=
    ((hpC x).add continuous_const).inv₀ (fun r => (add_pos_of_nonneg_of_pos (hpB r x).1 hε).ne')
  have hvC (x : Ω) : Continuous (fun r => v r x) :=
    ((hqC x).add continuous_const).inv₀ (fun r => (add_pos_of_nonneg_of_pos (hqB r x).1 hε).ne')
  have hUC (x : Ω) : Continuous (fun r => U r x) :=
    hwC.mul (Real.continuous_sqrt.comp (((hpC x).add continuous_const).mul ((hqC x).add continuous_const)))
  have hWm₁ (r : Level) : StronglyMeasurable[F r] (W₁ r) :=
    (hU r).mul (((hu r).pow 2).add ((hu r).mul (hv r)))
  have hWm₂ (r : Level) : StronglyMeasurable[F r] (W₂ r) :=
    (hU r).mul (((hv r).pow 2).add ((hu r).mul (hv r)))
  have hWm₃ (r : Level) : StronglyMeasurable[F r] (W₃ r) :=
    (hU r).mul ((hu r).mul (hv r))
  have hWC₁ (x : Ω) : Continuous (fun r => W₁ r x) :=
    (hUC x).mul (((huC x).pow 2).add ((huC x).mul (hvC x)))
  have hWC₂ (x : Ω) : Continuous (fun r => W₂ r x) :=
    (hUC x).mul (((hvC x).pow 2).add ((huC x).mul (hvC x)))
  have hWC₃ (x : Ω) : Continuous (fun r => W₃ r x) := (hUC x).mul ((huC x).mul (hvC x))
  have hWbound (r : Level) (x : Ω) :
      ‖W₁ r x‖ ≤ 2*K^3 ∧ ‖W₂ r x‖ ≤ 2*K^3 ∧ ‖W₃ r x‖ ≤ 2*K^3 := by
    have hm : ‖u r x * v r x‖ ≤ K * K := by
      rw [norm_mul]; exact mul_le_mul (hub r x) (hvb r x) (norm_nonneg _) hK
    have hp' : ‖u r x ^ 2‖ ≤ K^2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hub r x) 2
    have hq' : ‖v r x ^ 2‖ ≤ K^2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hvb r x) 2
    have aux {z : ℝ} (hz : ‖z‖ ≤ K^2) :
        ‖U r x * (z + u r x*v r x)‖ ≤ 2*K^3 := by
      rw [norm_mul]
      calc
        _ ≤ K * (K^2 + K*K) := mul_le_mul (hUbb r x) ((norm_add_le _ _).trans (add_le_add hz hm)) (norm_nonneg _) hK
        _ = _ := by ring
    refine ⟨aux hp', aux hq', ?_⟩
    change ‖U r x * (u r x*v r x)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hUbb r x) hm (norm_nonneg _) hK).trans (by nlinarith [pow_nonneg hK 3])
  have hSM₁ : Measurable (Function.uncurry S₁) := hζm.norm.pow_const 2
  have hSM₂ : Measurable (Function.uncurry S₂) := hηm.norm.pow_const 2
  have hSM₃ : Measurable (Function.uncurry S₃) := (hζm.add hηm).norm.pow_const 2
  have hSB₁ (r : Level) (x : Ω) : ‖S₁ r x‖ ≤ L^2 := by
    change ‖‖ζ r x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hζB r x) 2
  have hSB₂ (r : Level) (x : Ω) : ‖S₂ r x‖ ≤ L^2 := by
    change ‖‖η r x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hηB r x) 2
  have hSB₃ (r : Level) (x : Ω) : ‖S₃ r x‖ ≤ (2*L)^2 := by
    change ‖‖ζ r x+η r x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (by linarith [hζB r x, hηB r x])) 2
  have grid_limit (w s : Level → Ω → ℝ) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
      (hwA : StronglyAdapted F w) (hwC : ∀ x, Continuous (fun r => w r x))
      (hwB : ∀ r x, ‖w r x‖ ≤ M)
      (hsM : Measurable (Function.uncurry s)) (hsB : ∀ r x, ‖s r x‖ ≤ N)
      (right : Bool) :=
    grid_expected_integral_tendsto μ ν hab A w s M N hM hN
      (measurable_uncurry_of_continuous_of_measurable hwC (fun r => ((hwA r).mono (F.le r)).measurable))
      hsM (ae_of_all _ fun x => (hwC x).continuousOn)
      (ae_of_all _ fun x r _ => hwB r x) (ae_of_all _ fun x => ae_of_all _ fun r => hsB r x) right
  have hTime := grid_limit U (fun r _ => k r) K C hK ((norm_nonneg _).trans (hkB a))
    hU hUC hUbb (hkM.comp measurable_fst) (fun r _ => hkB r) true
  have hT₁ := grid_limit W₁ S₁ (2*K^3) (L^2) (by positivity) (sq_nonneg _)
    hWm₁ hWC₁ (fun r x => (hWbound r x).1) hSM₁ hSB₁ false
  have hT₂ := grid_limit W₂ S₂ (2*K^3) (L^2) (by positivity) (sq_nonneg _)
    hWm₂ hWC₂ (fun r x => (hWbound r x).2.1) hSM₂ hSB₂ false
  have hT₃ := grid_limit W₃ S₃ (2*K^3) ((2*L)^2) (by positivity) (sq_nonneg _)
    hWm₃ hWC₃ (fun r x => (hWbound r x).2.2) hSM₃ hSB₃ false
  let I₀ := ∫ x in A, ∫ r in Ioc a b, U r x * k r ∂ν ∂μ
  let I₁ := ∫ x in A, ∫ r in Ioc a b, W₁ r x * S₁ r x ∂ν ∂μ
  let I₂ := ∫ x in A, ∫ r in Ioc a b, W₂ r x * S₂ r x ∂ν ∂μ
  let I₃ := ∫ x in A, ∫ r in Ioc a b, W₃ r x * S₃ r x ∂ν ∂μ
  have hLim : g b - g a ≤ I₀ - (I₁+I₂-I₃)/8 := by
    apply terminal_difference_of_grid_bounds hab g timeTerm quadTerm err I₀ ((I₁+I₂-I₃)/8)
    · intro s t has hst htb
      have hAs := F.mono has _ hA
      let dp (x : Ω) := p t x - p s x
      let dq (x : Ω) := q t x - q s x
      let A₁ (x : Ω) := (U s x * u s x)/2
      let A₂ (x : Ω) := (U s x * v s x)/2
      let dur := ∫ r in Ioc s t, k r ∂ν
      have hm {M : Level → Ω → ℝ} (hM : Martingale M F μ) (r : Level) :
          Measurable (M r) := ((hM.stronglyAdapted r).mono (F.le r)).measurable
      have hA₁ : StronglyMeasurable[F s] A₁ := by
        simpa only [A₁, div_eq_mul_inv, Pi.mul_apply] using ((hU s).mul (hu s)).mul_const ((2:ℝ)⁻¹)
      have hA₂ : StronglyMeasurable[F s] A₂ := by
        simpa only [A₂, div_eq_mul_inv, Pi.mul_apply] using ((hU s).mul (hv s)).mul_const ((2:ℝ)⁻¹)
      have hAb₁ (x : Ω) : ‖A₁ x‖ ≤ K^2 := by
        dsimp only [A₁]
        rw [norm_div, norm_mul, Real.norm_ofNat]
        have hh := mul_le_mul (hUbb s x) (hub s x) (norm_nonneg _) hK
        nlinarith only [hh, sq_nonneg K]
      have hAb₂ (x : Ω) : ‖A₂ x‖ ≤ K^2 := by
        dsimp only [A₂]
        rw [norm_div, norm_mul, Real.norm_ofNat]
        have hh := mul_le_mul (hUbb s x) (hvb s x) (norm_nonneg _) hK
        nlinarith only [hh, sq_nonneg K]
      have hBoundI {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) :
          Integrable f (μ.restrict A) :=
        (integrable_of_ae_norm_le hf.aestronglyMeasurable (ae_of_all μ h)).integrableOn
      have hΔp (x : Ω) : ‖dp x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hpb t x, hpb s x])
      have hΔq (x : Ω) : ‖dq x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hqb t x, hqb s x])
      have hU' (r : Level) := ((hU r).mono (F.le r)).measurable
      have hu' (r : Level) := ((hu r).mono (F.le r)).measurable
      have hv' (r : Level) := ((hv r).mono (F.le r)).measurable
      have hI₁ (r : Level) : Integrable (fun x => A₁ x * p r x) (μ.restrict A) :=
        hBoundI (((hA₁.mono (F.le s)).measurable).mul (hm hp r)) (K^2*1) (fun x =>
          norm_mul (A₁ x) (p r x) ▸ mul_le_mul (hAb₁ x) (hpb r x) (norm_nonneg _) (sq_nonneg _))
      have hI₂ (r : Level) : Integrable (fun x => A₂ x * q r x) (μ.restrict A) :=
        hBoundI (((hA₂.mono (F.le s)).measurable).mul (hm hq r)) (K^2*1) (fun x =>
          norm_mul (A₂ x) (q r x) ▸ mul_le_mul (hAb₂ x) (hqb r x) (norm_nonneg _) (sq_nonneg _))
      have hE₁ : (∫ x in A, A₁ x * dp x ∂μ) = 0 := by
        simp_rw [dp, mul_sub]
        rw [integral_sub (hI₁ t) (hI₁ s), martingale_weighted_difference hp hst hA₁ hAs
          (K^2) (ae_of_all _ hAb₁), sub_self]
      have hE₂ : (∫ x in A, A₂ x * dq x ∂μ) = 0 := by
        simp_rw [dq, mul_sub]
        rw [integral_sub (hI₂ t) (hI₂ s), martingale_weighted_difference hq hst hA₂ hAs
          (K^2) (ae_of_all _ hAb₂), sub_self]
      have hJ₁ : Integrable (fun x => A₁ x * dp x) (μ.restrict A) := by
        convert (hI₁ t).sub (hI₁ s) using 1
        funext x
        exact mul_sub (A₁ x) (p t x) (p s x)
      have hJ₂ : Integrable (fun x => A₂ x * dq x) (μ.restrict A) := by
        convert (hI₂ t).sub (hI₂ s) using 1
        funext x
        exact mul_sub (A₂ x) (q t x) (q s x)
      have hJ₃ : Integrable (fun x => U s x * (u s x * dp x - v s x * dq x)^2) (μ.restrict A) := by
        refine hBoundI ((hU' s).mul ((((hu' s).mul ((hm hp t).sub (hm hp s))).sub
          ((hv' s).mul ((hm hq t).sub (hm hq s)))).pow_const 2)) (K*(4*K)^2) ?_
        intro x
        rw [norm_mul, norm_pow]
        refine mul_le_mul (hUbb s x) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _) hK
        calc
          _ ≤ ‖u s x * dp x‖ + ‖v s x * dq x‖ := norm_sub_le _ _
          _ ≤ K*2 + K*2 := by
            simp only [norm_mul]
            exact add_le_add (mul_le_mul (hub s x) (hΔp x) (norm_nonneg _) hK)
              (mul_le_mul (hvb s x) (hΔq x) (norm_nonneg _) hK)
          _ = _ := by ring
      have hJ₄ : Integrable (fun x => δ s t x * Q s t x) (μ.restrict A) :=
        (step_cubic_integrable (μ := μ) (p s) (q s) (p t) (q t)
          (hm hp s) (hm hq s) (hm hp t) (hm hq t) (fun x =>
            ⟨hpb s x,hqb s x,hpb t x,hqb t x⟩)).integrableOn
      have hU_ (r : Level) : Integrable (U r) (μ.restrict A) := hBoundI (hU' r) _ (hUbb r)
      have hpw := integral_mono (μ := μ.restrict A) ((hU_ t).sub (hU_ s))
        ((((hJ₁.add hJ₂).sub (hJ₃.div_const 8)).add (hJ₄.const_mul (B/ε^3))).add
          ((hU_ t).mul_const dur)) (fun x => by
        have hh := sqrt_mul_increment_weighted (hpB s x) (hqB s x) (hpB t x) (hqB t x)
          hε hε' (hwB s).1 (hwB s).2 (hwStep s t has hst htb)
        dsimp only [Pi.add_apply, Pi.sub_apply, A₁, A₂, u, v, U, dp, dq, δ, Q, dur]
        simp only [div_eq_mul_inv, mul_comm _ ((_ + ε)⁻¹)] at hh ⊢
        linarith only [hh])
      have hbr := weighted_contrast_increment hp hq hpb hqb hζm hηm L hζB hηB
        hP hQ hSum has hst htb hAs (u s) (v s) (U s) (hu s) (hv s) (hU s) K hK
          (hub s) (hvb s) (hUbb s)
      rw [integral_sub' (hU_ t) (hU_ s),
        integral_add' ((((hJ₁.add hJ₂).sub (hJ₃.div_const 8)).add (hJ₄.const_mul (B/ε^3))))
          ((hU_ t).mul_const dur),
        integral_add' ((hJ₁.add hJ₂).sub (hJ₃.div_const 8)) (hJ₄.const_mul _),
        integral_sub' (hJ₁.add hJ₂) (hJ₃.div_const 8),
        integral_add' hJ₁ hJ₂, hE₁, hE₂, integral_div, hbr] at hpw
      rw [integral_const_mul (B/ε^3) (fun x => δ s t x * Q s t x)] at hpw
      change g t - g s ≤ _
      dsimp only [g, timeTerm, quadTerm, err, W₁,W₂,W₃,S₁,S₂,S₃,dur] at hpw ⊢
      linarith only [hpw]
    · exact hTime
    · convert ((hT₁.add hT₂).sub hT₃).div_const 8 using 1
      funext n
      simp only [quadTerm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Bool.false_eq_true, ite_false]
    · have hErr := grid_error_limit hab hp hq (ae_of_all _ fun x => (hpC x).continuousOn)
        (ae_of_all _ fun x => (hqC x).continuousOn)
        (fun r => ae_of_all _ (hpB r)) (fun r => ae_of_all _ (hqB r)) A
      apply squeeze_zero _ _ (by simpa only [mul_zero] using hErr.const_mul (B/ε^3))
      · intro n
        positivity
      · intro n
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        let g := elapsedGrid a b (n+1)
        have hP (r : Level) := ((hp.stronglyAdapted r).mono (F.le r)).measurable
        have hQ (r : Level) := ((hq.stronglyAdapted r).mono (F.le r)).measurable
        have hIi (i : ℕ) (_ : i ∈ Finset.range (n+1)) :
            Integrable (fun x => δ (g i) (g (i+1)) x * Q (g i) (g (i+1)) x) (μ.restrict A) :=
          (step_cubic_integrable (μ := μ) (p (g i)) (q (g i)) (p (g (i+1))) (q (g (i+1)))
            (hP _) (hQ _) (hP _) (hQ _) (fun x =>
              ⟨hpb _ x,hqb _ x,hpb _ x,hqb _ x⟩)).integrableOn
        rw [← integral_finsetSum _ hIi]
        apply integral_mono (integrable_finsetSum _ hIi)
        · have hOsc : MemLp (gridOscillation a b p q n) 2 μ := by
            refine .of_bound (gridOscillation_measurable a b hP hQ n).aestronglyMeasurable 4
              (ae_of_all μ fun x => ?_)
            rw [Real.norm_of_nonneg (gridOscillation_nonneg a b p q n x)]
            apply (Finset.sup'_le_iff _ _).2
            intro i hi
            have hP' : |p (g (i+1)) x-p (g i) x| ≤ 2 := by
              rw [← Real.norm_eq_abs]
              exact (norm_sub_le (p (g (i+1)) x) (p (g i) x)).trans
                ((add_le_add (hpb (g (i+1)) x) (hpb (g i) x)).trans_eq (by norm_num))
            have hQ' : |q (g (i+1)) x-q (g i) x| ≤ 2 := by
              rw [← Real.norm_eq_abs]
              exact (norm_sub_le (q (g (i+1)) x) (q (g i) x)).trans
                ((add_le_add (hqb (g (i+1)) x) (hqb (g i) x)).trans_eq (by norm_num))
            exact (add_le_add hP' hQ').trans_eq (by norm_num)
          have hp₄ (r : Level) : MemLp (p r) 4 μ :=
            .of_bound (hP r).aestronglyMeasurable 1 (ae_of_all μ (hpb r))
          have hq₄ (r : Level) : MemLp (q r) 4 μ :=
            .of_bound (hQ r).aestronglyMeasurable 1 (ae_of_all μ (hqb r))
          have hp₂ := memLp_two_discreteQuadraticSum (fun i => hp₄ (g i)) (n+1)
          have hq₂ := memLp_two_discreteQuadraticSum (fun i => hq₄ (g i)) (n+1)
          exact (hOsc.integrable_mul (hp₂.add hq₂)).integrableOn
        · intro x
          dsimp only [discreteQuadraticSum, Function.comp_apply]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.le_sup' (fun j =>
            δ (elapsedGrid a b (n+1) j) (elapsedGrid a b (n+1) (j+1)) x) hi

  refine hLim.trans_eq ?_
  have hInt {w s : Level → Ω → ℝ} (M N : ℝ)
      (hw : Measurable (Function.uncurry w)) (hs : Measurable (Function.uncurry s))
      (hb : ∀ r x, ‖w r x‖ ≤ M) (hc : ∀ r x, ‖s r x‖ ≤ N) :
      Integrable (fun rx : Level × Ω => w rx.1 rx.2 * s rx.1 rx.2)
        ((ν.restrict (Ioc a b)).prod (μ.restrict A)) :=
    integrable_of_ae_norm_le (hw.mul hs).aestronglyMeasurable (K := M*N) <|
      ae_of_all _ fun x => by
        change ‖w x.1 x.2 * s x.1 x.2‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (hb x.1 x.2) (hc x.1 x.2)
          (norm_nonneg _) ((norm_nonneg _).trans (hb x.1 x.2))
  have hJoint {w : Level → Ω → ℝ} (ha : StronglyAdapted F w)
      (hc : ∀ x, Continuous (fun r => w r x)) : Measurable (Function.uncurry w) :=
    measurable_uncurry_of_continuous_of_measurable hc (fun r => ((ha r).mono (F.le r)).measurable)
  have h₀ := hInt (s := fun r _ => k r) K C (hJoint hU hUC) (hkM.comp measurable_fst) hUbb (fun r _ => hkB r)
  have h₁ := hInt _ _ (hJoint hWm₁ hWC₁) hSM₁ (fun r x => (hWbound r x).1) hSB₁
  have h₂ := hInt _ _ (hJoint hWm₂ hWC₂) hSM₂ (fun r x => (hWbound r x).2.1) hSB₂
  have h₃ := hInt _ _ (hJoint hWm₃ hWC₃) hSM₃ (fun r x => (hWbound r x).2.2) hSB₃
  have he₀ : I₀ = ∫ z, U z.1 z.2 * k z.1 ∂((ν.restrict (Ioc a b)).prod (μ.restrict A)) :=
    (integral_prod_symm _ h₀).symm
  have he₁ : I₁ = ∫ z, W₁ z.1 z.2 * S₁ z.1 z.2 ∂((ν.restrict (Ioc a b)).prod (μ.restrict A)) :=
    (integral_prod_symm _ h₁).symm
  have he₂ : I₂ = ∫ z, W₂ z.1 z.2 * S₂ z.1 z.2 ∂((ν.restrict (Ioc a b)).prod (μ.restrict A)) :=
    (integral_prod_symm _ h₂).symm
  have he₃ : I₃ = ∫ z, W₃ z.1 z.2 * S₃ z.1 z.2 ∂((ν.restrict (Ioc a b)).prod (μ.restrict A)) :=
    (integral_prod_symm _ h₃).symm
  rw [he₀, he₁, he₂, he₃]
  let P := (ν.restrict (Ioc a b)).prod (μ.restrict A)
  let e₀ (z : Level × Ω) := U z.1 z.2 * k z.1
  let e₁ (z : Level × Ω) := W₁ z.1 z.2 * S₁ z.1 z.2
  let e₂ (z : Level × Ω) := W₂ z.1 z.2 * S₂ z.1 z.2
  let e₃ (z : Level × Ω) := W₃ z.1 z.2 * S₃ z.1 z.2
  let Z (z : Level × Ω) := U z.1 z.2 *
    (k z.1 - ‖u z.1 z.2 • ζ z.1 z.2 - v z.1 z.2 • η z.1 z.2‖^2/8)
  have hZ : Z = fun z => e₀ z - ((e₁ z+e₂ z)-e₃ z)/8 := by
    funext z
    dsimp only [Z, e₀, e₁, e₂, e₃]
    rw [contrast_energy]
    dsimp only [W₁,W₂,W₃,S₁,S₂,S₃]
    ring
  have hZi : Integrable Z P := by
    rw [hZ]
    exact h₀.sub (((h₁.add h₂).sub h₃).div_const 8)
  calc
    _ = (∫ z, Z z ∂P) := by
      rw [hZ]
      change (∫ z, e₀ z ∂P) - ((∫ z, e₁ z ∂P) + (∫ z, e₂ z ∂P) - (∫ z, e₃ z ∂P))/8 =
        ∫ z, e₀ z - (e₁ z + e₂ z - e₃ z)/8 ∂P
      have hI : Integrable (fun z => (e₁ z+e₂ z-e₃ z)/8) P := ((h₁.add h₂).sub h₃).div_const 8
      rw [integral_sub (show Integrable e₀ P from h₀) hI, integral_div]
      have h' : (∫ z, e₁ z + e₂ z - e₃ z ∂P) =
          (∫ z, e₁ z ∂P) + (∫ z, e₂ z ∂P) - (∫ z, e₃ z ∂P) := by
        calc
          _ = (∫ z, e₁ z + e₂ z ∂P) - (∫ z, e₃ z ∂P) := integral_sub (h₁.add h₂) h₃
          _ = _ := congrArg (· - ∫ z, e₃ z ∂P) (integral_add h₁ h₂)
      rw [h']
    _ = _ := integral_prod_symm _ hZi

end SKUpper

namespace SKUpper

private theorem continuous_probability_version
    {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration Level m} {p : Level → Ω → ℝ}
    (hp : StronglyAdapted F p)
    (hC : ∀ᵐ x ∂μ, Continuous (fun r => p r x))
    (hB : ∀ r, ∀ᵐ x ∂μ, p r x ∈ Icc (0 : ℝ) 1)
    (hnull : ∀ r A, μ A = 0 → MeasurableSet[F r] A) :
    ∃ P : Level → Ω → ℝ,
      StronglyAdapted F P ∧ (∀ x, Continuous (fun r => P r x)) ∧
      (∀ r x, P r x ∈ Icc (0 : ℝ) 1) ∧ (∀ r, P r =ᵐ[μ] p r) := by
  classical
  let bad : Set Ω := {x | ¬ Continuous (fun r => p r x)}
  let P : Level → Ω → ℝ := fun r x => if x ∈ bad then 0 else max 0 (min 1 (p r x))
  have hb : μ bad = 0 := ae_iff.mp hC
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro r
    exact (Measurable.ite (hnull r bad hb) measurable_const
      (measurable_const.max (measurable_const.min (hp r).measurable))).stronglyMeasurable
  · intro x
    by_cases hx : x ∈ bad
    · simpa only [P, hx, ite_true] using (continuous_const : Continuous (fun _ : Level => (0 : ℝ)))
    · have hc : Continuous (fun r => p r x) := not_not.mp hx
      simpa only [P, hx, ite_false] using continuous_const.max (continuous_const.min hc)
  · intro r x
    by_cases hx : x ∈ bad
    · simp [P, hx]
    · simpa only [P, hx, ite_false] using
        (show max (0 : ℝ) (min 1 (p r x)) ∈ Icc 0 1 from
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  · intro r
    filter_upwards [hC, hB r] with x hx hx'
    have hb' : x ∉ bad := fun hh => hh hx
    simp [P, hb', min_eq_right hx'.2, max_eq_right hx'.1]

private theorem past_contains_null {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a r : Level) {A : Set Ω}
    (hA : (X.law : Measure Ω) A = 0) : MeasurableSet[X.past a r] A := by
  let N := MeasurableSpace.generateFrom {E : Set Ω | (X.law : Measure Ω) E = 0}
  letI : MeasurableSpace Ω := m
  have hN : N ≤ X.past a r := by
    unfold ElapsedExperiment.past augmentedPast
    split_ifs
    · exact le_sup_right
    · exact le_iInf fun _ => le_sup_right
  exact hN A (MeasurableSpace.measurableSet_generateFrom
    (show A ∈ {S : Set Ω | (X.law : Measure Ω) S = 0} from hA))

private theorem score_directional_product_at_level
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] {X : ElapsedExperiment D Ω}
    {a r : Level} (hX : X.IsCompatible a)
    (hPast : X.past a r ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {V : Ω → Field D.N} (hV : X.Direction V) (lo hi : ℝ)
    {p q : Ω → ℝ}
    (hp : p =ᵐ[(X.law : Measure Ω)] X.project a r (X.eventIndicator (tailEvent V hi true)))
    (hq : q =ᵐ[(X.law : Measure Ω)] X.project a r (X.eventIndicator (tailEvent V lo false)))
    (hp0 : 0 ≤ᵐ[(X.law : Measure Ω)] p) (hq0 : 0 ≤ᵐ[(X.law : Measure Ω)] q) :
    ∀ᵐ x ∂(X.law : Measure Ω),
      p x * q x * (hi-lo) ≤
        q x * (∑ i, V x i * X.eventCovariance a r (tailEvent V hi true) i x) -
        p x * (∑ i, V x i * X.eventCovariance a r (tailEvent V lo false) i x) := by
  have hh := tail_covariance_at_level hX hPast hV hi true
  have hl := tail_covariance_at_level hX hPast hV lo false
  filter_upwards [hh, hl, hp, hq, hp0, hq0] with x hh hl hp hq hp0 hq0
  have hh' := hh.2
  have hl' := hl.2
  rw [← hp] at hh'
  rw [← hq] at hl'
  have h₁ : p x * (hi - X.project a r (X.spinDot V) x) ≤
      ∑ i, V x i * X.eventCovariance a r (tailEvent V hi true) i x := by
    simpa using hh'
  have h₂ : q x * (X.project a r (X.spinDot V) x - lo) ≤
      -(∑ i, V x i * X.eventCovariance a r (tailEvent V lo false) i x) := by
    simpa only [Bool.false_eq_true, ite_false, neg_one_mul, neg_mul, Finset.sum_neg_distrib,
      neg_sub_neg, one_mul] using hl'
  have h₃ := mul_le_mul_of_nonneg_left h₁ hq0
  have h₄ := mul_le_mul_of_nonneg_left h₂ hp0
  linarith only [h₃, h₄, show q x * (p x * (hi - X.project a r (X.spinDot V) x)) +
    p x * (q x * (X.project a r (X.spinDot V) x - lo)) = p x * q x * (hi - lo) by ring]

end SKUpper

namespace SKUpper

private def futureScoreCoordinate {Ω : Type} (D : Trial)
    (J : Level × Level × Ω → Field D.N) (i : Fin D.N) (z : Level × Ω) : ℝ :=
  ∫ r in Ioi z.1, J (z.1,r,z.2) i ∂freeMeasure D

private theorem measurable_futureScoreCoordinate {Ω : Type} [MeasurableSpace Ω]
    {D : Trial} {J : Level × Level × Ω → Field D.N} (hJ : Measurable J) (i : Fin D.N) :
    Measurable (futureScoreCoordinate D J i) := by
  have : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hm : Measurable (fun u : (Level × Ω) × Level => J (u.1.1,u.2,u.1.2) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp
      (hJ.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  let S : Set ((Level × Ω) × Level) := {x | x.1.1 < x.2}
  have hS : MeasurableSet S := measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd
  have hh := (hm.indicator hS).stronglyMeasurable.integral_prod_right' (ν := freeMeasure D)
  convert hh.measurable using 1
  funext u
  unfold futureScoreCoordinate
  rw [← integral_indicator measurableSet_Ioi]
  rfl

private theorem ae_on_elapsed_product {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (a b : Level)
    {P : Level × Ω → Prop} (hm : MeasurableSet {z | P z})
    (h : ∀ r, a ≤ r → ∀ᵐ x ∂μ, P (r,x)) :
    ∀ᵐ z ∂(elapsedMeasure a b).prod μ, P z := by
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [elapsedMeasure_ae_mem_Icc a b] with r hr
  exact h r hr.1

private theorem strict_score_pair_gap
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] {X : ElapsedExperiment D Ω}
    {a b : Level} (hX : X.IsCompatible a)
    (hPast : ∀ r : Level, a ≤ r →
      X.past a r ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {V : Ω → Field D.N} (hV : X.Direction V) (lo hi : ℝ)
    {p q : Level → Ω → ℝ} {ζ η : Level → Ω → Field D.N}
    (hp : ∀ r, a ≤ r → p r =ᵐ[(X.law : Measure Ω)]
      X.project a r (X.eventIndicator (tailEvent V hi true)))
    (hq : ∀ r, a ≤ r → q r =ᵐ[(X.law : Measure Ω)]
      X.project a r (X.eventIndicator (tailEvent V lo false)))
    (hp0 : ∀ r x, 0 ≤ p r x) (hq0 : ∀ r x, 0 ≤ q r x)
    (hpm : @Measurable (Level × Ω) ℝ
      (.prod inferInstance (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
      inferInstance (Function.uncurry p))
    (hqm : @Measurable (Level × Ω) ℝ
      (.prod inferInstance (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
      inferInstance (Function.uncurry q))
    (hζ : X.HasStrictFutureScore a b (tailEvent V hi true) p ζ)
    (hη : X.HasStrictFutureScore a b (tailEvent V lo false) q η) :
    ∀ᵐ z ∂(@Measure.prod Level Ω inferInstance
        (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
        (elapsedMeasure a b) (X.law : Measure Ω).completion),
      Real.sqrt (clockMass D.N D.β D.ρ) * cdf D z.1 * (p z.1 z.2 * q z.1 z.2 * (hi-lo)) ≤
        q z.1 z.2 * ⟪V z.2, ζ z.1 z.2⟫_ℝ - p z.1 z.2 * ⟪V z.2, η z.1 z.2⟫_ℝ := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let Q := P.completion
  let ν := elapsedMeasure a b
  have : IsFiniteMeasure ν := elapsedMeasure_finite a b
  have : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  obtain ⟨C₁,J₁,hm₁,hj₁,hC₁,hJ₁,hζ⟩ := hζ
  obtain ⟨C₂,J₂,hm₂,hj₂,hC₂,hJ₂,hη⟩ := hη
  let u (i : Fin D.N) (x : Ω) := V x i
  let c₁ (z : Level × Ω) := ∑ i, u i z.2 * C₁ z i
  let c₂ (z : Level × Ω) := ∑ i, u i z.2 * C₂ z i
  let j₁ (z : Level × Ω) := ∑ i, u i z.2 * futureScoreCoordinate D J₁ i z
  let j₂ (z : Level × Ω) := ∑ i, u i z.2 * futureScoreCoordinate D J₂ i z
  have hvm (i : Fin D.N) : @Measurable Ω ℝ m _ (u i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp hV.1).mono hX.2.2.2.1 le_rfl
  have hCm (C : Level × Ω → Field D.N) (hC : @Measurable _ _ (.prod inferInstance m) _ C) :
      @Measurable _ ℝ (.prod inferInstance m) _ (fun z => ∑ i, u i z.2 * C z i) :=
    Finset.measurable_sum _ fun i _ => ((hvm i).comp measurable_snd).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp hC)
  have hJm (J : Level × Level × Ω → Field D.N)
      (hJ : @Measurable _ _ (.prod inferInstance (.prod inferInstance m)) _ J) :
      @Measurable _ ℝ (.prod inferInstance m) _
        (fun z => ∑ i, u i z.2 * futureScoreCoordinate D J i z) :=
    Finset.measurable_sum _ fun i _ => ((hvm i).comp measurable_snd).mul (measurable_futureScoreCoordinate hJ i)
  have hpast : ∀ᵐ z ∂ν.prod Q,
      p z.1 z.2 * q z.1 z.2 * (hi-lo) ≤ q z.1 z.2 * c₁ z - p z.1 z.2 * c₂ z := by
    have hpair := ((MeasurePreserving.id ν).prod (completion_id_preserving P)).measurable
    apply @ae_on_elapsed_product Ωc inferInstance Q inferInstance a b
    · exact measurableSet_le ((hpm.mul hqm).mul_const _)
        ((hqm.mul ((hCm C₁ hm₁).comp hpair)).sub (hpm.mul ((hCm C₂ hm₂).comp hpair)))
    · intro r hr
      have h₁ := ae_all_iff.mpr (hC₁ r hr)
      have h₂ := ae_all_iff.mpr (hC₂ r hr)
      change ∀ᵐ x ∂P, _
      filter_upwards [h₁,h₂,score_directional_product_at_level hX (hPast r hr) hV lo hi (hp r hr) (hq r hr)
        (ae_of_all P (hp0 r)) (ae_of_all P (hq0 r))] with x hx hx' hh
      have he₁ : c₁ (r,x) = ∑ i, u i x * X.eventCovariance a r (tailEvent V hi true) i x :=
        Finset.sum_congr rfl fun i _ => congrArg (u i x * ·) (hx i)
      have he₂ : c₂ (r,x) = ∑ i, u i x * X.eventCovariance a r (tailEvent V lo false) i x :=
        Finset.sum_congr rfl fun i _ => congrArg (u i x * ·) (hx' i)
      exact le_trans hh (le_of_eq (congrArg₂ (· - ·)
        (congrArg (q r x * ·) he₁.symm) (congrArg (p r x * ·) he₂.symm)))
  have hFuture₁ : ∀ᵐ z ∂ν.prod P, 0 ≤ j₁ z := by
    apply ae_on_elapsed_product a b (measurableSet_le measurable_const (hJm J₁ hj₁))
    intro r hr
    simpa [j₁, u, futureScoreCoordinate] using
      strict_future_has_directional_sign hX hr hPast hV hi true hj₁ (fun s hs i => hJ₁ r s hr hs i)
  have hFuture₂ : ∀ᵐ z ∂ν.prod P, j₂ z ≤ 0 := by
    apply ae_on_elapsed_product a b (measurableSet_le (hJm J₂ hj₂) measurable_const)
    intro r hr
    have hh := strict_future_has_directional_sign hX hr hPast hV lo false hj₂ (fun s hs i => hJ₂ r s hr hs i)
    simpa [j₂, u, futureScoreCoordinate, neg_mul, Finset.sum_neg_distrib] using hh
  filter_upwards [hpast, elapsed_completion_prod_ae P ν hFuture₁, elapsed_completion_prod_ae P ν hFuture₂,
    elapsed_completion_prod_ae P ν hζ, elapsed_completion_prod_ae P ν hη] with z hpc hj₁' hj₂' hζ' hη'
  have hz₁ : ⟪V z.2, ζ z.1 z.2⟫_ℝ =
      Real.sqrt (clockMass D.N D.β D.ρ) * (cdf D z.1 * c₁ z + j₁ z) := by
    simp only [PiLp.inner_apply, Real.inner_apply, hζ'.1, c₁, j₁, u, futureScoreCoordinate]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hz₂ : ⟪V z.2, η z.1 z.2⟫_ℝ =
      Real.sqrt (clockMass D.N D.β D.ρ) * (cdf D z.1 * c₂ z + j₂ z) := by
    simp only [PiLp.inner_apply, Real.inner_apply, hη'.1, c₂, j₂, u, futureScoreCoordinate]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hz₁, hz₂]
  have hF : 0 ≤ q z.1 z.2 * j₁ z - p z.1 z.2 * j₂ z :=
    sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (hp0 _ _) hj₂').trans
      (mul_nonneg (hq0 _ _) hj₁'))
  have hc₀ : 0 ≤ cdf D z.1 := Paper.parisiCDF_nonneg D.profile.val z.1
  have hc := mul_le_mul_of_nonneg_left hpc hc₀
  have hadd := le_add_of_nonneg_right (a := cdf D z.1 * (q z.1 z.2 * c₁ z - p z.1 z.2 * c₂ z)) hF
  have h := mul_le_mul_of_nonneg_left (hc.trans hadd) (Real.sqrt_nonneg (clockMass D.N D.β D.ρ))
  convert h using 1 <;> ring

end SKUpper

namespace SKUpper

private theorem hellinger_of_score_gap
    {Ω E : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Level} [IsFiniteMeasure ν]
    {F : Filtration Level m} {a b : Level} (hab : a ≤ b) {p q : Level → Ω → ℝ}
    {ζ η : Level → Ω → E}
    (hp : Martingale p F μ) (hq : Martingale q F μ)
    (hpB : ∀ r x, p r x ∈ Icc (0 : ℝ) 1) (hqB : ∀ r x, q r x ∈ Icc (0 : ℝ) 1)
    (hpC : ∀ x, Continuous (fun r => p r x)) (hqC : ∀ x, Continuous (fun r => q r x))
    (hζm : Measurable (Function.uncurry ζ)) (hηm : Measurable (Function.uncurry η))
    (L : ℝ) (hL₀ : 0 ≤ L) (hζB : ∀ r x, ‖ζ r x‖ ≤ L) (hηB : ∀ r x, ‖η r x‖ ≤ L)
    (hRel : ∀ᵐ z ∂ν.prod μ, ‖ζ z.1 z.2‖ ≤ L*p z.1 z.2 ∧ ‖η z.1 z.2‖ ≤ L*q z.1 z.2)
    (hP : Martingale (fun r x => (p r x)^2 - ∫ t in Ioc a r, ‖ζ t x‖^2 ∂ν) F μ)
    (hQ : Martingale (fun r x => (q r x)^2 - ∫ t in Ioc a r, ‖η t x‖^2 ∂ν) F μ)
    (hSum : Martingale (fun r x => (p r x + q r x)^2 -
      ∫ t in Ioc a r, ‖ζ t x + η t x‖^2 ∂ν) F μ)
    (w k : Level → ℝ) (hwC : Continuous w) (hkM : Measurable k)
    (B C : ℝ) (hwB : ∀ r, w r ∈ Icc (0 : ℝ) B) (hkB : ∀ r, ‖k r‖ ≤ C)
    (hwStep : ∀ s t, a ≤ s → s ≤ t → t ≤ b → w t - w s ≤ w t * ∫ r in Ioc s t, k r ∂ν)
    (hGap : ∀ᵐ z ∂ν.prod μ, 0 < p z.1 z.2 → 0 < q z.1 z.2 →
      k z.1 ≤ ‖(p z.1 z.2)⁻¹ • ζ z.1 z.2 - (q z.1 z.2)⁻¹ • η z.1 z.2‖^2/8)
    {A : Set Ω} (hA : MeasurableSet[F a] A) :
    w b * (∫ x in A, Real.sqrt (p b x*q b x) ∂μ) ≤
      w a * (∫ x in A, Real.sqrt (p a x*q a x) ∂μ) := by
  let ε (n : ℕ) : ℝ := 1 / ((n+1 : ℕ) : ℝ)
  have hε₀ (n : ℕ) : 0 < ε n := by positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_pos n)
  have hε : Tendsto ε atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat 1)
  let U ε (r : Level) (x : Ω) := w r * Real.sqrt ((p r x+ε)*(q r x+ε))
  let d ε (z : Level × Ω) := ((p z.1 z.2 + ε)⁻¹) • ζ z.1 z.2 - ((q z.1 z.2 + ε)⁻¹) • η z.1 z.2
  let G ε (z : Level × Ω) := U ε z.1 z.2 * (k z.1 - ‖d ε z‖^2/8)
  have hpM (r : Level) := ((hp.stronglyAdapted r).mono (F.le r)).measurable
  have hqM (r : Level) := ((hq.stronglyAdapted r).mono (F.le r)).measurable
  have hpm := measurable_uncurry_of_continuous_of_measurable hpC hpM
  have hqm := measurable_uncurry_of_continuous_of_measurable hqC hqM
  have hG (e : ℝ) : Measurable (G e) :=
    ((hwC.measurable.comp measurable_fst).mul (((hpm.add_const e).mul (hqm.add_const e)).sqrt)).mul
      ((hkM.comp measurable_fst).sub
        (((((hpm.add_const e).inv.smul hζm).sub ((hqm.add_const e).inv.smul hηm)).norm.pow_const 2).div_const 8))
  have hU (e : ℝ) (r : Level) : Measurable (U e r) :=
    measurable_const.mul (((hpM r).add_const e).mul ((hqM r).add_const e)).sqrt
  have hb (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (r : Level) (x : Ω) : ‖U e r x‖ ≤ 2*B := by
    have h₀ : 0 ≤ (p r x + e)*(q r x + e) :=
      mul_nonneg (add_nonneg (hpB r x).1 he₀) (add_nonneg (hqB r x).1 he₀)
    have h₁ : (p r x + e)*(q r x + e) ≤ (2:ℝ)^2 :=
      (mul_le_mul (show p r x+e ≤ 2 by linarith [(hpB r x).2])
        (show q r x+e ≤ 2 by linarith [(hqB r x).2])
        (add_nonneg (hqB r x).1 he₀) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)
    have hs : Real.sqrt ((p r x+e)*(q r x+e)) ≤ 2 := by
      simpa using (Real.sqrt_le_sqrt h₁ : _ ≤ Real.sqrt ((2:ℝ)^2))
    dsimp only [U]
    rw [Real.norm_of_nonneg (mul_nonneg (hwB r).1 (Real.sqrt_nonneg _)), mul_comm 2 B]
    exact mul_le_mul (hwB r).2 hs (Real.sqrt_nonneg _) ((hwB r).1.trans (hwB r).2)
  let P := (ν.restrict (Ioc a b)).prod (μ.restrict A)
  have hle : P ≤ ν.prod μ := Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hdom (n : ℕ) :
      ∀ᵐ z ∂P, ‖G (ε n) z‖ ≤ 2*B*(C+(2*L)^2/8) := by
    filter_upwards [ae_mono hle hRel] with z hz
    have h₁ := scaled_probability_bound (ζ z.1 z.2) (hpB _ _).1 (hε₀ n) hL₀ hz.1
    have h₂ := scaled_probability_bound (η z.1 z.2) (hqB _ _).1 (hε₀ n) hL₀ hz.2
    have hD : ‖d (ε n) z‖ ≤ 2*L :=
      (norm_sub_le _ _).trans (by linarith only [h₁,h₂])
    dsimp only [G]
    rw [norm_mul]
    have hu := hb _ (hε₀ n).le (hε₁ n) z.1 z.2
    refine mul_le_mul hu ((norm_sub_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans hu)
    rw [norm_div, norm_pow, Real.norm_of_nonneg (norm_nonneg _), Real.norm_ofNat]
    exact add_le_add (hkB _) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hD 2) (by norm_num))
  have hUc (r : Level) (x : Ω) :
      Tendsto (fun n => U (ε n) r x) atTop (𝓝 (U 0 r x)) :=
    ((continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id)))).tendsto 0).comp hε
  have hT (r : Level) : Tendsto (fun n => ∫ x in A, U (ε n) r x ∂μ) atTop
      (𝓝 (∫ x in A, U 0 r x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 2*B) (fun n => (hU (ε n) r).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (hb _ (hε₀ n).le (hε₁ n) r)) (ae_of_all _ (hUc r))
  have hDCT : Tendsto (fun n => ∫ z, G (ε n) z ∂P) atTop (𝓝 (∫ z, G 0 z ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2*B*(C+(2*L)^2/8))
      (fun n => (hG (ε n)).aestronglyMeasurable) (integrable_const _) hdom ?_
    filter_upwards [ae_mono hle hRel] with z hz
    have hs := (scaled_probability_limit (ζ z.1 z.2) (hpB _ _).1 hz.1).sub
      (scaled_probability_limit (η z.1 z.2) (hqB _ _).1 hz.2)
    simpa only [G, d, add_zero, ε] using (hUc z.1 z.2).mul (tendsto_const_nhds.sub (hs.norm.pow 2 |>.div_const 8))
  have hI (n : ℕ) : Integrable (G (ε n)) P :=
    integrable_of_ae_norm_le (hG (ε n)).aestronglyMeasurable (hdom n)
  have hCompare (n : ℕ) :
      (∫ x in A, U (ε n) b x ∂μ) - (∫ x in A, U (ε n) a x ∂μ) ≤ ∫ z, G (ε n) z ∂P := by
    have h := regularized_hellinger_integral hab hp hq hpB hqB hpC hqC hζm hηm L hζB hηB
      hP hQ hSum w k hwC hkM B C hwB hkB hwStep hA (hε₀ n) (hε₁ n)
    exact h.trans_eq (integral_prod_symm _ (hI n)).symm
  have hEnd := le_of_tendsto_of_tendsto' ((hT b).sub (hT a)) hDCT hCompare
  have h₀ : ∫ z, G 0 z ∂P ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_mono hle hGap] with z hz
    rcases (hpB z.1 z.2).1.eq_or_lt with hpz | hpz
    · simp [G, U, ← hpz]
    rcases (hqB z.1 z.2).1.eq_or_lt with hqz | hqz
    · simp [G, U, ← hqz]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hwB _).1 (Real.sqrt_nonneg _))
      (sub_nonpos.mpr (by simpa only [d, add_zero] using hz hpz hqz))
  have hFinal := sub_nonpos.mp (hEnd.trans h₀)
  simpa only [U, add_zero, integral_const_mul] using hFinal

end SKUpper

namespace SKUpper

private theorem covariance_add_events
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] {X : ElapsedExperiment D Ω} {a r : Level}
    (hX : X.IsCompatible a) {E₁ E₂ E₃ : Ω → Configuration D.N → Bool}
    (he₁ : X.Event E₁) (he₂ : X.Event E₂)
    (h : X.eventIndicator E₃ = X.eventIndicator E₁ + X.eventIndicator E₂)
    (i : Fin D.N) :
    X.eventCovariance a r E₃ i =ᵐ[(X.law : Measure Ω)]
      X.eventCovariance a r E₁ i + X.eventCovariance a r E₂ i := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let Q := P.completion
  let G : MeasurableSpace Ωc := X.past a r
  letI : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (μ := P)
  have : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  let I₁ : Ωc → ℝ := X.eventIndicator E₁
  let I₂ : Ωc → ℝ := X.eventIndicator E₂
  let S : Ωc → ℝ := X.spinCoordinate i
  have hm (E : Ω → Configuration D.N → Bool) (he : X.Event E) :
      Measurable (fun x : Ωc => X.eventIndicator E x) :=
    (@measurable_eventIndicator D Ω m X a hX E he).comp (completion_id_preserving P).measurable
  have hi (E : Ω → Configuration D.N → Bool) (he : X.Event E) :
      Integrable (fun x : Ωc => X.eventIndicator E x) Q :=
    integrable_of_ae_norm_le (μ := Q) (hm E he).aestronglyMeasurable (K := 1) <|
      ae_of_all _ fun x => by
        unfold ElapsedExperiment.eventIndicator
        split <;> norm_num
  have hS : Integrable S Q :=
    integrable_of_ae_norm_le (μ := Q)
      ((@measurable_spinCoordinate D Ω m X a hX i).comp
        (completion_id_preserving P).measurable).aestronglyMeasurable
      (ae_of_all _ (spinCoordinate_bound X i))
  have hmIS (E : Ω → Configuration D.N → Bool) (he : X.Event E) :
      Integrable (fun x : Ωc => X.eventIndicator E x * S x) Q :=
    hS.bdd_mul (hm E he).aestronglyMeasurable (c := 1) <|
      ae_of_all _ fun x => by
        unfold ElapsedExperiment.eventIndicator
        split <;> norm_num
  have he : (fun x : Ωc => X.eventIndicator E₃ x * S x) = I₁*S + I₂*S := by
    funext x
    rw [show X.eventIndicator E₃ x = I₁ x+I₂ x from congrFun h x]
    change (I₁ x + I₂ x) * S x = I₁ x * S x + I₂ x * S x
    ring
  change (fun x : Ωc => _) =ᵐ[Q] _
  filter_upwards [condExp_add (hi E₁ he₁) (hi E₂ he₂) G,
    condExp_add (hmIS E₁ he₁) (hmIS E₂ he₂) G] with x h₁ h₂
  change Q[(fun x : Ωc => X.eventIndicator E₃ x * S x) | G] x -
      Q[(fun x : Ωc => X.eventIndicator E₃ x) | G] x * Q[S | G] x = _
  rw [he]
  have hh : (fun x : Ωc => X.eventIndicator E₃ x) = I₁+I₂ := h
  rw [hh]
  change Q[(fun x : Ωc => X.eventIndicator E₁ x*S x)+(fun x : Ωc => X.eventIndicator E₂ x*S x) | G] x -
      Q[(fun x : Ωc => X.eventIndicator E₁ x)+(fun x : Ωc => X.eventIndicator E₂ x) | G] x * Q[S | G] x = _
  rw [h₁,h₂]
  change _ = (Q[(I₁*S) | G] x - Q[I₁ | G] x * Q[S | G] x) +
    (Q[(I₂*S) | G] x - Q[I₂ | G] x * Q[S | G] x)
  have he₁ : (fun x : Ωc => X.eventIndicator E₁ x*S x) = I₁*S := rfl
  have he₂ : (fun x : Ωc => X.eventIndicator E₂ x*S x) = I₂*S := rfl
  have hI₁ : (fun x : Ωc => X.eventIndicator E₁ x) = I₁ := rfl
  have hI₂ : (fun x : Ωc => X.eventIndicator E₂ x) = I₂ := rfl
  rw [he₁,he₂,hI₁,hI₂]
  simp only [Pi.add_apply]
  ring

private theorem strict_score_add_events
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] {X : ElapsedExperiment D Ω} {a b : Level}
    (hX : X.IsCompatible a)
    (hPast : ∀ r : Level, a ≤ r →
      X.past a r ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {E₁ E₂ E₃ : Ω → Configuration D.N → Bool}
    (he₁ : X.Event E₁) (he₂ : X.Event E₂)
    (he : X.eventIndicator E₃ = X.eventIndicator E₁ + X.eventIndicator E₂)
    {p₁ p₂ p₃ : Level → Ω → ℝ} {ζ₁ ζ₂ ζ₃ : Level → Ω → Field D.N}
    (hs₁ : X.HasStrictFutureScore a b E₁ p₁ ζ₁)
    (hs₂ : X.HasStrictFutureScore a b E₂ p₂ ζ₂)
    (hs₃ : X.HasStrictFutureScore a b E₃ p₃ ζ₃) :
    Function.uncurry ζ₃ =ᵐ[(elapsedMeasure a b).prod (X.law : Measure Ω)]
      Function.uncurry (ζ₁+ζ₂) := by
  let P := (X.law : Measure Ω)
  obtain ⟨C₁,J₁,hC₁,hJ₁,hc₁,hj₁,hζ₁⟩ := hs₁
  obtain ⟨C₂,J₂,hC₂,hJ₂,hc₂,hj₂,hζ₂⟩ := hs₂
  obtain ⟨C₃,J₃,hC₃,hJ₃,hc₃,hj₃,hζ₃⟩ := hs₃
  have hfun (i : Fin D.N) : Continuous (fun x : Field D.N => x i) :=
    PiLp.continuous_apply 2 _ i
  have hC (i : Fin D.N) :
      ∀ᵐ z ∂(elapsedMeasure a b).prod P, C₃ z i = C₁ z i + C₂ z i := by
    apply ae_on_elapsed_product a b
    · exact measurableSet_eq_fun ((hfun i).measurable.comp hC₃)
        (((hfun i).measurable.comp hC₁).add ((hfun i).measurable.comp hC₂))
    · intro r hr
      filter_upwards [hc₁ r hr i, hc₂ r hr i, hc₃ r hr i,
        covariance_add_events hX he₁ he₂ he i] with x hx₁ hx₂ hx₃ hx
      rw [hx₃, hx₁, hx₂]
      exact hx
  have hFuture (i : Fin D.N) :
      ∀ᵐ z ∂(elapsedMeasure a b).prod P,
        futureScoreCoordinate D J₃ i z = futureScoreCoordinate D J₁ i z + futureScoreCoordinate D J₂ i z := by
    apply ae_on_elapsed_product a b
    · exact measurableSet_eq_fun (measurable_futureScoreCoordinate hJ₃ i)
        ((measurable_futureScoreCoordinate hJ₁ i).add (measurable_futureScoreCoordinate hJ₂ i))
    · intro z haz
      let ν := (freeMeasure D).restrict (Ioi z)
      have : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
      let f₁ (u : Level × Ω) := J₁ (z,u.1,u.2) i
      let f₂ (u : Level × Ω) := J₂ (z,u.1,u.2) i
      let f₃ (u : Level × Ω) := J₃ (z,u.1,u.2) i
      have hm₁ : Measurable f₁ := (hfun i).measurable.comp (hJ₁.comp (measurable_const.prodMk measurable_id))
      have hm₂ : Measurable f₂ := (hfun i).measurable.comp (hJ₂.comp (measurable_const.prodMk measurable_id))
      have hm₃ : Measurable f₃ := (hfun i).measurable.comp (hJ₃.comp (measurable_const.prodMk measurable_id))
      have hsec (r : Level) (hr : z < r) : ∀ᵐ x ∂P,
          f₃ (r,x) = f₁ (r,x) + f₂ (r,x) ∧ |f₁ (r,x)| ≤ 2 ∧ |f₂ (r,x)| ≤ 2 := by
        let Ωc := NullMeasurableSpace Ω P
        let Q := P.completion
        let G : MeasurableSpace Ωc := X.past a z
        letI : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (μ := P)
        have : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
        have hG := hPast z haz
        have hR := hPast r (haz.trans hr.le)
        let C₁ : Ωc → ℝ := X.eventCovariance a r E₁ i
        let C₂ : Ωc → ℝ := X.eventCovariance a r E₂ i
        let C₃ : Ωc → ℝ := X.eventCovariance a r E₃ i
        have hc : C₃ =ᵐ[Q] C₁+C₂ := covariance_add_events hX he₁ he₂ he i
        have h₁ := covariance_bounded_integrable hX hR he₁ i
        have h₂ := covariance_bounded_integrable hX hR he₂ i
        have hce := (condExp_congr_ae (m := G) hc).trans (condExp_add h₁.1 h₂.1 G)
        change ∀ᵐ x ∂Q, _
        have hv₁ : (fun x : Ωc => f₁ (r,x)) =ᵐ[Q] Q[C₁ | G] := hj₁ z r haz hr i
        have hv₂ : (fun x : Ωc => f₂ (r,x)) =ᵐ[Q] Q[C₂ | G] := hj₂ z r haz hr i
        have hv₃ : (fun x : Ωc => f₃ (r,x)) =ᵐ[Q] Q[C₃ | G] := hj₃ z r haz hr i
        have hb₁ : ∀ᵐ x ∂Q, |Q[C₁ | G] x| ≤ 2 :=
          norm_condExp_le_of_bound (μ := Q) hG h₁.1 h₁.2
        have hb₂ : ∀ᵐ x ∂Q, |Q[C₂ | G] x| ≤ 2 :=
          norm_condExp_le_of_bound (μ := Q) hG h₂.1 h₂.2
        filter_upwards [hv₁,hv₂,hv₃,hce,hb₁,hb₂] with x h₁ h₂ h₃ hh hb₁ hb₂
        change f₁ (r,x) = Q[C₁ | G] x at h₁
        change f₂ (r,x) = Q[C₂ | G] x at h₂
        change f₃ (r,x) = Q[C₃ | G] x at h₃
        rw [h₃, h₁, h₂]
        exact ⟨hh, hb₁, hb₂⟩
      have hprod : ∀ᵐ u ∂ν.prod P, f₃ u = f₁ u + f₂ u ∧ |f₁ u| ≤ 2 ∧ |f₂ u| ≤ 2 := by
        apply (Measure.ae_prod_iff_ae_ae ?_).mpr
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hsec r hr
        · exact (measurableSet_eq_fun hm₃ (hm₁.add hm₂)).inter
            ((measurableSet_le hm₁.abs measurable_const).inter (measurableSet_le hm₂.abs measurable_const))
      have hXν := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
      filter_upwards [hXν] with x hx
      have hI₁ := integrable_of_ae_norm_le (μ := ν)
        (hm₁.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (hx.mono fun _ h => h.2.1)
      have hI₂ := integrable_of_ae_norm_le (μ := ν)
        (hm₂.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (hx.mono fun _ h => h.2.2)
      exact (integral_congr_ae (hx.mono fun _ h => h.1)).trans (integral_add hI₁ hI₂)
  filter_upwards [hζ₁,hζ₂,hζ₃,ae_all_iff.mpr hC,ae_all_iff.mpr hFuture] with z h₁ h₂ h₃ hc hj
  ext i
  change ζ₃ z.1 z.2 i = ζ₁ z.1 z.2 i + ζ₂ z.1 z.2 i
  rw [h₁.1 i, h₂.1 i, h₃.1 i, hc i]
  change _ * (_ * (_ + _) + futureScoreCoordinate D J₃ i z) =
    _ * (_ * _ + futureScoreCoordinate D J₁ i z) + _ * (_ * _ + futureScoreCoordinate D J₂ i z)
  rw [hj i]
  ring

end SKUpper

namespace SKUpper

private theorem elapsed_integral_eq {a s t b : Level}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (f : Level → ℝ) (hf : Measurable f) :
    (∫ q in Ioc s t, f q ∂elapsedMeasure a b) =
      ∫ r in (s : ℝ)..(t : ℝ), f (projIcc 0 1 zero_le_one r) := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hm : Measurable p := continuous_projIcc.measurable
  have he : p ⁻¹' Ioc s t ∩ Icc (a : ℝ) (b : ℝ) = Ioc (s : ℝ) (t : ℝ) := by
    ext r
    constructor
    · rintro ⟨hr, hab⟩
      have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hab.1, hab.2.trans b.property.2⟩
      change (s : ℝ) < (p r : ℝ) ∧ (p r : ℝ) ≤ (t : ℝ) at hr
      dsimp only [p] at *
      rw [projIcc_of_mem _ h01] at hr
      exact ⟨hr.1, hr.2⟩
    · intro hr
      have hab : r ∈ Icc (a : ℝ) (b : ℝ) := ⟨(show (a : ℝ) ≤ (s : ℝ) from has).trans hr.1.le,
        hr.2.trans (show (t : ℝ) ≤ (b : ℝ) from htb)⟩
      have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hab.1, hab.2.trans b.property.2⟩
      refine ⟨?_, hab⟩
      change (s : ℝ) < (p r : ℝ) ∧ (p r : ℝ) ≤ (t : ℝ)
      dsimp only [p] at *
      rw [projIcc_of_mem _ h01]
      exact ⟨hr.1, hr.2⟩
  change (∫ q in Ioc s t, f q ∂(volume.restrict (Icc (a : ℝ) (b : ℝ))).map p) = _
  rw [setIntegral_map measurableSet_Ioc hf.aestronglyMeasurable hm.aemeasurable,
    intervalIntegral.integral_of_le (show (s : ℝ) ≤ (t : ℝ) from hst)]
  change (∫ r, f (p r) ∂((volume.restrict (Icc (a : ℝ) (b : ℝ))).restrict (p ⁻¹' Ioc s t))) = _
  rw [Measure.restrict_restrict (hm measurableSet_Ioc), he]

private theorem ae_continuous_paths_eq {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : Level → Ω → ℝ}
    (hp : ∀ᵐ x ∂μ, Continuous (fun r => p r x))
    (hq : ∀ᵐ x ∂μ, Continuous (fun r => q r x))
    (he : ∀ r, p r =ᵐ[μ] q r) :
    ∀ᵐ x ∂μ, ∀ r, p r x = q r x := by
  obtain ⟨s, hs, hDense⟩ := TopologicalSpace.exists_countable_dense Level
  have : Countable s := hs.to_subtype
  filter_upwards [hp, hq, ae_all_iff.mpr (fun r : s => he r.val)] with x hx hy he
  exact congrFun (Continuous.ext_on hDense hx hy (fun r hr => he ⟨r,hr⟩))

private theorem event_process_before_entrance
    {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration Level m} {p : Level → Ω → ℝ} (hp : Martingale p F μ)
    {s t : Level} (hst : s ≤ t) (hF : F s = F t) :
    p s =ᵐ[μ] p t := by
  have hh := hp.condExp_ae_eq hst
  rw [hF, condExp_of_stronglyMeasurable (F.le t) (hp.stronglyAdapted t) (hp.integrable t)] at hh
  exact hh.symm

private theorem bounded_event_indicator
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] {X : ElapsedExperiment D Ω}
    {a : Level} (hX : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (he : X.Event E) :
    Integrable (X.eventIndicator E) (X.law : Measure Ω).completion := by
  let P := (X.law : Measure Ω)
  have : IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩
  exact integrable_of_ae_norm_le (μ := P.completion)
    ((measurable_eventIndicator hX he).comp (completion_id_preserving P).measurable).aestronglyMeasurable
    (K := 1) (ae_of_all _ fun x => by unfold ElapsedExperiment.eventIndicator; split <;> norm_num)

private theorem event_projection_bounds
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] {X : ElapsedExperiment D Ω}
    {a r : Level} (hX : X.IsCompatible a)
    (hPast : X.past a r ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {E : Ω → Configuration D.N → Bool} (he : X.Event E) :
    ∀ᵐ x ∂(X.law : Measure Ω), X.project a r (X.eventIndicator E) x ∈ Icc (0 : ℝ) 1 := by
  let P := (X.law : Measure Ω)
  have : IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩
  exact condExp_prob_bounds (μ := P.completion) hPast (bounded_event_indicator hX he)
    (ae_of_all _ fun x => by unfold ElapsedExperiment.eventIndicator; split <;> simp)

private theorem predictable_elapsed_measurable
    {Ω E : Type} [m : MeasurableSpace Ω] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {F : Filtration Level m} {ζ : Level → Ω → E}
    (hζ : IsStronglyPredictable F ζ) : Measurable (Function.uncurry ζ) := by
  exact (hζ.mono (measurableSpace_le_predictable_of_measurableSet
    (fun _ hS => (measurableSet_singleton _).prod (F.le _ _ hS))
    (fun _ _ hS => measurableSet_Ioi.prod (F.le _ _ hS)))).measurable

private def scoreTruncate {Ω E : Type} [Norm E] [Zero E]
    (L : ℝ) (ζ : Level → Ω → E) (r : Level) (x : Ω) : E :=
  if ‖ζ r x‖ ≤ L then ζ r x else 0

private theorem scoreTruncate_measurable
    {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ζ : Level → Ω → E}
    (hζ : Measurable (Function.uncurry ζ)) (L : ℝ) :
    Measurable (Function.uncurry (scoreTruncate L ζ)) :=
  Measurable.ite (measurableSet_le hζ.norm measurable_const) hζ measurable_const

private theorem scoreTruncate_bound {Ω E : Type} [NormedAddCommGroup E]
    (L : ℝ) (hL : 0 ≤ L) (ζ : Level → Ω → E) (r : Level) (x : Ω) :
    ‖scoreTruncate L ζ r x‖ ≤ L := by
  unfold scoreTruncate
  split <;> simp_all

end SKUpper

namespace SKUpper

private theorem martingale_congr_null_complete
    {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration Level m} {p q : Level → Ω → ℝ}
    (hp : Martingale p F μ) (hnull : ∀ r A, μ A = 0 → MeasurableSet[F r] A)
    (he : ∀ r, p r =ᵐ[μ] q r) : Martingale q F μ := by
  refine hp.congr ?_ he
  intro r
  let ν := μ.trim (F.le r)
  letI : MeasurableSpace Ω := F r
  have : ν.IsComplete :=
    ⟨fun s hs => hnull r s (le_antisymm ((le_trim (F.le r)).trans hs.le) bot_le)⟩
  have h₀ : μ {x | p r x ≠ q r x} = 0 := ae_iff.mp (he r)
  have h₁ : p r =ᵐ[ν] q r := ae_iff.mpr
    ((trim_measurableSet_eq (F.le r) (hnull r _ h₀)).trans h₀)
  exact ((hp.stronglyAdapted r).measurable.congr_ae h₁).stronglyMeasurable

private theorem square_compensator_congr_elapsed
    {Ω E : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration Level m} (hnull : ∀ r A, μ A = 0 → MeasurableSet[F r] A)
    {a : Level} {p q : Level → Ω → ℝ} {ζ η : Level → Ω → E}
    (hp : ∀ r, p r =ᵐ[μ] q r)
    (hζ : ∀ x, Measurable (fun r => ‖ζ r x‖^2))
    (he : Function.uncurry ζ =ᵐ[(elapsedMeasure a 1).prod μ] Function.uncurry η)
    (hcomp : Martingale (fun r x => (p r x)^2 -
      ∫ s in (a : ℝ)..(max a r : Level), ‖ζ (projIcc 0 1 zero_le_one s) x‖^2) F μ) :
    Martingale (fun r x => (q r x)^2 - ∫ s in Ioc a r, ‖η s x‖^2 ∂elapsedMeasure a 1) F μ := by
  have : IsFiniteMeasure (elapsedMeasure a 1) := elapsedMeasure_finite a 1
  have hζeq := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  apply martingale_congr_null_complete hcomp hnull
  intro r
  filter_upwards [hp r, hζeq] with x hpx hζx
  rw [hpx]
  congr 1
  by_cases har : a ≤ r
  · rw [max_eq_right har, ← elapsed_integral_eq (a := a) (b := 1) le_rfl har r.property.2
      (fun s => ‖ζ s x‖^2) (hζ x)]
    exact integral_congr_ae (ae_restrict_of_ae (hζx.mono fun r h =>
      congrArg (fun v : E => ‖v‖^2) (show ζ r x = η r x from h)))
  · rw [max_eq_left (le_of_not_ge har), intervalIntegral.integral_same,
      Ioc_eq_empty (not_lt_of_ge (le_of_not_ge har)), setIntegral_empty]

private theorem clock_weight_receipt (D : Trial) (a b : Level) (gap : ℝ) :
    ∃ (w k : Level → ℝ) (B C : ℝ),
      Continuous w ∧ Measurable k ∧ (∀ r, w r ∈ Icc (0 : ℝ) B) ∧
      (∀ r, ‖k r‖ ≤ C) ∧
      (∀ s t, a ≤ s → s ≤ t → t ≤ b →
        w t - w s ≤ w t * ∫ r in Ioc s t, k r ∂elapsedMeasure a 1) ∧
      w a = 1 ∧ w b = Real.exp (elapsedClock D a b * gap^2 / 8) ∧
      ∀ r, k r = (Real.sqrt (clockMass D.N D.β D.ρ) * cdf D r * gap)^2/8 := by
  let c := clockMass D.N D.β D.ρ
  have hc : 0 ≤ c := by
    unfold c clockMass fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  let k₀ (t : ℝ) := c * (cdf D t)^2 * gap^2 / 8
  let k (r : Level) := k₀ r
  let K (r : ℝ) := ∫ s in (a : ℝ)..r, k₀ s
  let w (r : Level) := Real.exp (K r)
  have hm : Monotone (cdf D) := Paper.parisiCDF_monotone _
  have hki (s t : ℝ) : IntervalIntegrable k₀ volume s t := by
    have h₀ : Monotone (fun x : ℝ => (cdf D x)^2) :=
      fun s t hst => pow_le_pow_left₀ (Paper.parisiCDF_nonneg D.profile.val s) (hm hst) 2
    exact ((h₀.intervalIntegrable.const_mul c).mul_const (gap^2)).div_const 8
  have hw : Continuous w := Real.continuous_exp.comp
    ((intervalIntegral.continuous_primitive hki (a : ℝ)).comp continuous_subtype_val)
  have hk : Measurable k := (((hm.measurable.pow_const 2).const_mul c).mul_const (gap^2)).div_const 8
    |>.comp continuous_subtype_val.measurable
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (isCompact_range hw).isBounded
  refine ⟨w,k,B,c*gap^2/8,hw,hk,fun r => ?_,fun r => ?_,?_,?_,?_,?_⟩
  · have hw₀ := (Real.exp_pos (K r)).le
    exact ⟨hw₀, by simpa only [w,Real.norm_of_nonneg hw₀] using hB (w r) ⟨r,rfl⟩⟩
  · have hh := Paper.parisiCDF_nonneg D.profile.val r
    have hh' := Paper.parisiCDF_le_one D.profile.val r
    dsimp only [k,k₀]
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ c*(1:ℝ)*gap^2/8 := by
        gcongr
        exact pow_le_one₀ hh hh'
      _ = _ := by ring
  · intro s t has hst htb
    rw [elapsed_integral_eq (a := a) (b := 1) has hst t.property.2 k hk]
    have hlocal : (∫ r in (s : ℝ)..(t : ℝ), k (projIcc 0 1 zero_le_one r)) =
        ∫ r in (s : ℝ)..(t : ℝ), k₀ r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hr
      have hmem : r ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hr.1, hr.2.trans t.property.2⟩
      simp [k, projIcc_of_mem _ hmem]
    rw [hlocal]
    have he := intervalIntegral.integral_add_adjacent_intervals (hki a s) (hki s t)
    change K s + _ = K t at he
    rw [show (∫ r in (s : ℝ)..(t : ℝ), k₀ r) = K t - K s by linarith only [he]]
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K s - K t)) (Real.exp_nonneg (K t))
    rw [← Real.exp_add, show K t + (K s - K t) = K s by ring] at hl
    change Real.exp (K t) - Real.exp (K s) ≤ Real.exp (K t) * (K t - K s)
    linarith only [hl]
  · simp [w,K]
  · dsimp only [w,K,k₀]
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      elapsedClock, c]
  · intro r
    dsimp only [k,k₀]
    rw [mul_pow,mul_pow,Real.sq_sqrt hc]

end SKUpper

public theorem SKUpper.elapsedPredictionConditionalHellinger_of_deps :
    SKUpper.RestartInnovationStatement → SKUpper.ElapsedPredictionConditionalHellingerStatement := by
  classical
  intro h D hN hρ Ω m X a b hab hX V hV _ _ lo hi hgap
  dsimp only
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let Q := P.completion
  letI : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (μ := P)
  let ν := elapsedMeasure a 1
  have : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  have : IsFiniteMeasure ν := elapsedMeasure_finite a 1
  have ha : a < (1 : Level) := hab.trans_le b.property.2
  let E₁ := tailEvent V hi true
  let E₂ := tailEvent V lo false
  let E₃ (x : Ω) (σ : Configuration D.N) := E₁ x σ || E₂ x σ
  have hE₁ : X.Event E₁ := measurable_tailEvent hV hi true
  have hE₂ : X.Event E₂ := measurable_tailEvent hV lo false
  have hE₃ : X.Event E₃ := by
    intro σ
    exact (measurable_of_finite (fun x : Bool × Bool => x.1 || x.2)).comp
      ((hE₁ σ).prodMk (hE₂ σ))
  have hE : X.eventIndicator E₃ = X.eventIndicator E₁ + X.eventIndicator E₂ := by
    funext x
    change (if E₁ x (X.sample x).2 || E₂ x (X.sample x).2 then (1 : ℝ) else 0) =
      (if E₁ x (X.sample x).2 then 1 else 0) + (if E₂ x (X.sample x).2 then 1 else 0)
    dsimp [E₁,E₂,tailEvent]
    by_cases h₁ : hi ≤ testSpin (V x) (X.sample x).2
    · have h₂ : ¬testSpin (V x) (X.sample x).2 ≤ lo := by linarith
      simp [h₁,h₂]
    · by_cases h₂ : testSpin (V x) (X.sample x).2 ≤ lo <;> simp [h₁,h₂]
  obtain ⟨p₀,ζ₀,hp₀,hζ₀⟩ := eventInnovationScore_of_restart h D hN hρ Ω X a 1 ha hX E₁ hE₁
  obtain ⟨q₀,η₀,hq₀,hη₀⟩ := eventInnovationScore_of_restart h D hN hρ Ω X a 1 ha hX E₂ hE₂
  obtain ⟨r₀,ξ₀,hr₀,hξ₀⟩ := eventInnovationScore_of_restart h D hN hρ Ω X a 1 ha hX E₃ hE₃
  obtain ⟨hpEq,hpC,F,hF,_,_,hζPred,_,hpM,hpSq,_⟩ := hp₀
  obtain ⟨hqEq,hqC,F₂,hF₂,_,_,hηPred,_,hqM,hqSq,_⟩ := hq₀
  obtain ⟨hrEq,hrC,F₃,hF₃,_,_,hξPred,_,hrM,hrSq,_⟩ := hr₀
  have hF₂' : F₂ = F := by ext r S; rw [hF₂,hF]
  have hF₃' : F₃ = F := by ext r S; rw [hF₃,hF]
  subst F₂
  subst F₃
  have hPast (r : Level) (har : a ≤ r) : X.past a r ≤
      NullMeasurableSpace.instMeasurableSpace (μ := P) := by
    change (show MeasurableSpace Ωc from X.past a r) ≤
      (NullMeasurableSpace.instMeasurableSpace (μ := P) : MeasurableSpace Ωc)
    rw [← max_eq_right har, ← hF r]
    exact F.le r
  have hnull (r : Level) (A : Set Ωc) (hA : Q A = 0) : MeasurableSet[F r] A := by
    rw [hF r]
    exact past_contains_null X a (max a r) hA
  have hearly (r : Level) (hra : r ≤ a) : F r = F a := by
    rw [hF r, hF a, max_self, max_eq_left hra]
  have hBounds {g : Level → Ωc → ℝ} {E : Ω → Configuration D.N → Bool} (he : X.Event E)
      (hM : Martingale g F Q)
      (hG : ∀ r, a ≤ r → g r =ᵐ[P] X.project a r (X.eventIndicator E)) (r : Level) :
      ∀ᵐ x ∂Q, g r x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : a ≤ r
    · filter_upwards [hG r h, event_projection_bounds hX (hPast r h) he] with x hx hy
      change g r x = _ at hx
      rw [hx]
      exact hy
    · have hra := le_of_not_ge h
      filter_upwards [event_process_before_entrance hM hra (hearly r hra),
        hG a le_rfl,event_projection_bounds hX (hPast a le_rfl) he] with x hx hy hz
      rwa [hx, hy]
  obtain ⟨p,hpA,hpC',hpB,hpp⟩ := continuous_probability_version (Ω := Ωc) (μ := Q) (F := F) hpM.stronglyAdapted hpC
    (hBounds hE₁ hpM hpEq) hnull
  obtain ⟨q,hqA,hqC',hqB,hqq⟩ := continuous_probability_version (Ω := Ωc) (μ := Q) (F := F) hqM.stronglyAdapted hqC
    (hBounds hE₂ hqM hqEq) hnull
  have hp' : Martingale p F Q := hpM.congr hpA (fun r => (hpp r).symm)
  have hq' : Martingale q F Q := hqM.congr hqA (fun r => (hqq r).symm)
  have hpV (r : Level) (har : a ≤ r) :
      p r =ᵐ[Q] X.project a r (X.eventIndicator E₁) := (hpp r).trans (hpEq r har)
  have hqV (r : Level) (har : a ≤ r) :
      q r =ᵐ[Q] X.project a r (X.eventIndicator E₂) := (hqq r).trans (hqEq r har)
  have hpAll : ∀ᵐ x ∂P, ∀ r, p r x = p₀ r x :=
    ae_continuous_paths_eq (Ω := Ωc) (μ := Q) (ae_of_all Q hpC') hpC hpp
  have hqAll : ∀ᵐ x ∂P, ∀ r, q r x = q₀ r x :=
    ae_continuous_paths_eq (Ω := Ωc) (μ := Q) (ae_of_all Q hqC') hqC hqq
  have hr' (r : Level) : r₀ r =ᵐ[Q] fun x => p r x + q r x := by
    have hadd (s : Level) (hs : a ≤ s) :
        r₀ s =ᵐ[Q] fun x => p s x + q s x := by
      have hm := condExp_add (bounded_event_indicator hX hE₁) (bounded_event_indicator hX hE₂)
        (X.past a s)
      filter_upwards [hrEq s hs, hpV s hs, hqV s hs, hm] with x hx hy hz hm
      change r₀ s x = Q[X.eventIndicator E₃ | X.past a s] x at hx
      rw [hE,hm] at hx
      refine hx.trans ?_
      change X.project a s (X.eventIndicator E₁) x + X.project a s (X.eventIndicator E₂) x =
        p s x + q s x
      rw [hy,hz]
    by_cases har : a ≤ r
    · exact hadd r har
    · have hra := le_of_not_ge har
      filter_upwards [event_process_before_entrance (Ω := Ωc) (μ := Q) hrM hra (hearly r hra), hadd a le_rfl,
        event_process_before_entrance (Ω := Ωc) (μ := Q) hp' hra (hearly r hra),
        event_process_before_entrance (Ω := Ωc) (μ := Q) hq' hra (hearly r hra)] with x hu hv hp hq
      rw [hu,hv,hp,hq]
  have hζ₁ : X.HasStrictFutureScore a 1 E₁ p ζ₀ := by
    obtain ⟨C,J,hC,hJ,ha,hb,h⟩ := hζ₀
    refine ⟨C,J,hC,hJ,ha,hb,?_⟩
    filter_upwards [h, Measure.quasiMeasurePreserving_snd.ae hpAll] with z h hz
    simpa only [hz z.1] using h
  have hη₁ : X.HasStrictFutureScore a 1 E₂ q η₀ := by
    obtain ⟨C,J,hC,hJ,ha,hb,h⟩ := hη₀
    refine ⟨C,J,hC,hJ,ha,hb,?_⟩
    filter_upwards [h, Measure.quasiMeasurePreserving_snd.ae hqAll] with z h hz
    simpa only [hz z.1] using h
  let L := 2 * Real.sqrt (clockMass D.N D.β D.ρ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let ζ := scoreTruncate L ζ₀
  let η := scoreTruncate L η₀
  have hZ := predictable_elapsed_measurable (Ω := Ωc) hζPred
  have hT := predictable_elapsed_measurable (Ω := Ωc) hηPred
  have hΞ := predictable_elapsed_measurable (Ω := Ωc) hξPred
  have hZrel : ∀ᵐ z ∂ν.prod Q, ‖ζ₀ z.1 z.2‖ ≤ L*p z.1 z.2 := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hζ₁
    exact elapsed_completion_prod_ae P ν (h.mono fun _ h => h.2)
  have hTrel : ∀ᵐ z ∂ν.prod Q, ‖η₀ z.1 z.2‖ ≤ L*q z.1 z.2 := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hη₁
    exact elapsed_completion_prod_ae P ν (h.mono fun _ h => h.2)
  have hZe : Function.uncurry ζ₀ =ᵐ[ν.prod Q] Function.uncurry ζ := by
    filter_upwards [hZrel] with z hz
    have hh := hz.trans (mul_le_of_le_one_right hL (hpB z.1 z.2).2)
    change ζ₀ z.1 z.2 = scoreTruncate L ζ₀ z.1 z.2
    simp [scoreTruncate,hh]
  have hTe : Function.uncurry η₀ =ᵐ[ν.prod Q] Function.uncurry η := by
    filter_upwards [hTrel] with z hz
    have hh := hz.trans (mul_le_of_le_one_right hL (hqB z.1 z.2).2)
    change η₀ z.1 z.2 = scoreTruncate L η₀ z.1 z.2
    simp [scoreTruncate,hh]
  have hRel : ∀ᵐ z ∂ν.prod Q, ‖ζ z.1 z.2‖ ≤ L*p z.1 z.2 ∧ ‖η z.1 z.2‖ ≤ L*q z.1 z.2 := by
    filter_upwards [hZe,hTe,hZrel,hTrel] with z hz ht hr hs
    change ζ₀ z.1 z.2 = ζ z.1 z.2 at hz
    change η₀ z.1 z.2 = η z.1 z.2 at ht
    exact ⟨hz ▸ hr,ht ▸ hs⟩
  have hΞe : Function.uncurry ξ₀ =ᵐ[ν.prod Q] Function.uncurry (ζ+η) := by
    have hA := elapsed_completion_prod_ae P ν (strict_score_add_events hX hPast hE₁ hE₂ hE
      hζ₀ hη₀ hξ₀)
    filter_upwards [hA,hZe,hTe] with z ha hz ht
    exact ha.trans (congrArg₂ (· + ·) hz ht)
  have ⟨w,k,B,C,hw,hk,hwB,hkB,hwStep,hwa,hwb,hke⟩ := clock_weight_receipt D a b (hi-lo)
  have hGap : ∀ᵐ z ∂ν.prod Q, 0 < p z.1 z.2 → 0 < q z.1 z.2 →
      k z.1 ≤ ‖(p z.1 z.2)⁻¹ • ζ z.1 z.2 - (q z.1 z.2)⁻¹ • η z.1 z.2‖^2/8 := by
    have hJ := strict_score_pair_gap hX hPast hV lo hi hpV hqV
      (fun r x => (hpB r x).1) (fun r x => (hqB r x).1)
      (measurable_uncurry_of_continuous_of_measurable hpC' (fun r => ((hpA r).mono (F.le r)).measurable))
      (measurable_uncurry_of_continuous_of_measurable hqC' (fun r => ((hqA r).mono (F.le r)).measurable))
      hζ₁ hη₁
    filter_upwards [hJ,hZe,hTe,Measure.quasiMeasurePreserving_snd.ae
      (show ∀ᵐ x ∂Q, ‖V x‖ ≤ 1 from hV.2)] with z hj hz ht hv hp hq
    let θ := Real.sqrt (clockMass D.N D.β D.ρ) * cdf D z.1 * (hi-lo)
    have hθ : 0 ≤ θ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Paper.parisiCDF_nonneg _ _)) (sub_nonneg.mpr hgap.le)
    let s := (p z.1 z.2)⁻¹ • ζ z.1 z.2 - (q z.1 z.2)⁻¹ • η z.1 z.2
    have hsep : θ ≤ inner ℝ (V z.2) s := by
      have hprod : θ * (p z.1 z.2 * q z.1 z.2) ≤
          q z.1 z.2 * inner ℝ (V z.2) (ζ₀ z.1 z.2) -
          p z.1 z.2 * inner ℝ (V z.2) (η₀ z.1 z.2) := by
        calc
          _ = Real.sqrt (clockMass D.N D.β D.ρ) * cdf D z.1 * (p z.1 z.2 * q z.1 z.2 * (hi-lo)) := by
            dsimp [θ]; ring
          _ ≤ _ := hj
      have h := (le_div_iff₀ (mul_pos hp hq)).2 hprod
      change _ ≤ inner ℝ (V z.2) ((p z.1 z.2)⁻¹ • ζ z.1 z.2 - (q z.1 z.2)⁻¹ • η z.1 z.2)
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
      change ζ₀ z.1 z.2 = ζ z.1 z.2 at hz
      change η₀ z.1 z.2 = η z.1 z.2 at ht
      rw [← hz,← ht]
      convert h using 1
      field_simp [hp.ne',hq.ne']
    have hn := real_inner_le_norm (V z.2) s
    have hm := mul_le_mul_of_nonneg_right hv (norm_nonneg s)
    rw [hke]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hθ (by linarith only [hsep,hn,hm]) 2) (by norm_num)
  have hSq₁ := square_compensator_congr_elapsed (Ω := Ωc) (μ := Q) hnull (fun r => (hpp r).symm)
    (fun x => ((hZ.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2) hZe hpSq
  have hSq₂ := square_compensator_congr_elapsed (Ω := Ωc) (μ := Q) hnull (fun r => (hqq r).symm)
    (fun x => ((hT.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2) hTe hqSq
  have hSq₃ := square_compensator_congr_elapsed (Ω := Ωc) (μ := Q) hnull hr'
    (fun x => ((hΞ.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2) hΞe hrSq
  let H (r : Level) (x : Ωc) := Real.sqrt (p r x*q r x)
  have hHi (r : Level) : Integrable (H r) Q :=
    integrable_of_ae_norm_le ((hpA r).mul (hqA r) |>.mono (F.le r)).measurable.sqrt.aestronglyMeasurable
      (K := 1) (ae_of_all Q fun x => by
      change ‖Real.sqrt (p r x * q r x)‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (mul_le_one₀ (hpB r x).2 (hqB r x).1 (hqB r x).2))
  have hEst : Q[H b | F a] ≤ᵐ[Q]
      fun x => Real.exp (-elapsedClock D a b * (hi-lo)^2/8) * H a x := by
    apply condExp_le_of_past_integrals (F.le a) (hHi b) ((hHi a).const_mul _)
      (((hpA a).mul (hqA a)).measurable.sqrt.stronglyMeasurable.const_mul _)
    intro A hA
    have hv := hellinger_of_score_gap (Ω := Ωc) (μ := Q) hab.le hp' hq' hpB hqB hpC' hqC'
      (scoreTruncate_measurable hZ L) (scoreTruncate_measurable hT L)
      L hL (scoreTruncate_bound L hL ζ₀) (scoreTruncate_bound L hL η₀) hRel
      hSq₁ hSq₂ hSq₃ w k hw hk B C hwB hkB hwStep hGap hA
    rw [hwa,one_mul,hwb] at hv
    rw [integral_const_mul]
    change (∫ x in A, H b x ∂Q) ≤ _
    rw [show -elapsedClock D a b * (hi-lo)^2/8 = -(elapsedClock D a b * (hi-lo)^2/8) by ring,
      Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 hv
  have hH (r : Level) (har : a ≤ r) :
      H r =ᵐ[Q] X.hellinger a r (X.spinDot V) lo hi := by
    filter_upwards [hpV r har,hqV r har] with x hx hy
    rw [tailEvent_indicator] at hx hy
    simp [H, hx, hy, ElapsedExperiment.hellinger]
  have he := condExp_congr_ae (m := F a) (hH b hab.le)
  have hf := hH a le_rfl
  change ∀ᵐ x ∂Q, _
  filter_upwards [hEst,he,hf] with x h₁ h₂ h₃
  change _ ≤ _ at h₁
  rw [h₂,h₃,hF a,max_self] at h₁
  exact h₁
