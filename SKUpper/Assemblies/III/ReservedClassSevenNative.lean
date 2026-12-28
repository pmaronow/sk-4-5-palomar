module
public import SKUpper.Statements.III.ReservedGroupsV2Parts
public import SKUpper.Marked.FixedBindingV3
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SKUpper.ReservedClassSeven

theorem phase_sum_eq (D : SKUpper.Trial) (a : ℝ) (rw : Bool)
    (z : SKUpper.Level × SKUpper.Level) (hz : z.2 ≤ z.1) :
    (D.ρ / SKUpper.multiplierGap D z.2) *
      (SKUpper.withProtectedAppends D z.2 z.2
          (fun A => SKUpper.reservedReplacementWith D z.2 a A rw) -
        SKUpper.withProtectedAppends D z.1 z.2
          (fun A => SKUpper.reservedReplacementWith D z.2 a A rw)) =
    SKUpper.reservedActualPhaseValue D a rw true z +
      SKUpper.reservedActualPhaseValue D a rw false z := by
  rcases lt_or_eq_of_le hz with h | h
  · simp only [SKUpper.reservedActualPhaseValue, h, ↓reduceIte, SKUpper.responseWeight]
    simp
    ring
  · have h' : ¬ z.2 < z.1 := by rw [h]; exact lt_irrefl _
    simp only [SKUpper.reservedActualPhaseValue, h', ↓reduceIte]
    rw [h]
    simp

theorem replacement_eq_phase_integral (D : SKUpper.Trial)
    (π : Measure (SKUpper.Level × SKUpper.Level)) (a : ℝ) (rw : Bool)
    (hord : ∀ᵐ z ∂π, z.2 ≤ z.1) :
    SKUpper.reservedReplacementIntegral D π a rw =
      ∫ z, (SKUpper.reservedActualPhaseValue D a rw true z +
        SKUpper.reservedActualPhaseValue D a rw false z) ∂π := by
  unfold SKUpper.reservedReplacementIntegral SKUpper.pairedExterior
  refine integral_congr_ae ?_
  filter_upwards [hord] with z hz
  exact phase_sum_eq D a rw z hz

theorem ordered_of_domain {D : SKUpper.Trial} {K : SKUpper.Constants D.β}
    {tag : SKUpper.TrialClass} {i : ℕ} {π : Measure (SKUpper.Level × SKUpper.Level)}
    {C G : ℝ} (h : SKUpper.ReservedExteriorDomainV2 D K tag i π C G) :
    ∀ᵐ z ∂π, z.2 ≤ z.1 := by
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := h
  have h6 := hc 6 (by decide)
  exact h6.2.1.mono (fun _ hz => hz.1)

private theorem row_integrable_full {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {raw : Bool} {i precision : ℕ} {C V : ℝ}
    (R : ReservedActualRow D π a raw i precision C V) :
    Integrable R.term.integrand (π.prod (Measure.pi fun _ : Fin R.r => freeRanks D.s)) := by
  have he : R.term.occupied.indicator R.term.integrand = R.term.integrand := by
    funext z
    by_cases hz : z ∈ R.term.occupied
    · simp [hz]
    · simp [hz, ReservedActualTerm.integrand, ReservedActualTerm.coefficient]
  rw [← he]
  exact (integrable_indicator_iff R.term.occupiedMeasurable).2 R.integrable

private theorem row_integral_fubini {D : Trial} {π : Measure (Level × Level)}
    [SFinite π] {a : ℝ} {raw : Bool} {i precision : ℕ} {C V : ℝ}
    (R : ReservedActualRow D π a raw i precision C V) :
    (∫ z, (∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s)) ∂π) =
      ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r R.term.occupied := by
  have : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  rw [← integral_prod _ (row_integrable_full R)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    simp [ReservedActualTerm.integrand, ReservedActualTerm.coefficient, hz])).symm

private theorem integral_list_sum {I X : Type*} [MeasurableSpace X] {μ : Measure X}
    (L : List I) (f : I → X → ℝ) (hf : ∀ i ∈ L, Integrable (f i) μ) :
    (∫ x, (L.map (fun i => f i x)).sum ∂μ) = (L.map (fun i => ∫ x, f i x ∂μ)).sum := by
  classical
  induction L with
  | nil => simp
  | cons i L ih =>
    have ht (j : I) (hj : j ∈ L) := hf j (List.mem_cons_of_mem i hj)
    have hi : Integrable (fun x => (L.map (fun j => f j x)).sum) μ := by
      clear ih hf
      induction L with
      | nil => simp
      | cons j L ih =>
        exact (ht j (List.mem_cons_self ..)).add (ih (fun l hl => ht l (List.mem_cons_of_mem j hl)))
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hf i (List.mem_cons_self ..)) hi, ih ht]

private theorem sum_phases {I : Type*} (L : List I) (phase : I → Bool) (g : I → ℝ) :
    (((L.filter (fun i => phase i == true)).map g).sum +
      ((L.filter (fun i => phase i == false)).map g).sum) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [beq_true, beq_false] at ih
    cases hi : phase i <;> simp [hi] <;> linarith only [ih]

theorem replacement_eq_piece_integrals {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {π : Measure (Level × Level)} {i precision : ℕ}
    {a C G V : ℝ} {raw : Bool}
    (h : ReservedExteriorDomainV2 D K tag i π C G)
    (rows : List (ReservedActualRow D π a raw i precision C V))
    (hrows : ∀ᵐ z ∂π, ∀ phase : Bool,
      reservedActualPhaseValue D a raw phase z =
        ((rows.filter (fun R => R.term.tied == phase)).map (fun R =>
          ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum) :
    reservedReplacementIntegral D π a raw =
      (rows.map (fun R => ∑ j : Fin R.count,
        ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j))).sum := by
  have : IsFiniteMeasure π := h.2.2.2.2.2.2.1 6 (by decide) |>.1
  have : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  rw [replacement_eq_phase_integral D π a raw (ordered_of_domain h)]
  calc
    _ = ∫ z, (rows.map (fun R =>
        ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum ∂π := by
      apply integral_congr_ae
      filter_upwards [hrows] with z hz
      rw [hz true, hz false]
      apply sum_phases
    _ = _ := by
      rw [integral_list_sum]
      · congr 1
        apply List.map_congr_left
        intro R _
        rw [row_integral_fubini]
        exact R.partition.pieces_integral
          (π.prod (Measure.pi (fun _ : Fin R.r => freeRanks D.s))) R.term.integrand R.integrable
      · intro R _
        exact (row_integrable_full R).integral_prod_left

theorem occupied_integral_eq_chart {D : Trial} {a : ℝ} {raw : Bool}
    {r : ℕ} {B : Type} [MeasurableSpace B]
    {P : ReservedActualTerm D a raw r B} {π : Measure (Level × Level)}
    {S : Set (ReservedActualLabels r)} {u : ℕ}
    {Q : Marked.NativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)}
    {J Ω : Type} [MeasurableSpace J] [MeasurableSpace Ω]
    {A : TwoAppendChart D J 4} {actual : ProbabilityMeasure Ω}
    {X : ChartObservation A actual (physicalRow D) u 3}
    {record : J × ℝ → ReservedActualLabels r} {readout : J × ℝ → Ω → B × ℝ × ℝ}
    (hNative : P.BindsNative π S u Q) (hChart : Q.ChartBound A actual X record readout)
    (hInt : Integrable P.integrand (Marked.creationMeasure π D.s r S)) :
    (∫ z, P.integrand z ∂Marked.creationMeasure π D.s r S) =
      ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
        (∫ z, z.2.1 * z.2.2 ∂(actual : Measure Ω).map (readout iw)) ∂A.base.prod (freeRanks D.s) := by
  obtain ⟨hb, _, hs, _, hn⟩ := hNative
  obtain ⟨hm, _, _, _, hlaw, hae⟩ := hChart.1
  have hmap : ((A.base.prod (freeRanks D.s)).restrict A.orderPiece).map record =
      Marked.creationMeasure π D.s r S := by
    rw [hlaw, Q.paying_law, hb, hs]
  conv_lhs => rw [← hmap, integral_map hm.aemeasurable (hmap ▸ hInt.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem A.orderMeasurable, hae] with iw hi he
  obtain ⟨hP, hsource, hout, _, _, _, _, htest⟩ := hn _ (hs ▸ (hChart.2.2.2 iw hi).1)
  rw [he.1, he.2.2.2, htest]
  simp [ReservedActualTerm.integrand, ReservedActualTerm.coefficient, hP,
    Marked.NativeSourcePiece.paying, Marked.sourcePayingHistory, hsource, hout]

private theorem retained_pairing {I Ω Γ B : Type} [MeasurableSpace I]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B]
    (R : RetainedData I Ω Γ B) (i : I) (d : Level)
    (Y : Ω → ℝ) (Z U : Γ → ℝ) (a v : B → ℝ) (bound : ℝ)
    (hm : Measurable a) (hv : Measurable v)
    (hjoint : (R.actual : Measure Ω).map (R.observe i) =
      (R.model : Measure Γ).map (R.represent i))
    (hiY : Integrable Y (R.actual : Measure Ω))
    (hce : (R.actual : Measure Ω)[Y | R.actualField i] =ᵐ[(R.actual : Measure Ω)]
      fun x => v (R.observe i x))
    (hce' : (R.model : Measure Γ)[Z | R.modelPrefix d] =ᵐ[(R.model : Measure Γ)]
      fun x => v (R.represent i x))
    (hret : Measurable[R.actualField i] (fun x => a (R.observe i x)))
    (hU : (fun x => a (R.represent i x)) =ᵐ[(R.model : Measure Γ)] U)
    (hbound : ∀ᵐ x ∂(R.model : Measure Γ), ‖U x‖ ≤ bound) :
    (∫ x, a (R.observe i x) * Y x ∂(R.actual : Measure Ω)) =
      ∫ x, U x * ((R.model : Measure Γ)[Z | R.modelPrefix d]) x ∂(R.model : Measure Γ) := by
  have ho : Measurable (R.observe i) := R.observedMeasurable.comp (measurable_const.prodMk measurable_id :
    Measurable (fun x : Ω => (i,x)))
  have hr : Measurable (R.represent i) := R.representedMeasurable.comp (measurable_const.prodMk measurable_id :
    Measurable (fun x : Γ => (i,x)))
  have hMB : MeasurableSet {b : B | ‖a b‖ ≤ bound} :=
    measurableSet_le hm.norm measurable_const
  have hBA : ∀ᵐ x ∂(R.actual : Measure Ω), ‖a (R.observe i x)‖ ≤ bound := by
    apply (ae_map_iff ho.aemeasurable hMB).mp
    rw [hjoint]
    apply (ae_map_iff hr.aemeasurable hMB).mpr
    filter_upwards [hU, hbound] with x hx hy
    rwa [hx]
  have hpull := condExp_stronglyMeasurable_mul_of_bound (R.actualSub i)
    hret.stronglyMeasurable hiY bound hBA
  let F : B → ℝ := fun b => a b * v b
  have hF : Measurable F := hm.mul hv
  calc
    _ = ∫ x, ((R.actual : Measure Ω)[(fun y => a (R.observe i y)) * Y | R.actualField i]) x
          ∂(R.actual : Measure Ω) := (integral_condExp (R.actualSub i)).symm
    _ = ∫ x, F (R.observe i x) ∂(R.actual : Measure Ω) := by
      apply integral_congr_ae
      filter_upwards [hpull, hce] with x hx hy
      simpa only [F, Pi.mul_apply, hy] using hx
    _ = ∫ x, F (R.represent i x) ∂(R.model : Measure Γ) := by
      rw [← integral_map ho.aemeasurable hF.aestronglyMeasurable, hjoint,
        integral_map hr.aemeasurable hF.aestronglyMeasurable]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hU, hce'] with x hx hy
      simp [F, ← hx, hy]

private theorem family_pairing {I J Ω Γ B : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] {R : RetainedData (I × J) Ω Γ B} {μ : Measure I} {ν : Measure J}
    {S : Set (I × J)} {d : I → Level} {Y : I × J → Ω → ℝ} {Z : J → Γ → ℝ}
    {v a : I × J → B → ℝ} {U : I → Γ → ℝ} {ij : I × J}
    (hr : FamilyReceiver R μ ν S d Y Z v) (hf : FamilyRetainedFactor R S a U)
    (hij : ij ∈ S) (bound : ℝ) (hb : ∀ᵐ x ∂(R.model : Measure Γ), ‖U ij.1 x‖ ≤ bound) :
    (∫ x, a ij (R.observe ij x) * Y ij x ∂(R.actual : Measure Ω)) =
      ∫ x, U ij.1 x *
        ((R.model : Measure Γ)[Z ij.2 | R.modelPrefix (d ij.1)]) x ∂(R.model : Measure Γ) := by
  obtain ⟨_, _, _, _, _, hm, H⟩ := hr
  obtain ⟨_, he, hY, _, hce, hce'⟩ := H ij hij
  obtain ⟨ha, _, H⟩ := hf
  obtain ⟨hret, hU⟩ := H ij hij
  exact retained_pairing R ij (d ij.1) (Y ij) (Z ij.2) (U ij.1) (a ij) (v ij)
    bound (ha.comp measurable_prodMk_left) (hm.comp measurable_prodMk_left)
    he hY hce hce' hret hU hb

theorem fixed_prefix_pairing {I Ω Γ B : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B]
    {R : RetainedData I Ω Γ B} {S : Set I} {Y : I → Ω → ℝ}
    {Z W : Γ → ℝ} {v w : I → B → ℝ} {b : ℝ}
    (receiver : FixedReceiverOn R S Y Z v)
    (outside : FixedOutsideMultiplier R S w W b)
    {i : I} (hi : i ∈ S) :
    (∫ x, w i (R.observe i x) * Y i x ∂(R.actual : Measure Ω)) =
      ∫ x, W x *
        ((R.model : Measure Γ)[Z | R.modelPrefix (R.departure i)]) x ∂(R.model : Measure Γ) := by
  obtain ⟨_, _, _, hv, _, rec⟩ := receiver
  obtain ⟨hjoint, hY, hce, hce'⟩ := rec i hi
  obtain ⟨_, hb, hw, hret⟩ := outside
  obtain ⟨hmeas, hW⟩ := hret i hi
  exact retained_pairing R i (R.departure i) (Y i) Z W (w i) (v i) b
    (hw.comp measurable_prodMk_left) (hv.comp measurable_prodMk_left)
    hjoint hY hce hce' hmeas hW (.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

theorem fixed_raw_pairing {I Ω Γ B E : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n} {P : PayingHistory I B}
    {F : Marked.FixedNativePieceV3 row k u l P} {R : RetainedData I Ω Γ B}
    {X : Marked.FixedRawObservation F R.actual} {H : RepresentativeHistory R.model modelRow E}
    {G : Marked.FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H}
    {v w : I → B → ℝ} {W : Γ → ℝ} {b : ℝ}
    (fixed : Marked.BoundFixedReceiverOnV3 F R X H G v)
    (outside : FixedOutsideMultiplier R F.piece w W b) {i : I} (hi : i ∈ F.piece)
    (hfirst : X.first i =ᵐ[(R.actual : Measure Ω)] fun x => w i (R.observe i x))
    (hretainedPrefix : Measurable[R.separatorField i] (w i)) :
    Measurable[augmentedPast (R.actual : Measure Ω) (F.rawPrefix X.sample i) (F.entryLevel i)]
      (fun x => w i (R.observe i x)) ∧
    (∫ x, X.first i x * X.terminal i x ∂(R.actual : Measure Ω)) =
      ∫ x, W x * (R.model : Measure Γ)[G.terminal ∘ H.sample |
        R.modelPrefix (G.departure i)] x ∂(R.model : Measure Γ) := by
  have hp := (fixed.designated i hi).1.trans (fixed.actualPrefix i hi)
  have hd := (fixed.designated i hi).2.1
  have hW : Measurable[Marked.actualSeparator R i] (fun x => w i (R.observe i x)) := by
    unfold Marked.actualSeparator
    exact (hretainedPrefix.comp (Measurable.of_comap_le le_rfl)).mono le_sup_left le_rfl
  refine ⟨hp ▸ hW, ?_⟩
  rw [← hd]
  exact (integral_congr_ae (hfirst.mono (fun x h => congrArg (· * X.terminal i x) h))).trans
    (fixed_prefix_pairing fixed.receiver outside hi)

private theorem endpointWidth_nonneg' (D : Trial) : 0 ≤ endpointWidth D.N := by
  unfold endpointWidth
  positivity

private theorem abs_clip_le_radius {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    |clip b x| ≤ b := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_clip_le_input {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    |clip b x| ≤ |x| := by
  rw [abs_le]
  refine ⟨le_trans (le_min ?_ (neg_abs_le x)) (le_max_right _ _), ?_⟩
  · linarith [abs_nonneg x]
  · exact max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))

private theorem abs_centeredSelf_le_one (D : Trial) (q : Level) (x : Sample D) :
    |centeredSelf D q x| ≤ 1 := by
  have ⟨h₀, h₁⟩ := QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q x
  have ⟨hm₀, hm₁⟩ := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  change 0 ≤ selfOverlap D q x at h₀
  change selfOverlap D q x ≤ 1 at h₁
  change 0 ≤ expectedSelfOverlap D q at hm₀
  change expectedSelfOverlap D q ≤ 1 at hm₁
  rw [centeredSelf, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem abs_clipMean_le_radius (D : Trial) (q : Level) :
    |clipMean D q| ≤ endpointWidth D.N := by
  classical
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  suffices h : ∀ z, |pairClip D q z| ≤ endpointWidth D.N by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one, clipMean] using
      (norm_integral_le_of_norm_le_const (μ := physicalLaw D) (f := pairClip D q)
        (.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z))
  intro z
  let p := QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (q : ℝ).toNNReal z.1
  let μ := QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
    (oldTime D) (oldTimeBound D) q (z.1.1,p)
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hs : (∑ σ : QuantitativePaper.Configuration D.N, μ.real {σ}) = 1 := by simp
  have hw (σ τ : QuantitativePaper.Configuration D.N) :
      0 ≤ μ.real {σ} * μ.real {τ} := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  change |∑ σ, ∑ τ, μ.real {σ} * μ.real {τ} *
    clip (endpointWidth D.N) (QuantitativePaper.overlap D.N σ τ - expectedSelfOverlap D q)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ : QuantitativePaper.Configuration D.N,
        ∑ τ : QuantitativePaper.Configuration D.N, μ.real {σ} * μ.real {τ} * endpointWidth D.N := by
      apply Finset.sum_le_sum
      intro σ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro τ _
      rw [abs_mul, abs_of_nonneg (hw σ τ)]
      exact mul_le_mul_of_nonneg_left
        (abs_clip_le_radius (endpointWidth_nonneg' D) _) (hw σ τ)
    _ = endpointWidth D.N := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul]

private theorem abs_reservedCenteredExterior_le (D : Trial) (a : ℝ) (ha : 0 ≤ a)
    (q o : Level) (x : Sample D) :
    |reservedCenteredExterior D a q o x| ≤ 4 * endpointWidth D.N := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  let U := fun y => reservedClip D q a (centeredSelf D q y) (centeredSelf D o y)
  have hU (y : Sample D) : |U y| ≤ 2 * endpointWidth D.N := by
    let s := centeredSelf D q y
    let t := centeredSelf D o y
    change |clip (endpointWidth D.N) s * clip (2 * |s| + a) t - clipMean D q * t| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₀ : |clip (2 * |s| + a) t| ≤ 1 :=
      (abs_clip_le_input (by positivity) t).trans (abs_centeredSelf_le_one D o y)
    have h₁ := mul_le_mul (abs_clip_le_radius (endpointWidth_nonneg' D) s)
      h₀ (abs_nonneg _) (endpointWidth_nonneg' D)
    have h₂ := mul_le_mul (abs_clipMean_le_radius D q)
      (abs_centeredSelf_le_one D o y) (abs_nonneg _) (endpointWidth_nonneg' D)
    linarith
  have hm : |∫ y, U y ∂physicalLaw D| ≤ 2 * endpointWidth D.N := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := physicalLaw D) (f := U)
        (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hU y))
  exact (abs_sub _ _).trans (by linarith [hU x])

private theorem integral_payoff_map {B Ω : Type} [MeasurableSpace B] [MeasurableSpace Ω]
    (μ : Measure Ω) (obs : Ω → B) (U V : Ω → ℝ)
    (ho : Measurable obs) (hU : Measurable U) (hV : Measurable V) :
    (∫ z, z.2.1 * z.2.2 ∂μ.map (fun x => (obs x,U x,V x))) =
      ∫ x, U x * V x ∂μ :=
  integral_map (ho.prodMk (hU.prodMk hV)).aemeasurable
    (measurable_snd.fst.mul measurable_snd.snd).aestronglyMeasurable

theorem forward_chart_integral_eq {D : Trial} {a : ℝ} {r u : ℕ}
    {B J Ω Γ E : Type} [MeasurableSpace B] [MeasurableSpace J] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace E]
    {P : ReservedActualTerm D a false r B} {π : Measure (Level × Level)}
    {S : Set (ReservedActualLabels r)}
    {Q : Marked.NativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)}
    {A : TwoAppendChart D J 4} {record : J × ℝ → ReservedActualLabels r}
    {R : RetainedData (J × ℝ) Ω Γ B} {X : ChartObservation A R.actual (physicalRow D) u 3}
    {H : RepresentativeHistory R.model (physicalRow D) E}
    {F : Marked.ReceivingExperiment J ℝ Ω Γ B E}
    {data : J × ℝ → H.Sample → B} {pay : J → H.Sample → ℝ} {test : ℝ → H.Sample → ℝ}
    {grid : ChronologyChoice J} {payBand rankBand precision : ℕ} {basePrice C V ε T : ℝ}
    {v w : J × ℝ → B → ℝ}
    (hNative : P.BindsNative π S u Q)
    (hBound : Marked.BoundForwardChartReceivesV2 Q A record R X (physicalRow D) H F
      data pay test grid payBand rankBand precision π basePrice C V ε T P.tied v w)
    {originalSample : Γ → Sample D} {originalLevel : J → Level} (ha : 0 ≤ a)
    (hPay : ∀ i x, F.pay i x =
      reservedCenteredExterior D a (A.original i).2 (originalLevel i) (originalSample x))
    (hInt : Integrable P.integrand (Marked.creationMeasure π D.s r S)) :
    (∫ z, P.integrand z ∂Marked.creationMeasure π D.s r S) =
      ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
        (∫ x, F.pay iw.1 x *
          ((R.model : Measure Γ)[F.test iw.2 | R.modelPrefix (grid.exteriorDeparture iw.1)]) x
          ∂(R.model : Measure Γ)) ∂A.base.prod (freeRanks D.s) := by
  obtain ⟨hChart, _, _, _, _, _, _, hReceiver, hFactor, _⟩ := hBound
  rw [occupied_integral_eq_chart hNative hChart hInt]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem A.orderMeasurable] with iw hi
  congr 1
  have ho : Measurable (R.observe iw) := R.observedMeasurable.comp measurable_prodMk_left
  have hw : Measurable (w iw) := hFactor.1.comp measurable_prodMk_left
  have hY : Measurable (F.terminal iw) := hReceiver.2.2.2.1.comp measurable_prodMk_left
  have hW : Measurable (fun x => w iw (R.observe iw x)) := hw.comp ho
  rw [integral_payoff_map _ _ _ _ ho hW hY]
  apply family_pairing hReceiver hFactor hi (4 * endpointWidth D.N)
  filter_upwards with x
  rw [Real.norm_eq_abs, hPay]
  apply abs_reservedCenteredExterior_le D a ha

theorem reverse_chart_integral_eq {D : Trial} {a : ℝ} {r u : ℕ}
    {B J Ω Γ E : Type} [MeasurableSpace B] [MeasurableSpace J] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace E]
    {P : ReservedActualTerm D a false r B} {π : Measure (Level × Level)}
    {S : Set (ReservedActualLabels r)}
    {Q : Marked.NativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)}
    {A : TwoAppendChart D J 4} {record : J × ℝ → ReservedActualLabels r}
    {R : RetainedData (ℝ × J) Ω Γ B} {X : ChartObservation A R.actual (physicalRow D) u 3}
    {H : RepresentativeHistory R.model (physicalRow D) E}
    {F : Marked.ReceivingExperiment ℝ J Ω Γ B E}
    {data : ℝ × J → H.Sample → B} {pay : ℝ → H.Sample → ℝ} {test : J → H.Sample → ℝ}
    {grid : ChronologyChoice J} {payBand rankBand precision : ℕ} {basePrice C V ε T : ℝ}
    {v w : ℝ × J → B → ℝ}
    (hNative : P.BindsNative π S u Q)
    (hBound : Marked.BoundReverseChartReceivesV2 Q A record R X (physicalRow D) H F
      data pay test grid payBand rankBand precision π basePrice C V ε T P.tied v w)
    {freshSample : Γ → Sample D}
    (hPay : ∀ w x, F.pay w x = centeredSelf D (freeQuantile D w) (freshSample x))
    (hInt : Integrable P.integrand (Marked.creationMeasure π D.s r S)) :
    (∫ z, P.integrand z ∂Marked.creationMeasure π D.s r S) =
      ∫ iw in A.orderPiece, A.coefficient iw.1 iw.2 *
        (∫ x,
          ((R.model : Measure Γ)[F.test iw.1 | R.modelPrefix (grid.rankDeparture iw.2)]) x *
          F.pay iw.2 x ∂(R.model : Measure Γ)) ∂A.base.prod (freeRanks D.s) := by
  obtain ⟨hChart, _, _, _, _, _, _, hReceiver, hFactor, _⟩ := hBound
  rw [occupied_integral_eq_chart hNative hChart hInt]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem A.orderMeasurable] with iw hi
  congr 1
  let wi := (iw.2,iw.1)
  have ho : Measurable (R.observe wi) := R.observedMeasurable.comp measurable_prodMk_left
  have hw : Measurable (w wi) := hFactor.1.comp measurable_prodMk_left
  have hY : Measurable (F.terminal wi) := hReceiver.2.2.2.1.comp measurable_prodMk_left
  change (∫ z, z.2.1 * z.2.2 ∂(R.actual : Measure Ω).map (fun x =>
    (R.observe wi x, F.terminal wi x, w wi (R.observe wi x)))) = _
  have hW : Measurable (fun x => w wi (R.observe wi x)) := hw.comp ho
  rw [integral_payoff_map _ _ _ _ ho hY hW]
  have hb : ∀ᵐ x ∂(R.model : Measure Γ), ‖F.pay wi.1 x‖ ≤ 1 := by
    filter_upwards with x
    rw [Real.norm_eq_abs, hPay]
    exact abs_centeredSelf_le_one D _ _
  simpa only [mul_comm, wi] using (family_pairing hReceiver hFactor (ij := wi) hi 1 hb)

theorem reverse_parent_mass {D : Trial} {J : Type} [MeasurableSpace J]
    (A : TwoAppendChart D J 4) (depth : Option ℕ) :
    reservedReverseParentVariation A depth univ =
      ((rankCells depth).map (fun h =>
        SignedMeasure.totalVariation
          (A.base.withDensityᵥ (rankContrast D.s A.coefficient depth h)) univ)).sum := by
  unfold reservedReverseParentVariation exteriorOccurrences
  induction rankCells depth with
  | nil => simp
  | cons h L ih =>
    simp only [List.map_cons, List.sum_cons, Measure.add_apply, Measure.map_apply
      A.originalMeasurable MeasurableSet.univ, Set.preimage_univ, ih]

theorem term_bound_by_variation {D : Trial} {a : ℝ} {raw : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a raw r B)
    (π : Measure (Level × Level)) (S : Set (ReservedActualLabels r)) (bound : ℝ)
    (hcoef : Integrable P.coefficient (Marked.creationMeasure π D.s r S))
    (hmom : ∀ᵐ z ∂Marked.creationMeasure π D.s r S,
      |∫ x, x.2.1 * x.2.2 ∂P.observations z| ≤ bound) :
    |∫ z, P.integrand z ∂Marked.creationMeasure π D.s r S| ≤ bound * (P.variation π S).real univ := by
  let μ := Marked.creationMeasure π D.s r S
  have hvar : (P.variation π S).real univ = ∫ z, ‖P.coefficient z‖ ∂μ := by
    rw [ReservedActualTerm.variation, MeasureTheory.measureReal_def, Measure.map_apply
      measurable_fst MeasurableSet.univ, Set.preimage_univ, SignedMeasure.totalVariation_eq_variation,
      Measure.variation_withDensityᵥ hcoef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      integral_norm_eq_lintegral_enorm hcoef.aestronglyMeasurable]
  rw [hvar, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hcoef.norm.const_mul bound)
  filter_upwards [hmom] with z hz
  simp only [ReservedActualTerm.integrand, norm_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans_eq (mul_comm _ _)

private theorem reservedRow_integrand_zero {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {payBand precision : ℕ} {C V : ℝ}
    (R : ReservedActualRow D π a rawError payBand precision C V)
    {z : ReservedActualLabels R.r} (hz : z ∉ R.term.occupied) : R.term.integrand z = 0 := by
  simp [ReservedActualTerm.integrand, ReservedActualTerm.coefficient, hz]

private theorem reservedRow_integrable {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {payBand precision : ℕ} {C V : ℝ}
    (R : ReservedActualRow D π a rawError payBand precision C V) :
    Integrable R.term.integrand (π.prod (Measure.pi (fun _ : Fin R.r => freeRanks D.s))) := by
  have hOn : IntegrableOn R.term.integrand R.term.occupied
      (π.prod (Measure.pi (fun _ : Fin R.r => freeRanks D.s))) := R.integrable
  have h := hOn.integrable_indicator R.term.occupiedMeasurable
  exact h.congr (Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ R.term.occupied
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, reservedRow_integrand_zero R hz])

private theorem reservedRow_integrate_fibers {D : Trial} {π : Measure (Level × Level)} [SFinite π] {a : ℝ}
    {rawError : Bool} {payBand precision : ℕ} {C V : ℝ}
    (R : ReservedActualRow D π a rawError payBand precision C V) :
    let ν := Measure.pi (fun _ : Fin R.r => freeRanks D.s)
    Integrable (fun z => ∫ w, R.term.integrand (z,w) ∂ν) π ∧
    (∫ z, (∫ w, R.term.integrand (z,w) ∂ν) ∂π) =
      ∑ j : Fin R.count,
        ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j) := by
  intro ν
  have : IsFiniteMeasure (freeRanks D.s) :=
    ⟨by rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have h := reservedRow_integrable R
  refine ⟨h.integral_prod_left, ?_⟩
  rw [← integral_prod R.term.integrand h]
  calc
    _ = ∫ z, R.term.occupied.indicator R.term.integrand z ∂π.prod ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ R.term.occupied
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz, reservedRow_integrand_zero R hz]
    _ = ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r R.term.occupied :=
      integral_indicator R.term.occupiedMeasurable
    _ = _ := R.partition.pieces_integral (π.prod ν) R.term.integrand R.integrable

private theorem integrate_reserved_rows {D : Trial} {π : Measure (Level × Level)} [SFinite π] {a : ℝ}
    {rawError : Bool} {payBand precision : ℕ} {C V : ℝ}
    (rows : List (ReservedActualRow D π a rawError payBand precision C V)) :
    let F := fun R : ReservedActualRow D π a rawError payBand precision C V =>
      fun z => ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s)
    Integrable (fun z => (rows.map (fun R => F R z)).sum) π ∧
    (∫ z, (rows.map (fun R => F R z)).sum ∂π) =
      (rows.map (fun R => ∑ j : Fin R.count,
        ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j))).sum := by
  intro F
  induction rows with
  | nil => simp
  | cons R rows ih =>
    have hR := reservedRow_integrate_fibers R
    constructor
    · exact hR.1.add ih.1
    · simp only [List.map_cons, List.sum_cons]
      rw [integral_add hR.1 ih.1, hR.2, ih.2]

private theorem reserved_phase_integrals {D : Trial} {π : Measure (Level × Level)} [SFinite π] {a : ℝ}
    {rawError : Bool} {payBand precision : ℕ} {C V : ℝ}
    (rows : List (ReservedActualRow D π a rawError payBand precision C V))
    (h : ∀ᵐ z ∂π, ∀ phase : Bool,
      reservedActualPhaseValue D a rawError phase z =
        ((rows.filter (fun R => R.term.tied == phase)).map (fun R =>
          ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum)
    (phase : Bool) :
    Integrable (reservedActualPhaseValue D a rawError phase) π ∧
    (∫ z, reservedActualPhaseValue D a rawError phase z ∂π) =
      ((rows.filter (fun R => R.term.tied == phase)).map (fun R => ∑ j : Fin R.count,
        ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j))).sum := by
  have hrows := integrate_reserved_rows (rows.filter (fun R => R.term.tied == phase))
  exact ⟨hrows.1.congr (h.mono fun _ hz => (hz phase).symm),
    (integral_congr_ae (h.mono fun _ hz => hz phase)).trans hrows.2⟩

private def reservedExteriorIntegrand (D : Trial) (a : ℝ) (rawError : Bool) (z : Level × Level) : ℝ :=
  responseWeight D z * (withProtectedAppends D z.2 z.2
    (fun A => reservedReplacementWith D z.2 a A rawError) -
    withProtectedAppends D z.1 z.2 (fun A => reservedReplacementWith D z.2 a A rawError))

private theorem reservedExteriorIntegrand_eq_phases {D : Trial} {π : Measure (Level × Level)}
    (a : ℝ) (rawError : Bool) (horder : ∀ᵐ z ∂π, z.2 ≤ z.1) :
    reservedExteriorIntegrand D a rawError =ᵐ[π] fun z =>
      reservedActualPhaseValue D a rawError false z + reservedActualPhaseValue D a rawError true z := by
  filter_upwards [horder] with z hz
  by_cases hlt : z.2 < z.1
  · simp only [reservedExteriorIntegrand, reservedActualPhaseValue, ite_eq_left hlt, Bool.false_eq_true,
      ite_false, ite_true, neg_mul, one_mul]
    ring
  · have he : z.2 = z.1 := le_antisymm hz (le_of_not_gt hlt)
    simp [reservedExteriorIntegrand, reservedActualPhaseValue, he]

theorem reservedSignedClass_eq_of_localSplit {D : Trial} {K : Constants D.β} {tag : TrialClass}
    {π : Measure (Level × Level)} {a C G V : ℝ} {payBand : ℕ}
    (hD : ReservedExteriorDomainV2 D K tag payBand π C G)
    (hC : ReservedActualMeetCertificate D π payBand C V a)
    (hSplit : ∀ᵐ z ∂π, z.2 < z.1 → ∀ p ∈ ({z.1,z.2} : Set Level),
      componentClassValue D p z.2 6 = withProtectedAppends D p z.2
        (fun A => reservedReplacementWith D z.2 a A false) + withProtectedAppends D p z.2
        (fun A => reservedReplacementWith D z.2 a A true)) :
    signedClassIntegral D 6 π =
      reservedReplacementIntegral D π a false + reservedReplacementIntegral D π a true := by
  have hpair := hD.2.2.2.2.2.2.1 6 (by decide)
  have := hpair.1
  have horder := hpair.2.1.mono fun _ hz => hz.1
  have hi (b : Bool) : Integrable (reservedExteriorIntegrand D a b) π := by
    obtain ⟨rows, hrows, _⟩ := hC.2 b 1 Nat.one_pos
    exact ((reserved_phase_integrals rows hrows false).1.add
      (reserved_phase_integrals rows hrows true).1).congr
        (reservedExteriorIntegrand_eq_phases a b horder).symm
  change _ = (∫ z, reservedExteriorIntegrand D a false z ∂π) +
    (∫ z, reservedExteriorIntegrand D a true z ∂π)
  rw [← integral_add (hi false) (hi true)]
  apply integral_congr_ae
  filter_upwards [horder, hSplit] with z hz hs
  by_cases he : z.1 = z.2
  · simp [signedClassIntegrand, reservedExteriorIntegrand, he]
  · have hlt : z.2 < z.1 := lt_of_le_of_ne hz (Ne.symm he)
    have hp := hs hlt z.1 (by simp)
    have hq := hs hlt z.2 (by simp)
    simp only [signedClassIntegrand, ite_eq_right he, show (6 : Fin 13) ≠ 11 by decide,
      show (6 : Fin 13) ≠ 12 by decide, ite_false, hp, hq, reservedExteriorIntegrand, responseWeight]
    ring

structure PieceNormLedger (J : Type) [Fintype J] (pay : J → ℝ) (mass bound precision : ℝ) where
  charge : J → ℝ
  energy : J → ℝ
  error : J → ℝ
  charge_nonneg : ∀ j, 0 ≤ charge j
  energy_nonneg : ∀ j, 0 ≤ energy j
  pointwise : ∀ j, |pay j| ≤ Real.sqrt (charge j) * Real.sqrt (energy j) + error j
  charge_total : ∑ j, charge j ≤ mass
  energy_total : ∑ j, energy j ≤ bound ^ 2 / mass
  error_total : ∑ j, error j ≤ precision

theorem PieceNormLedger.abs_sum_le {J : Type} [Fintype J] {pay : J → ℝ}
    {mass bound precision : ℝ} (L : PieceNormLedger J pay mass bound precision)
    (hmass : 0 < mass) (hbound : 0 ≤ bound) :
    |∑ j, pay j| ≤ bound + precision := by
  classical
  have hnorm : (∑ j, Real.sqrt (L.charge j) * Real.sqrt (L.energy j)) ≤
      Real.sqrt (∑ j, L.charge j) * Real.sqrt (∑ j, L.energy j) :=
    Real.sum_sqrt_mul_sqrt_le _ L.charge_nonneg L.energy_nonneg
  have hsqrt : Real.sqrt mass * Real.sqrt (bound ^ 2 / mass) = bound := by
    rw [← Real.sqrt_mul hmass.le]
    rw [show mass * (bound ^ 2 / mass) = bound ^ 2 by field_simp]
    exact Real.sqrt_sq hbound
  calc
    _ ≤ ∑ j, |pay j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (Real.sqrt (L.charge j) * Real.sqrt (L.energy j) + L.error j) :=
      Finset.sum_le_sum fun j _ => L.pointwise j
    _ ≤ bound + precision := by
      rw [Finset.sum_add_distrib]
      refine add_le_add (hnorm.trans ?_) L.error_total
      exact (mul_le_mul (Real.sqrt_le_sqrt L.charge_total)
        (Real.sqrt_le_sqrt L.energy_total) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsqrt

abbrev RowPiece {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {raw : Bool} {i precision : ℕ}
    (rows : List (ReservedActualRow D π a raw i precision C V)) :=
  Σ j : Fin rows.length, Fin (rows.get j).count

def rowPieceIntegral {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {raw : Bool} {i precision : ℕ}
    (rows : List (ReservedActualRow D π a raw i precision C V)) (j : RowPiece rows) : ℝ :=
  let R := rows.get j.1
  ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j.2)

private theorem rowPiece_sum {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {raw : Bool} {i precision : ℕ}
    (rows : List (ReservedActualRow D π a raw i precision C V)) :
    (∑ j : RowPiece rows, rowPieceIntegral rows j) =
      (rows.map (fun R => ∑ j : Fin R.count,
        ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j))).sum := by
  classical
  rw [Fintype.sum_sigma]
  simpa [List.map_ofFn, List.sum_ofFn, rowPieceIntegral] using
    congrArg List.sum
      (List.ofFn_getElem_eq_map rows (fun R => ∑ j : Fin R.count,
        ∫ z, R.term.integrand z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j)))

def NativeRowNormBudgetStatement (raw : Bool) : Prop :=
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
      (π : Measure (Level × Level)) (a : ℝ), D.β = β →
      ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
      ReservedActualMeetCertificate D π i C V (min a 1) →
      ∃ (precision : ℕ) (rows : List (ReservedActualRow D π (min a 1) raw i precision C V)),
        0 < precision ∧
        (∀ᵐ z ∂π, ∀ phase : Bool,
          reservedActualPhaseValue D (min a 1) raw phase z =
            ((rows.filter (fun R => R.term.tied == phase)).map (fun R =>
              ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum) ∧
        let cap := if raw then reservedCone D i π a else a / signedMass D
        ∃ L : PieceNormLedger (RowPiece rows) (rowPieceIntegral rows)
          (C ^ 2 * signedBand D i) (A * logSize D.N ^ k * cap) (A * signedPrecisionError D P),
          ∀ j : RowPiece rows,
            let R := rows.get j.1
            let Q := R.piece j.2
            L.charge j = (R.term.variation π (R.partition.piece j.2)).real univ ∨
              ∃ depth level, L.charge j = (Q.variation depth level).real univ ∨
                L.charge j = (Q.parent depth level).real univ

set_option maxHeartbeats 500000 in
theorem replacement_price_of_budget {raw : Bool} (budget : NativeRowNormBudgetStatement raw) :
    ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
    ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
        (π : Measure (Level × Level)) (a : ℝ), D.β = β →
        ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
        ReservedActualMeetCertificate D π i C V (min a 1) →
        let cap := if raw then reservedCone D i π a else a / signedMass D
        |reservedReplacementIntegral D π (min a 1) raw| ≤
          A * logSize D.N ^ k * cap + A * signedPrecisionError D P := by
  intro β C G V P hβ hC hG hV hP
  obtain ⟨A, k, hA, hk, hBudget⟩ := budget β C G V P hβ hC hG hV hP
  refine ⟨A, k, hA, hk, ?_⟩
  intro D K tag i π a hD hd ha cert
  obtain ⟨precision, rows, _, hrows, L, _⟩ := hBudget D K tag i π a hD hd ha cert
  have hv := hd.2.2.1
  have hρ := hd.2.1
  have hT : 0 ≤ signedMesh D := by unfold signedMesh endpointWidth; positivity
  have ha₀ := hT.trans ha
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hβD := D.positiveBeta
  have hM : 0 < signedMass D := by unfold signedMass clockMass fieldSpeed; positivity
  have hcap : 0 ≤ if raw then reservedCone D i π a else a / signedMass D := by
    cases raw
    · exact div_nonneg ha₀ hM.le
    · unfold reservedCone
      positivity
  rw [replacement_eq_piece_integrals hd rows hrows, ← rowPiece_sum]
  have hlog : 0 ≤ logSize D.N := by
    unfold logSize
    have hN₀ : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith)]
  exact L.abs_sum_le (mul_pos (sq_pos_of_pos hC) hv)
    (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hlog _)) hcap)

def WholeSlotNormBudgetStatement : Prop := NativeRowNormBudgetStatement false

def RawOverflowNormBudgetStatement : Prop := NativeRowNormBudgetStatement true

theorem reservedWholeSlotV2_of_budget (budget : WholeSlotNormBudgetStatement) :
    ReservedGroupsClassSevenWholeSlotV2Statement :=
  replacement_price_of_budget budget

theorem classSeven_component_sum (strict : Bool) (O Q : TestedOrigin)
    (m : OverlapPart → OverlapPart → ProtectedPart → ℝ) :
    ([OverlapPart.prefix, .thermal].map (fun a =>
      ([OverlapPart.prefix, .thermal].map (fun b =>
        ([ProtectedPart.whole, .projected, .privateResidual].map (fun p =>
          if componentClass strict O Q a b p = some 6 then m a b p else 0)).sum)).sum)).sum =
    if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn O then
      m .prefix .prefix .whole + m .prefix .thermal .whole
    else if componentClass true O Q .prefix .prefix .whole = some 6 ∧ !isDrawn Q then
      m .prefix .prefix .whole + m .thermal .prefix .whole
    else 0 := by
  classical
  cases strict <;> cases O <;> cases Q <;> simp [componentClass, isDrawn]

theorem reservedReplacementMoment_split {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart) :
    let P := physicalSummandLaw D X 2 3
    let G := X.history.original
    let O := if originalFirst then X.first else X.second
    let F := if originalFirst then X.second else X.first
    let wO : Fin 3 := if originalFirst then 1 else 2
    let wF : Fin 3 := if originalFirst then 2 else 1
    let f := fun y : ObservedTreeSample D.N X.arity 3 =>
      physicalPairPart D G F y.1 y.2.1 (y.2.2 wF) fresh
    let r := fun y : ObservedTreeSample D.N X.arity 3 =>
      physicalProtectedPart q X y .whole * physicalPairPart D G O y.1 y.2.1 (y.2.2 wO) .prefix
    let u := reservedWholeSlot (D := D) a q X originalFirst
    Integrable f P → (∫ y, f y ∂P) = 0 → Integrable (fun y => r y * f y) P →
    Integrable (fun y => u y * f y) P →
    reservedReplacementMoment (D := D) q a X originalFirst fresh false +
      reservedReplacementMoment (D := D) q a X originalFirst fresh true = ∫ y, r y * f y ∂P := by
  intro P G O F wO wF f r u hf hzero hr hu
  let c := ∫ y, u y ∂P
  change (∫ y, (u y - c) * f y ∂P) + (∫ y, (r y - u y) * f y ∂P) = _
  simp_rw [sub_mul]
  rw [integral_sub hu (hf.const_mul c), integral_const_mul, hzero, integral_sub hr hu]
  ring

def LocalSplitStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G V : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ReservedActualMeetCertificate D π i C V (min a 1) →
    ∀ᵐ z ∂π, z.2 < z.1 → ∀ p ∈ ({z.1,z.2} : Set Level),
      componentClassValue D p z.2 6 = withProtectedAppends D p z.2
        (fun A => reservedReplacementWith D z.2 (min a 1) A false) +
        withProtectedAppends D p z.2 (fun A => reservedReplacementWith D z.2 (min a 1) A true)

theorem reservedRawOverflowV2_of_budget (split : LocalSplitStatement)
    (budget : RawOverflowNormBudgetStatement) :
    ReservedGroupsClassSevenRawOverflowV2Statement := by
  intro β C G V P hβ hC hG hV hP
  obtain ⟨A, k, hA, hk, hPrice⟩ :=
    replacement_price_of_budget budget β C G V P hβ hC hG hV hP
  refine ⟨A, k, hA, hk, ?_⟩
  intro D K tag i π a hD hd ha cert
  exact ⟨reservedSignedClass_eq_of_localSplit hd cert (split D K tag i π a C G V hd ha cert),
    hPrice D K tag i π a hD hd ha cert⟩

end SKUpper.ReservedClassSeven
