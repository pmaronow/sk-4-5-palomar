module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.ActiveRowCorners
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.TaylorThirdOccurrenceV2
public import SKUpper.Assemblies.III.ActiveRowRawJet
import SKUpper.Marked.ScheduledRecords
import SKUpper.Marked.ComparisonJetMass
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
open FourPapersCommon MeasureTheory Set Filter ProbabilityTheory QuantitativePaper
open scoped Topology BigOperators

namespace SKUpper

private theorem abs_four_product_le (a b c d : ℝ) :
    |a * b * c * d| ≤ (|a| ^ 4 + |b| ^ 4 + |c| ^ 4 + |d| ^ 4) / 4 := by
  rw [show a * b * c * d = (a * b) * (c * d) by ring, abs_mul]
  have h := sq_nonneg (|a * b| - |c * d|)
  have hpow (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  simp only [hpow]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_abs (a * b), sq_abs (c * d)]

private theorem quartic_integral_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ℝ) (δ : Fin 4 → X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ᵐ x ∂μ, |F x| ≤ B) (hδ : ∀ a, Integrable (fun x => |δ a x| ^ 4) μ) :
    |∫ x, F x * ∏ a, δ a x ∂μ| ≤ (B / 4) * ∑ a, ∫ x, |δ a x| ^ 4 ∂μ := by
  have hpoint : ∀ᵐ x ∂μ, |F x * ∏ a, δ a x| ≤ (B / 4) * ∑ a, |δ a x| ^ 4 := by
    filter_upwards [hF] with x hx
    have hp := abs_four_product_le (δ 0 x) (δ 1 x) (δ 2 x) (δ 3 x)
    rw [abs_mul, Fin.prod_univ_four, Fin.sum_univ_four]
    simpa only [mul_div_assoc, div_mul_eq_mul_div] using mul_le_mul hx hp (abs_nonneg _) hB
  calc
    _ ≤ ∫ x, |F x * ∏ a, δ a x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (B / 4) * ∑ a, |δ a x| ^ 4 ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        ((integrable_finsetSum _ (fun a _ => hδ a)).const_mul _) hpoint
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun a _ => hδ a)]

theorem taylorFourthIndependentOccurrenceIntegralV2 {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (factor : Fin 4 → I) (δ : (a : Fin 4) → X (factor a) → ℝ)
    (F : ((i : I) → X i) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ᵐ x ∂Measure.pi μ, |F x| ≤ B)
    (hδ : ∀ a, Integrable (fun x => |δ a x| ^ 4) (μ (factor a))) :
    |∫ x, F x * ∏ a, δ a (x (factor a)) ∂Measure.pi μ| ≤
      (B / 4) * ∑ a, ∫ x, |δ a x| ^ 4 ∂μ (factor a) := by
  have hI (a : Fin 4) : Integrable (fun x => |δ a (x (factor a))| ^ 4) (Measure.pi μ) :=
    integrable_comp_eval (hδ a)
  have hi (a : Fin 4) : (∫ x, |δ a (x (factor a))| ^ 4 ∂Measure.pi μ) =
      ∫ x, |δ a x| ^ 4 ∂μ (factor a) := integral_comp_eval (hδ a).aestronglyMeasurable
  simpa only [hi] using quartic_integral_le (Measure.pi μ) F
    (fun a x => δ a (x (factor a))) B hB hF hI

private theorem record_test_integrable {D : Trial} {l : ℕ} (G : OriginalTree l)
    (μ : Measure (TaylorSourceRecord D G)) [IsFiniteMeasure μ] (P : SourceTest D l) :
    Integrable (fun y => P (fun i => spinAt (G.labels i) y.2)) μ := by
  let f : TaylorSourceRecord D G → Fin l → SourceSpin D :=
    fun y i => spinAt (G.labels i) y.2
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  exact (Integrable.of_finite : Integrable P (μ.map f)).comp_measurable hf

theorem taylorFourthRestDefectsV2
    (raw : RawPositiveComparisonV2Statement) (normal : RawNormalizationStatement)
    (β : ℝ) (hβ : 1 < β) (l : ℕ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial →
        ∀ (H : HistoryTree l) (ζ : SourceParameters) (i j : Fin 4 → Fin l),
          (∀ a, i a ≠ j a) →
          let q := fun a => pairMeet H.original (i a, j a)
          (∀ a, q a ∈ freeSupport D ∧ q a ≠ 1) →
          ∀ (F : SourceTest D l) (B : ℝ), (∀ σ, |F σ| ≤ B) →
          let δ := fun a (σ : Fin l → SourceSpin D) => sourceDefect D (q a) (σ (i a)) (σ (j a))
          |originalTestValue D ζ H.original (fun σ => F σ * ∏ a, δ a σ)| ≤
            C * B * ∑ a, (momentPower D (q a) .overlap 4 + (D.N : ℝ)⁻¹ ^ 4) := by
  obtain ⟨C, hC, transport⟩ := sourcePositive_restMoment 4 (by decide) raw β hβ l hl
  refine ⟨C / 4, by positivity, ?_⟩
  intro D K trial hD domain H ζ i j hij q hq F B hF δ
  let G := H.original
  let μ := rawLaw (twoProbeRow D ζ) G.level G.tree
  let σ (y : TaylorSourceRecord D G) (i : Fin l) : SourceSpin D := spinAt (G.labels i) y.2
  let Q (a : Fin 4) (y : TaylorSourceRecord D G) := |δ a (σ y)| ^ 4
  let _ : IsProbabilityMeasure μ := (normal D K trial domain.2.1 domain.2.2 ζ).2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hI (a : Fin 4) : Integrable (Q a) μ :=
    record_test_integrable G μ (fun s => |δ a s| ^ 4)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF (fun _ _ => false))
  change |∫ y, F (σ y) * ∏ a, δ a (σ y) ∂μ| ≤ _
  calc
    _ ≤ (B / 4) * ∑ a, ∫ y, Q a y ∂μ :=
      quartic_integral_le μ (fun y => F (σ y)) (fun a y => δ a (σ y)) B hB
        (Eventually.of_forall fun y => hF (σ y)) hI
    _ ≤ (B / 4) * ∑ a, C * (momentPower D (q a) .overlap 4 + (D.N : ℝ)⁻¹ ^ 4) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      exact transport D K trial hD domain H ζ 0 (i a) (j a) (hij a) (hq a).1 (hq a).2
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem source_mean_measurable (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D)).measurable

private theorem extended_mean_measurable (D : Trial) : Measurable (extendedMean D) := by
  classical
  let A := clockAnchors D
  have hA : IsClosed A :=
    (((freeMeasure D).isClosed_support.isCompact).image continuous_subtype_val).isClosed.union
      ((finite_singleton (1 : ℝ)).insert 0).isClosed
  have ha : Measurable (anchorMean D) := by
    unfold anchorMean
    exact Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const
      (Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
        ((source_mean_measurable D).comp continuous_projIcc.measurable))
  let l (q : Level) := sSup (A ∩ Iic (q : ℝ))
  let r (q : Level) := sInf (A ∩ Ici (q : ℝ))
  have hl : Monotone l := by
    intro a b hab
    have hbound : BddAbove (A ∩ Iic (b : ℝ)) := ⟨b, fun _ hx => hx.2⟩
    have hnonempty : (A ∩ Iic (a : ℝ)).Nonempty :=
      ⟨0, by simp [A, clockAnchors], a.property.1⟩
    apply csSup_le_csSup hbound hnonempty
    exact fun x hx => ⟨hx.1, hx.2.trans hab⟩
  have hr : Monotone r := by
    intro a b hab
    change (a : ℝ) ≤ (b : ℝ) at hab
    have hbound : BddBelow (A ∩ Ici (a : ℝ)) := ⟨a, fun _ hx => hx.2⟩
    have hnonempty : (A ∩ Ici (b : ℝ)).Nonempty :=
      ⟨1, by simp [A, clockAnchors], b.property.2⟩
    apply csInf_le_csInf hbound hnonempty
    exact fun x hx => ⟨hx.1, hab.trans hx.2⟩
  have hm : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  exact Measurable.ite (hm hA.measurableSet) (ha.comp hm)
    ((ha.comp hl.measurable).add
      (((hm.sub hl.measurable).div (hr.measurable.sub hl.measurable)).mul
        ((ha.comp hr.measurable).sub (ha.comp hl.measurable))))

private theorem two_probe_clock_measurable (D : Trial) (ζ : SourceParameters) (i : Fin ((D.N-1)+2)) :
    Measurable ((twoProbeRow D ζ).clock i) := by
  have h : Measurable (fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ)) :=
    measurable_subtype_coe.const_mul _
  by_cases hi : i.val < D.N - 1
  · simpa only [twoProbeRow, hi, ite_true, add_zero] using h
  · simp only [twoProbeRow, hi, ite_false]
    exact h.add ((extended_mean_measurable D).const_mul
      ((1 - (if i.val = D.N-1 then (ζ 0 : ℝ) else (ζ 1 : ℝ))) * incidentVariance D))

private theorem scheduled_test_measurable {I : Type} [MeasurableSpace I]
    (D : Trial) (ζ : SourceParameters) {depth : ℕ} (T : FiniteTerminalGenealogy depth)
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun i => q i j))
    (test : I × Marked.RawSample ((D.N - 1) + 2) T → ℝ) (ht : Measurable test) :
    Measurable (fun i => ∫ y, test (i, y) ∂rawLaw (twoProbeRow D ζ) (q i) T) := by
  let R := twoProbeRow D ζ
  have hroot : SigmaFinite (rowRoot R) := by
    unfold rowRoot
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  obtain ⟨k, hk, ek⟩ := Marked.scheduledContinuation R (two_probe_clock_measurable D ζ) q hq T
  let next := k.comap (fun z : I × Couplings ((D.N - 1) + 2) => (z.1, z.2, 0)) (by fun_prop)
  let κ := Kernel.const I (rowRoot R) ⊗ₖ next
  have eq (i : I) : κ i = rawLaw R (q i) T := by
    dsimp only [κ]
    rw [Kernel.compProd_apply_eq_compProd_sectR, measure_compProd_eq_bind_record,
      Kernel.const_apply, rawLaw]
    congr 1
    funext g
    rw [Kernel.sectR_apply, show next (i, g) = k (i, g, 0) from rfl, ek]
  simpa only [eq] using (ht.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private def uncenteredProtectedTest (D : Trial) (q : Level) (σ τ : SourceSpin D) :=
  clip (endpointWidth D.N) (sourceRestOverlap D σ τ - expectedSelfOverlap D q)

private def uncenteredActiveRow (D : Trial) (tag : MarkedTest) (z : Level × Level) (x y : ℝ) : ℝ :=
  match tag with
  | .oneOriginal => activeRowValue D .oneOriginal z.1 z.2 x y
  | .protectedPair =>
    let μ := rawLaw (twoProbeRow D (sourceFace x y)) (protectedSchedule z.1 z.2) protectedTree
    let spins (s : Marked.RawSample ((D.N - 1) + 2) protectedTree) :=
      FiniteTerminalGenealogy.spins protectedTree s.2
    let P := fun s => sourceProbeFeature D 0 (spins s).1.1 * sourceProbeFeature D 0 (spins s).1.2
    let Q := fun s => uncenteredProtectedTest D z.2 (spins s).2.1 (spins s).2.2
    (∫ s, P s * Q s ∂μ) - (∫ s, P s ∂μ) * (∫ s, Q s ∂μ)

set_option maxHeartbeats 1200000 in
private theorem uncentered_activeRow_measurable (D : Trial) (tag : MarkedTest) (x y : ℝ) :
    Measurable (fun z => uncenteredActiveRow D tag z x y) := by
  cases tag with
  | oneOriginal =>
    let q : Level × Level → ℕ → Level := fun z => singleForkSchedule z.1
    have hq (j : ℕ) : Measurable (fun z => q z j) := by
      obtain rfl | rfl | j := j
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_const
    let Z := (Level × Level) × Marked.RawSample ((D.N - 1) + 2) singleForkTree
    let σ (s : Z) := FiniteTerminalGenealogy.spins singleForkTree s.2.2
    have hs : Measurable σ := (FiniteTerminalGenealogy.measurable_spins
      (E := VectorBrownianSample ((D.N - 1) + 2)) (S := SourceSpin D) singleForkTree).comp
        (show Measurable (fun s : Z => s.2.2) from measurable_snd.snd)
    let e := sourceProbeFeature D 0
    have he : Measurable e := measurable_of_finite e
    have hqeq (z : Level × Level) : (fun j : ℕ => if j = 0 then (1 : Level)
        else if j = 1 then z.1 else 0) = q z := by
      funext j
      obtain rfl | rfl | j := j <;> rfl
    have h := scheduled_test_measurable D (sourceFace x y) singleForkTree q hq _
      ((he.comp hs.fst).mul (he.comp hs.snd))
    simp only [uncenteredActiveRow, activeRowValue, probeTest, hqeq]
    change Measurable (fun z => ∫ s, e (σ (z, s)).1 * e (σ (z, s)).2
      ∂rawLaw (twoProbeRow D (sourceFace x y)) (q z) singleForkTree)
    exact h
  | protectedPair =>
    let q : Level × Level → ℕ → Level := fun z => protectedSchedule z.1 z.2
    have hq (j : ℕ) : Measurable (fun z => q z j) := by
      obtain rfl | rfl | rfl | j := j
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_snd
      · exact measurable_const
    let Z := (Level × Level) × Marked.RawSample ((D.N - 1) + 2) protectedTree
    let σ (z : Z) := FiniteTerminalGenealogy.spins protectedTree z.2.2
    have hs : Measurable σ := (FiniteTerminalGenealogy.measurable_spins
      (E := VectorBrownianSample ((D.N - 1) + 2)) (S := SourceSpin D) protectedTree).comp
        (show Measurable (fun s : Z => s.2.2) from measurable_snd.snd)
    let e := sourceProbeFeature D 0
    have hp : Measurable (fun z => e (σ z).1.1 * e (σ z).1.2) :=
      ((measurable_of_finite e).comp hs.fst.fst).mul ((measurable_of_finite e).comp hs.fst.snd)
    have hr : Measurable (fun z => sourceRestOverlap D (σ z).2.1 (σ z).2.2) :=
      (measurable_of_finite (Function.uncurry (sourceRestOverlap D))).comp hs.snd
    have ht : Measurable (fun z => uncenteredProtectedTest D z.1.2 (σ z).2.1 (σ z).2.2) :=
      measurable_const.max (measurable_const.min (hr.sub ((source_mean_measurable D).comp measurable_fst.snd)))
    exact (scheduled_test_measurable D _ protectedTree q hq _ (hp.mul ht)).sub
      ((scheduled_test_measurable D _ protectedTree q hq _ hp).mul
        (scheduled_test_measurable D _ protectedTree q hq _ ht))

private theorem uncentered_activeRow_eq (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    (tag : MarkedTest) (z : Level × Level) (x y : ℝ)
    (hz : activeOriginalDomain D tag z.1 z.2) :
    uncenteredActiveRow D tag z x y = activeRowValue D tag z.1 z.2 x y := by
  cases tag with
  | oneOriginal => rfl
  | protectedPair =>
    let ζ := sourceFace x y
    let q := protectedSchedule z.1 z.2
    let G : OriginalTree 4 := ⟨3, protectedTree, q,
      ⟨(Marked.protectedSchedule_antitone_iff _ _).2 hz.2.2, rfl, rfl⟩, protectedLabels⟩
    let μ := rawLaw (twoProbeRow D ζ) q protectedTree
    let e (s : Fin 4 → SourceSpin D) := sourceProbeFeature D 0 (s 0) * sourceProbeFeature D 0 (s 1)
    let f (s : Fin 4 → SourceSpin D) := uncenteredProtectedTest D z.2 (s 2) (s 3)
    let σ (s : TaylorSourceRecord D G) := fun i => spinAt (G.labels i) s.2
    let c := clipMean D z.2
    let _ : IsProbabilityMeasure μ := (normal D K trial domain.2.1 domain.2.2 ζ).2
      G.depth q protectedTree G.schedule.2.1 G.schedule.1 G.schedule.2.2
    have he := record_test_integrable G μ e
    have hf := record_test_integrable G μ f
    have hef := record_test_integrable G μ (fun s => e s * f s)
    change (∫ s, e (σ s) * f (σ s) ∂μ) - (∫ s, e (σ s) ∂μ) * (∫ s, f (σ s) ∂μ) =
      (∫ s, e (σ s) * (f (σ s) - c) ∂μ) - (∫ s, e (σ s) ∂μ) * (∫ s, f (σ s) - c ∂μ)
    simp_rw [mul_sub]
    rw [integral_sub hef (he.mul_const c), integral_sub hf (integrable_const _),
      integral_mul_const, integral_const, probReal_univ, one_smul]
    ring

private theorem aeMeasurable_derivWithin_sections {X : Type} [MeasurableSpace X] (π : Measure X)
    (f : X → ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (fun z => f z t) π)
    (hd : ∀ᵐ z ∂π, DifferentiableWithinAt ℝ (f z) (Icc (0 : ℝ) 1) x) :
    AEStronglyMeasurable (fun z => derivWithin (f z) (Icc (0 : ℝ) 1) x) π := by
  let y : ℝ := if x = 0 then 1 else 0
  have hy : y ∈ Icc (0 : ℝ) 1 := by by_cases he : x = 0 <;> norm_num [y, he]
  have hyx : y ≠ x := by by_cases he : x = 0 <;> simp [y, he, Ne.symm]
  let u (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let t (n : ℕ) := x + (y - x) * u n
  have ht (n : ℕ) : t n ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ u n := by positivity
    have h1 : u n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hm := convex_Icc (0 : ℝ) 1 hx hy (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 (u n))
    change (1 - u n) * x + u n * y ∈ Icc (0 : ℝ) 1 at hm
    rwa [show (1 - u n) * x + u n * y = t n by dsimp [t]; ring] at hm
  have hne (n : ℕ) : t n ≠ x := by
    dsimp [t]
    have hn : (y - x) * u n ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hyx) (by positivity)
    intro h
    exact hn (by linarith)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto t atTop (𝓝[Icc (0 : ℝ) 1 \ {x}] x) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa [t] using (tendsto_const_nhds.add (hu.const_mul (y - x))),
      Eventually.of_forall fun n => ⟨ht n, hne n⟩⟩
  have hs (n : ℕ) : AEStronglyMeasurable (fun z => slope (f z) x (t n)) π := by
    simpa only [slope_def_field, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply] using
      ((hf (t n) (ht n)).sub (hf x hx)).mul_const (t n - x)⁻¹
  let g (n : ℕ) := (hs n).mk (fun z => slope (f z) x (t n))
  have hg (n : ℕ) : StronglyMeasurable (g n) := (hs n).stronglyMeasurable_mk
  refine (StronglyMeasurable.limUnder (l := atTop) hg).aestronglyMeasurable.congr ?_
  filter_upwards [hd, ae_all_iff.2 (fun n => (hs n).ae_eq_mk)] with z hz hgz
  have hz' := (hasDerivWithinAt_iff_tendsto_slope.1 hz.hasDerivWithinAt).comp hlim
  exact (congrArg (limUnder atTop) (funext fun n => (hgz n).symm)).trans hz'.limUnder_eq

private theorem source_axis_jet_derivative (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A) (factors : List (RawTreeTest D))
    (hfactors : ∀ X ∈ factors, 0 < X.arity) (moves : List (Fin 2)) (hmoves : moves.length < 4)
    (ζ : SourceParameters) (color : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) moves factors)
      (sourceJet A (sourceAxis ζ color t) (moves ++ [color]) factors) (Icc 0 1) t := by
  have replace (x : ℝ) : sourceAxis (sourceAxis ζ color t) color x = sourceAxis ζ color x := by
    simp [sourceAxis, Function.update_idem]
  have coe : ((sourceAxis ζ color t) color : ℝ) = t := by
    simp [sourceAxis, sourceParameter, projIcc_of_mem zero_le_one ht]
  simpa only [replace, coe] using
    (jets D K trial domain A hA factors hfactors moves (sourceAxis ζ color t) color hmoves).2.2

private theorem source_face_left (a b x : ℝ) :
    sourceAxis (sourceFace a b) 0 x = sourceFace x b := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem source_face_right (a b y : ℝ) :
    sourceAxis (sourceFace a b) 1 y = sourceFace a y := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem single_fork_schedule_antitone (p : Level) : Antitone (singleForkSchedule p) := by
  apply antitone_nat_of_succ_le
  intro i
  obtain rfl | rfl | i := i
  · exact le_top
  · exact bot_le
  · rfl

private theorem active_row_as_jet {D : Trial} (A : SourceChoices D)
    (prescribed : PrescribedHistoryExistenceStatement) (tag : MarkedTest) (p q : Level)
    (horiginal : activeOriginalDomain D tag p q) :
    ∃ fs gs : List (RawTreeTest D), (∀ X ∈ fs, 0 < X.arity) ∧ (∀ X ∈ gs, 0 < X.arity) ∧
      ∀ x y, activeRowValue D tag p q x y = activeRowRawJet A x y fs gs [] := by
  cases tag with
  | oneOriginal =>
    let G : OriginalTree 2 := ⟨2, singleForkTree, singleForkSchedule p,
      ⟨single_fork_schedule_antitone p, rfl, rfl⟩, singleForkLabels⟩
    obtain ⟨H, hH, _⟩ := prescribed 2 0 G Fin.elim0 (by decide) (fun i => Fin.elim0 i)
    let E : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    refine ⟨[⟨2, H, E⟩], [⟨2, H, fun _ => 0⟩], by simp, by simp, ?_⟩
    intro x y
    have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
        singleForkSchedule p := by
      funext j
      obtain rfl | rfl | j := j <;> rfl
    simp only [activeRowValue, probeTest, hs, activeRowRawJet, sourceJet, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, RawTreeTest.value, hH]
    simp only [originalTestValue,
      integral_zero, sub_zero]
    rfl
  | protectedPair =>
    let G : OriginalTree 4 := ⟨3, protectedTree, protectedSchedule p q,
      ⟨(Marked.protectedSchedule_antitone_iff _ _).2 horiginal.2.2, rfl, rfl⟩, protectedLabels⟩
    obtain ⟨H, hH, _⟩ := prescribed 4 0 G Fin.elim0 (by decide) (fun i => Fin.elim0 i)
    let E : SourceTest D 4 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    let F : SourceTest D 4 := fun σ => rawProtectedTest D q false (σ 2) (σ 3)
    refine ⟨[⟨4, H, fun σ => E σ * F σ⟩], [⟨4, H, E⟩, ⟨4, H, F⟩], by simp, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl <;> exact Nat.succ_pos 3
    · intro x y
      simp only [activeRowRawJet, sourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, RawTreeTest.value, hH]
      rfl

private theorem eqOn_iteratedDerivWithin_of_derivatives {f : ℝ → ℝ} (F : ℕ → ℝ → ℝ) (m : ℕ)
    (h0 : EqOn f (F 0) (Icc (0 : ℝ) 1))
    (hd : ∀ n < m, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (F n) (F (n + 1) t) (Icc 0 1) t) :
    EqOn (iteratedDerivWithin m f (Icc (0 : ℝ) 1)) (F m) (Icc (0 : ℝ) 1) := by
  induction m with
  | zero => simpa only [iteratedDerivWithin_zero] using h0
  | succ m ih =>
    have he := ih (fun n hn => hd n (Nat.lt_succ_of_lt hn))
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he ht)]
    exact (hd m m.lt_succ_self t ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht)

theorem taylorFourthPurePriceDerivativesV2 (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    (tag : MarkedTest) (p q : Level) (horiginal : activeOriginalDomain D tag p q) :
    ∃ (A : SourceChoices D) (fs gs : List (RawTreeTest D)), RealizedSourceChoices D A ∧
      (∀ X ∈ fs, 0 < X.arity) ∧ (∀ X ∈ gs, 0 < X.arity) ∧
      (∀ y, DifferentiableOn ℝ (fun x => activeRowValue D tag p q x y) (Icc 0 1)) ∧
      EqOn (iteratedDerivWithin 4 (activePureRow D tag p q) (Icc 0 1))
        (fun x => activeRowRawJet A x 0 fs gs [0, 0, 0, 0]) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 3 (activeMixedRow D tag p q) (Icc 0 1))
        (fun y => activeRowRawJet A 0 y fs gs [0, 1, 1, 1]) (Icc 0 1) := by
  obtain ⟨A, hA⟩ := appends.2 D K trial domain
  obtain ⟨fs, gs, hfs, hgs, hrow⟩ := active_row_as_jet A appends.1 tag p q horiginal
  let R (moves : List (Fin 2)) (x y : ℝ) := activeRowRawJet A x y fs gs moves
  have hd (moves : List (Fin 2)) (hc : moves.length < 4) (b : ℝ) (c : Fin 2) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt
        (fun x => sourceJet A (sourceAxis (sourceFace b b) c x) moves fs -
          sourceJet A (sourceAxis (sourceFace b b) c x) moves gs)
        (sourceJet A (sourceAxis (sourceFace b b) c t) (moves ++ [c]) fs -
          sourceJet A (sourceAxis (sourceFace b b) c t) (moves ++ [c]) gs) (Icc 0 1) t :=
    (source_axis_jet_derivative jets domain hA fs hfs moves hc _ c ht).sub
      (source_axis_jet_derivative jets domain hA gs hgs moves hc _ c ht)
  have hl (moves : List (Fin 2)) (hc : moves.length < 4) (y : ℝ) {x : ℝ}
      (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (fun t => R moves t y)
        (R (moves ++ [0]) x y) (Icc 0 1) x := by
    simpa only [R, activeRowRawJet, source_face_left] using hd moves hc y 0 hx
  have hr (moves : List (Fin 2)) (hc : moves.length < 4) (x : ℝ) {y : ℝ}
      (hy : y ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (fun t => R moves x t)
        (R (moves ++ [1]) x y) (Icc 0 1) y := by
    simpa only [R, activeRowRawJet, source_face_right] using hd moves hc x 1 hy
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmixed (y : ℝ) : activeMixedRow D tag p q y = R [0] 0 y := by
    unfold activeMixedRow
    rw [show (fun x => activeRowValue D tag p q x y) = (fun x => R [] x y) from funext (fun x => hrow x y)]
    exact (hl [] (by decide) y hzero).derivWithin (uniqueDiffOn_Icc_zero_one 0 hzero)
  refine ⟨A, fs, gs, hA, hfs, hgs, ?_, ?_, ?_⟩
  · intro y x hx
    rw [show (fun t => activeRowValue D tag p q t y) = (fun t => R [] t y) from funext (fun t => hrow t y)]
    exact (hl [] (by decide) y hx).differentiableWithinAt
  · apply eqOn_iteratedDerivWithin_of_derivatives
      (fun n t => R (List.replicate n 0) t 0) 4 (fun x _ => hrow x 0)
    intro n hn x hx
    rw [List.replicate_succ']
    exact hl _ (by simpa using hn) 0 hx
  · apply eqOn_iteratedDerivWithin_of_derivatives
      (fun n t => R (0 :: List.replicate n 1) 0 t) 3 (fun y _ => hmixed y)
    intro n hn y hy
    rw [List.replicate_succ']
    exact hr _ (by simp only [List.length_cons, List.length_replicate]; omega) 0 hy

private theorem aeMeasurable_iteratedDerivWithin_sections {X : Type} [MeasurableSpace X]
    (π : Measure X) (f : X → ℝ → ℝ) (n : ℕ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (fun z => f z t) π)
    (hd : ∀ k < n, ∀ᵐ z ∂π, DifferentiableOn ℝ
      (iteratedDerivWithin k (f z) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun z => iteratedDerivWithin n (f z) (Icc (0 : ℝ) 1) t) π := by
  induction n with
  | zero => simpa only [iteratedDerivWithin_zero] using hf
  | succ n ih =>
    intro t ht
    simp only [iteratedDerivWithin_succ]
    exact aeMeasurable_derivWithin_sections π _ t ht (ih fun k hk => hd k (by omega))
      ((hd n n.lt_succ_self).mono fun _ hz => hz t ht)

private theorem activeRowEndpointSectionsV2 (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {tag : MarkedTest} {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (hπ : TaylorPriceDomain D tag j d π) :
    (∀ᵐ z ∂π, activeOriginalDomain D tag z.1 z.2) ∧
    (∀ t, AEStronglyMeasurable (fun z => activePureRow D tag z.1 z.2 t) π) ∧
    (∀ t, AEStronglyMeasurable (fun z => activeMixedRow D tag z.1 z.2 t) π) := by
  let I := Icc (0 : ℝ) 1
  let H (z : Level × Level) := activeRowValue D tag z.1 z.2
  let J (z : Level × Level) := activePureRow D tag z.1 z.2
  let L (z : Level × Level) := activeMixedRow D tag z.1 z.2
  have orig : ∀ᵐ z ∂π, activeOriginalDomain D tag z.1 z.2 := by
    filter_upwards [hπ.2.1] with z hz
    cases tag with
    | oneOriginal => exact hz.1
    | protectedPair => exact hz
  have mH (x y : ℝ) : AEStronglyMeasurable (fun z => H z x y) π :=
    (uncentered_activeRow_measurable D tag x y).aestronglyMeasurable.congr
      (orig.mono fun z hz => uncentered_activeRow_eq normal domain tag z x y hz)
  have hzero : (0 : ℝ) ∈ I := by norm_num [I]
  have mJ (t : ℝ) : AEStronglyMeasurable (fun z => J z t) π := mH t 0
  have mL (t : ℝ) : AEStronglyMeasurable (fun z => L z t) π := by
    exact aeMeasurable_derivWithin_sections π (fun z x => H z x t) 0 hzero (fun x _ => mH x t) (by
      filter_upwards [orig] with z hz
      obtain ⟨_, _, _, _, _, _, diff, _, _⟩ := taylorFourthPurePriceDerivativesV2 appends jets domain tag z.1 z.2 hz
      exact diff t 0 hzero)
  exact ⟨orig, mJ, mL⟩

theorem pureFourthTaylorPrice_aestronglyMeasurableV2
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (corners : ActiveRowCornersPureTaylorCornerStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {tag : MarkedTest} {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (hπ : TaylorPriceDomain D tag j d π) :
    AEStronglyMeasurable (fun z => pureFourthTaylorPrice D tag z.1 z.2) π := by
  let I := Icc (0 : ℝ) 1
  let J (z : Level × Level) := activePureRow D tag z.1 z.2
  let L (z : Level × Level) := activeMixedRow D tag z.1 z.2
  have hzero : (0 : ℝ) ∈ I := by norm_num [I]
  obtain ⟨orig, mJ, mL⟩ := activeRowEndpointSectionsV2 appends jets normal domain hπ
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc_zero_one
  have jmeas (n : ℕ) (hn : n ≤ 4) :
      AEStronglyMeasurable (fun z => iteratedDerivWithin n (J z) I 0) π := by
    apply aeMeasurable_iteratedDerivWithin_sections π J n (fun t _ => mJ t) _ 0 hzero
    intro k hk
    filter_upwards [orig] with z hz
    exact ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 4) hI).1
      (corners D K trial domain tag z.1 z.2 hz).1).2 k (hk.trans_le hn)
  have lmeas (n : ℕ) (hn : n ≤ 3) :
      AEStronglyMeasurable (fun z => iteratedDerivWithin n (L z) I 0) π := by
    apply aeMeasurable_iteratedDerivWithin_sections π L n (fun t _ => mL t) _ 0 hzero
    intro k hk
    filter_upwards [orig] with z hz
    exact ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 3) hI).1
      (corners D K trial domain tag z.1 z.2 hz).2.1).2 k (hk.trans_le hn)
  let P (z : Level × Level) := activeRowPrefactor D tag *
    (J z 1 - J z 0 - L z 1 -
      (iteratedDerivWithin 2 (J z) I 0 / 2 - iteratedDerivWithin 1 (L z) I 0 +
        (iteratedDerivWithin 3 (J z) I 0 / 6 - iteratedDerivWithin 2 (L z) I 0 / 2)))
  have mP : AEStronglyMeasurable P π := by
    simpa only [P, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using
      ((((mJ 1).sub (mJ 0)).sub (mL 1)).sub
        ((((jmeas 2 (by decide)).mul_const (2 : ℝ)⁻¹).sub (lmeas 1 (by decide))).add
          (((jmeas 3 (by decide)).mul_const (6 : ℝ)⁻¹).sub
            ((lmeas 2 (by decide)).mul_const (2 : ℝ)⁻¹)))).const_mul (activeRowPrefactor D tag)
  refine mP.congr (orig.mono fun z hz => ?_)
  have eq := (corners D K trial domain tag z.1 z.2 hz).2.2.2
  unfold pureFourthTaylorPrice
  dsimp only [P, I, J, L]
  apply congrArg (fun t => activeRowPrefactor D tag * t)
  linarith only [eq]

theorem restoredFourthTaylorPrice_eq_corner_sub_endpointsV2 (corners : ActiveRowCornersStatement)
    (β : ℝ) (hβ : 1 < β) {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hD : D.β = β) (domain : sourceTestDomain D K trial)
    (tag : MarkedTest) (p q : Level) (horiginal : activeOriginalDomain D tag p q) :
    let I := Icc (0 : ℝ) 1
    let J := activePureRow D tag p q
    let L := activeMixedRow D tag p q
    restoredFourthTaylorPrice D tag p q = activeRowPrefactor D tag *
      (iteratedDerivWithin 2 J I 0 / 2 - derivWithin L I 0 +
        (iteratedDerivWithin 3 J I 0 / 6 - iteratedDerivWithin 2 L I 0 / 2)) -
      (activeQuadratic D tag p q 1 + activeCubic D tag p q 1 false) := by
  intro I J L
  obtain ⟨_, hmix, hquad, hcubic⟩ := corners.2.1 D K trial domain tag p q horiginal
  obtain ⟨_, _, restore⟩ := corners.2.2.2.1 β hβ
  obtain ⟨_, _, _, hQ, hW, _, _⟩ := restore D K trial hD domain tag p q horiginal
  rw [← hmix] at hquad
  unfold restoredFourthTaylorPrice
  unfold quadraticRestoration at hQ ⊢
  dsimp only [I, J, L] at *
  linear_combination -hquad - hcubic - hQ - hW

theorem taylorAddressRankIntegral_leV2 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (f : Level → ℝ) (hf : Measurable f) (hpos : ∀ q, 0 ≤ f q) (hint : Integrable f (freeMeasure D)) :
    (∫ a, f (choiceAddress D T a).2 ∂addressRankMeasure D T) ≤
      (∑ i, vertexCharge D T i * f (T.level i)) +
        (v + 1 : ℝ) * ∫ q, f q ∂freeMeasure D := by
  let g : Fin (v+1) × Level → ℝ := fun a => f a.2
  let ν := freeMeasure D
  let edge (i : Fin (v+1)) := Ioo (T.level (T.parent i)) (T.level i)
  let vertex (i : Fin (v+1)) : Measure (Fin (v+1) × Level) :=
    ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i, T.level i)
  let line (i : Fin (v+1)) := (ν.restrict (edge i)).map (fun q => (i,q))
  have hg : Measurable g := hf.comp measurable_snd
  have hpush (i : Fin (v+1)) : Measurable (fun q : Level => (i, q)) :=
    measurable_const.prodMk measurable_id
  have hd (i : Fin (v+1)) : Integrable g (vertex i) := by
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi (i : Fin (v+1)) : Integrable g (line i) :=
    (integrable_map_measure hg.aestronglyMeasurable (hpush i).aemeasurable).2 hint.restrict
  have key : (∫ a, g (choiceAddress D T a) ∂addressRankMeasure D T) =
      (∫ a, g a ∂addressMeasure D T) := by
    rw [← addressRankMeasure_map D T, integral_map (measurable_choiceAddress D T).aemeasurable
      hg.aestronglyMeasurable]
  have sum_eq : (∫ a, g a ∂addressMeasure D T) = ∑ i, ∫ a, g a ∂(vertex i + line i) :=
    integral_finsetSum_measure (s := Finset.univ) (μ := fun i => vertex i + line i)
      (fun i _ => (hd i).add_measure (hi i))
  change (∫ a, g (choiceAddress D T a) ∂addressRankMeasure D T) ≤ _
  rw [key, sum_eq]
  calc
    _ ≤ ∑ i, (vertexCharge D T i * f (T.level i) + ∫ q, f q ∂freeMeasure D) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_add_measure (hd i) (hi i)]
      dsimp only [vertex, line]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (vertexCharge_nonneg D T i),
        integral_dirac, smul_eq_mul, integral_map (hpush i).aemeasurable hg.aestronglyMeasurable]
      exact add_le_add le_rfl (setIntegral_le_integral hint (Eventually.of_forall hpos))
    _ = _ := by rw [Finset.sum_add_distrib]; simp [nsmul_eq_mul]

private theorem abs_unit_interval_weighted_integral_le (u w : ℝ → ℝ) {B : ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ B) (hw : ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ 1) :
    |∫ x in (0 : ℝ)..1, w x * u x| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => w x * u x) (a := 0) (b := 1) (C := B) (by
      intro x hx
      have hm : x ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hx
        exact ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul (hw x hm) (hu x hm) (abs_nonneg _) zero_le_one)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

theorem taylorFourthPrices_le_of_derivativesV2 (D : Trial) (tag : MarkedTest) (p q : Level) (B : ℝ)
    (hpref : |activeRowPrefactor D tag| ≤ 1)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 4 (activePureRow D tag p q) (Icc 0 1) t| ≤ B)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 3 (activeMixedRow D tag p q) (Icc 0 1) t| ≤ B)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 (activeQuadratic D tag p q) (Icc 0 1) t| ≤ B)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1,
      |derivWithin (fun x => activeCubic D tag p q x false) (Icc 0 1) t| ≤ B) :
    |pureFourthTaylorPrice D tag p q| + |restoredFourthTaylorPrice D tag p q| ≤ 4 * B := by
  have weight (a : ℝ) (ha : 1 ≤ a) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |(1 - t)^n / a| ≤ 1 := by
    rw [abs_of_nonneg (by positivity [ht.2])]
    exact (div_le_one (zero_lt_one.trans_le ha)).2
      ((pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])).trans ha)
  have hp := abs_unit_interval_weighted_integral_le _ (fun t => (1-t)^3/6) hJ
    (weight 6 (by norm_num) 3)
  have hl := abs_unit_interval_weighted_integral_le _ (fun t => (1-t)^2/2) hL
    (weight 2 (by norm_num) 2)
  have hq := abs_unit_interval_weighted_integral_le _ (fun t => 1-t) hQ (by
    intro t ht
    rw [abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1])
  have hw := abs_unit_interval_weighted_integral_le _ (fun _ => 1) hW (by simp)
  have hF : |pureFourthTaylorPrice D tag p q| ≤ 2 * B := by
    rw [pureFourthTaylorPrice, fourthTaylorTerms, abs_mul]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hpref)
    exact (abs_sub _ _).trans (by linarith)
  have hG : |restoredFourthTaylorPrice D tag p q| ≤ 2 * B := by
    unfold restoredFourthTaylorPrice quadraticRestoration cubicRestoration
    simp only [neg_zero, zero_sub]
    apply (abs_add_le _ _).trans
    simp only [abs_neg, one_mul] at hw ⊢
    linarith
  linarith

def TaylorRestoredEndpointSectionsV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (j : ℕ) (d : ℝ) (π : Measure (Level × Level)),
      TaylorPriceDomain D tag j d π →
        AEStronglyMeasurable (fun z => activeQuadratic D tag z.1 z.2 1 +
          activeCubic D tag z.1 z.2 1 false) π

theorem taylorRestoredEndpointSections_of_quadratic_and_cubicV2
    (cubic : TaylorThirdEndpointSectionsV2Statement)
    (quadratic : ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
      sourceTestDomain D K trial → ∀ (tag : MarkedTest) (j : ℕ) (d : ℝ) (π : Measure (Level × Level)),
        TaylorPriceDomain D tag j d π →
          AEStronglyMeasurable (fun z => activeQuadratic D tag z.1 z.2 1) π) :
    TaylorRestoredEndpointSectionsV2Statement := by
  intro D K trial domain tag j d π hπ
  exact (quadratic D K trial domain tag j d π hπ).add
    (activeCubic_aestronglyMeasurable_of_endpointSectionsV2 (cubic D K trial domain tag j d π hπ false))

theorem restoredFourthTaylorPrice_aestronglyMeasurable_of_endpointsV2
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (corners : ActiveRowCornersStatement) (endpoints : TaylorRestoredEndpointSectionsV2Statement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {tag : MarkedTest} {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (hπ : TaylorPriceDomain D tag j d π) :
    AEStronglyMeasurable (fun z => restoredFourthTaylorPrice D tag z.1 z.2) π := by
  obtain ⟨orig, mJ, mL⟩ := activeRowEndpointSectionsV2 appends jets normal domain hπ
  have mPure := pureFourthTaylorPrice_aestronglyMeasurableV2 appends jets normal corners.1 domain hπ
  have m := ((((mJ 1).sub (mJ 0)).sub (mL 1)).const_mul (activeRowPrefactor D tag)).sub mPure
  have m' := m.sub (endpoints D K trial domain tag j d π hπ)
  refine m'.congr (orig.mono fun z hz => ?_)
  have pure := (corners.1 D K trial domain tag z.1 z.2 hz).2.2.2
  have rest := restoredFourthTaylorPrice_eq_corner_sub_endpointsV2 corners D.β domain.1 rfl
    domain tag z.1 z.2 hz
  simp only [Pi.sub_apply, pureFourthTaylorPrice] at ⊢
  simp only [iteratedDerivWithin_one] at pure
  linear_combination (activeRowPrefactor D tag) * pure - rest

def TaylorFourthDerivativeOccurrencesV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
      sourceTestDomain D K trial → ∀ (tag : MarkedTest) (p q : Level),
        activeOriginalDomain D tag p q →
        let I := Icc (0 : ℝ) 1
        let m := fun r => momentPower D r .overlap 4
        let B := C * taylorProtectedRate D tag *
          (m p + m q + ((∫ r, m r ∂freeMeasure D) + (D.N : ℝ)⁻¹ ^ 4))
        (∀ t ∈ I, |iteratedDerivWithin 4 (activePureRow D tag p q) I t| ≤ B) ∧
        (∀ t ∈ I, |iteratedDerivWithin 3 (activeMixedRow D tag p q) I t| ≤ B) ∧
        (∀ t ∈ I, |iteratedDerivWithin 2 (activeQuadratic D tag p q) I t| ≤ B) ∧
        (∀ t ∈ I, |derivWithin (fun x => activeCubic D tag p q x false) I t| ≤ B)

theorem taylorFourthOccurrenceEnvelope_of_derivativesV2
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (corners : ActiveRowCornersStatement) (endpoints : TaylorRestoredEndpointSectionsV2Statement)
    (derivatives : TaylorFourthDerivativeOccurrencesV2Statement) :
    TaylorFourthOccurrenceEnvelopeStatement := by
  intro β hβ
  obtain ⟨C, hC, bounds⟩ := derivatives β hβ
  refine ⟨4 * C, by positivity, ?_⟩
  intro D K trial hβD domain tag j d π hπ F G freeCharge
  have orig : ∀ᵐ z ∂π, activeOriginalDomain D tag z.1 z.2 :=
    hπ.2.1.mono fun _ h => by cases tag <;> first | exact h.1 | exact h
  refine ⟨pureFourthTaylorPrice_aestronglyMeasurableV2 appends jets normal corners.1 domain hπ,
    restoredFourthTaylorPrice_aestronglyMeasurable_of_endpointsV2 appends jets normal corners endpoints
      domain hπ, ?_⟩
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have pref : |activeRowPrefactor D tag| ≤ 1 := by
    cases tag
    · norm_num [activeRowPrefactor]
    · change |((D.N : ℝ) - 1) / (D.N : ℝ)| ≤ 1
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN1) (by positivity))]
      exact (div_le_one (Nat.cast_pos.mpr D.positiveSize)).2 (by linarith)
  filter_upwards [orig] with z hz
  obtain ⟨J,L,Q,W⟩ := bounds D K trial hβD domain tag z.1 z.2 hz
  convert taylorFourthPrices_le_of_derivativesV2 D tag z.1 z.2 _ pref J L Q W using 1
  ring

end SKUpper
