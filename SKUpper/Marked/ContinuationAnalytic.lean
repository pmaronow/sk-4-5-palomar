module
public import SKUpper.Marked.Continuation
public import QuantitativeFollowup.ParisiFreeMeasure

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SKUpper

open QuantitativePaper

theorem measurable_edgeField {m : ℕ} (R : CascadeRow m)
    (hclock : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : Level × (Fin m → ℝ) × VectorBrownianSample m × Level =>
      edgeField R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply Measurable.of_eval
  intro i
  have hBrownian : Measurable (Function.uncurry Paper.canonicalBrownian) :=
    measurable_uncurry_of_continuous_of_measurable
      Paper.continuous_canonicalBrownian Paper.measurable_canonicalBrownian
  unfold edgeField
  exact ((measurable_pi_apply i).comp measurable_snd.fst).add
    (hBrownian.comp
      ((((hclock i).comp measurable_snd.snd.snd).sub ((hclock i).comp measurable_fst)).real_toNNReal.prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd.fst)))

abbrev RowEdgeParameters (m : ℕ) := Couplings m × Level × Level × (Fin m → ℝ)

def rowEdgeDensity {m : ℕ} (R : CascadeRow m)
    (z : RowEdgeParameters m) (w : VectorBrownianSample m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (if z.2.1 = z.2.2.1 then 0 else
    (R.μ : Measure Level).real (Iio z.2.2.1) *
      rowPotential R z.1 z.2.2.1 (edgeField R z.2.1 z.2.2.2 w z.2.2.1) -
    Paper.parisiCDF R.μ z.2.1 * rowPotential R z.1 z.2.1 z.2.2.2 -
    ∫ r in Ioo z.2.1 z.2.2.1, rowPotential R z.1 r (edgeField R z.2.1 z.2.2.2 w r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s))

set_option maxHeartbeats 1400000 in
theorem measurable_rowEdgeDensity {m : ℕ} (R : CascadeRow m)
    (hclock : ∀ i, Measurable (R.clock i))
    (hU : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
      rowPotential R z.1 z.2.1 z.2.2)) :
    Measurable (Function.uncurry (rowEdgeDensity R)) := by
  let X := Couplings m × Level × Level × (Fin m → ℝ)
  let W := VectorBrownianSample m
  let f : (X × W) × Level → ℝ := fun z =>
    rowPotential R z.1.1.1 z.2
      (edgeField R z.1.1.2.1 z.1.1.2.2.2 z.1.2 z.2)
  have hpar : Measurable (fun z : (X × W) × Level =>
      (z.1.1.2.1,z.1.1.2.2.2,z.1.2,z.2)) := by
    dsimp only [X, W]
    fun_prop
  have hf : Measurable f :=
    hU.comp (measurable_fst.fst.fst.prodMk (measurable_snd.prodMk
      ((measurable_edgeField R hclock).comp hpar)))
  let s : Set ((X × W) × Level) := {z | z.1.1.2.1 < z.2 ∧ z.2 < z.1.1.2.2.1}
  have hs : MeasurableSet s :=
    (measurableSet_lt (α := Level) measurable_fst.fst.snd.fst measurable_snd).inter
    (measurableSet_lt (α := Level) measurable_snd measurable_fst.fst.snd.snd.fst)
  have hint : Measurable (fun z : X × W =>
      ∫ r in Ioo z.1.2.1 z.1.2.2.1, f (z,r) ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
    have hIntegral := (hf.indicator hs).stronglyMeasurable.integral_prod_right'
      (ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s)
    convert hIntegral.measurable using 1
    funext z
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  have hleft : Measurable (fun b : Level => (R.μ : Measure Level).real (Iio b)) := by
    apply Monotone.measurable
    intro a b hab
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio hab))
  have hmass : Measurable (fun a : Level => Paper.parisiCDF R.μ a) :=
    (Paper.parisiCDF_monotone R.μ).measurable.comp measurable_subtype_coe
  have hUstart : Measurable (fun z : X × W => rowPotential R z.1.1 z.1.2.1 z.1.2.2.2) :=
    hU.comp (show Measurable (fun z : X × W => (z.1.1,z.1.2.1,z.1.2.2.2)) by
      dsimp only [X, W]
      fun_prop)
  have hUend : Measurable (fun z : X × W => f (z,z.1.2.2.1)) :=
    hf.comp (measurable_id.prodMk measurable_fst.snd.snd.fst)
  apply (Real.measurable_exp.comp ?_).ennreal_ofReal
  change Measurable (fun z : X × W => if z.1.2.1 = z.1.2.2.1 then (0 : ℝ) else _)
  apply Measurable.ite (measurableSet_eq_fun measurable_fst.snd.fst measurable_fst.snd.snd.fst)
    measurable_const
  exact (((hleft.comp measurable_fst.snd.snd.fst).mul hUend).sub
    ((hmass.comp measurable_fst.snd.fst).mul hUstart)).sub hint

def rowStieltjesKernel {m : ℕ} (R : CascadeRow m) :
    Kernel (RowEdgeParameters m) (VectorBrownianSample m) :=
  (Kernel.const _ (vectorBrownianMeasure m)).withDensity (rowEdgeDensity R)

instance {m : ℕ} (R : CascadeRow m) : IsSFiniteKernel (rowStieltjesKernel R) :=
  Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)

theorem rowStieltjesKernel_apply {m : ℕ} (R : CascadeRow m)
    (hclock : ∀ i, Measurable (R.clock i))
    (hU : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
      rowPotential R z.1 z.2.1 z.2.2)) (z : RowEdgeParameters m) :
    rowStieltjesKernel R z = freshEdge R z.1 z.2.1 z.2.2.1 z.2.2.2 :=
  Kernel.withDensity_apply _ (measurable_rowEdgeDensity R hclock hU) z

theorem measurable_freshEdge_of_potential {m : ℕ} (R : CascadeRow m)
    (hclock : ∀ i, Measurable (R.clock i))
    (hU : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
      rowPotential R z.1 z.2.1 z.2.2)) :
    Measurable (fun z : RowEdgeParameters m => freshEdge R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  simpa only [← rowStieltjesKernel_apply R hclock hU] using Kernel.measurable (rowStieltjesKernel R)

def rowScheduleKernel {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (d : ℕ) :
    Kernel (RowEntrance m) (VectorBrownianSample m) :=
  (rowStieltjesKernel R).comap (fun z => (z.1,q (d+1),q d,z.2)) (by fun_prop)

instance {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (d : ℕ) :
    IsSFiniteKernel (rowScheduleKernel R q d) := by
  unfold rowScheduleKernel
  infer_instance

theorem rowScheduleKernel_apply {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hclock : ∀ i, Measurable (R.clock i))
    (hU : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
      rowPotential R z.1 z.2.1 z.2.2)) (d : ℕ) (z : RowEntrance m) :
    rowScheduleKernel R q d z = freshEdge R z.1 (q (d+1)) (q d) z.2 := by
  rw [rowScheduleKernel, Kernel.comap_apply, rowStieltjesKernel_apply R hclock hU]

theorem rowScheduleKernel_markov {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hclock : ∀ i, Measurable (R.clock i))
    (hU : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
      rowPotential R z.1 z.2.1 z.2.2))
    (hn : ∀ g a b x, a ≤ b → IsProbabilityMeasure (freshEdge R g a b x))
    (hq : Antitone q) (d : ℕ) :
    IsMarkovKernel (rowScheduleKernel R q d) :=
  ⟨fun z => by
    rw [rowScheduleKernel_apply R q hclock hU]
    exact hn z.1 _ _ z.2 (hq (Nat.le_succ d))⟩

def FreshEdgeNormalizationStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ g a b x, a < b → IsProbabilityMeasure (freshEdge R g a b x)

theorem freshEdge_normalization_closed (h : FreshEdgeNormalizationStatement)
    {m : ℕ} {R : CascadeRow m} (hR : AdmissibleRow R) :
    ∀ g a b x, a ≤ b → IsProbabilityMeasure (freshEdge R g a b x) := by
  intro g a b x hab
  rcases hab.lt_or_eq with hab | rfl
  · exact h m R hR g a b x hab
  · rw [freshEdge_self]
    infer_instance

theorem rowKernel_of_rowLimit_and_edgeNormalization (hlimit : RowLimitStatement)
    (hedge : FreshEdgeNormalizationStatement) : RowKernelStatement := by
  intro m R hR
  have hp := hlimit.1 m R hR
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hR.2.2.2 i).2.1.measurable
  have hU := hp.2.1
  have hn := freshEdge_normalization_closed hedge hR
  let hpRoot := rowRoot_probability R hp.2.2.1
  have he (q : ℕ → Level) (j : ℕ) (T : FourPapersCommon.FiniteTerminalGenealogy j)
      (z : RowEntrance m) :
      rowRecordKernel R q (rowScheduleKernel R q) T z = treeContinuation R z.1 q T z.2 :=
    rowRecordKernel_eq_treeContinuation_of_sfinite R q (rowScheduleKernel R q)
      (fun _ => inferInstance) (rowScheduleKernel_apply R q hc hU) T z
  refine ⟨hpRoot, ?_, ?_, ?_, hn, measurable_freshEdge_of_potential R hc hU,
    rootNormalizer_pos R hp.2.2.1, ?_⟩
  · have h : Measurable (fun z : RowEntrance m => rowGibbsKernel R z) :=
      Kernel.measurable (rowGibbsKernel R)
    simpa only [rowGibbsKernel_apply] using h
  · intro g x
    infer_instance
  · intro j q T
    refine ⟨?_, ?_⟩
    · have h : Measurable (fun z : RowEntrance m => rowRecordKernel R q (rowScheduleKernel R q) T z) :=
        Kernel.measurable (rowRecordKernel R q (rowScheduleKernel R q) T)
      simpa only [he q j T] using h
    · intro _ hq g x
      let := rowRecordKernel_markov R q (rowScheduleKernel R q)
        (rowScheduleKernel_markov R q hc hU hn hq) T
      rw [← he q j T (g,x)]
      infer_instance
  · intro j q T _ hq _
    let hmarkov := rowScheduleKernel_markov R q hc hU hn hq
    let := rowRecordKernel_markov R q (rowScheduleKernel R q) hmarkov T
    have : IsMarkovKernel (rowRootRecordKernel R q (rowScheduleKernel R q) T) := by
      unfold rowRootRecordKernel
      infer_instance
    rw [rawLaw_eq_compProd R q (rowScheduleKernel R q) hmarkov
      (rowScheduleKernel_apply R q hc hU)]
    infer_instance

theorem rawNormalization_of_rowKernel (hlimit : RowLimitStatement) (hrow : RowKernelStatement) :
    RawNormalizationStatement := by
  intro D K tag hN hD ζ
  have hR := (hlimit.2 D K tag hN hD).1 ζ
  exact (hrow _ (twoProbeRow D ζ) hR).2.2.2.2.2.2

end SKUpper
