module
public import SKUpper.Statements.III.CompensatedSourceParts
import Mathlib.MeasureTheory.Integral.Pi
import FourPapersCommon.BrownianClockRescaling
import FourPapersCommon.WienerExponential

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

private theorem anchors_bounds (D : Trial) : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
  rintro x (⟨q, _, rfl⟩ | hx)
  · exact q.property
  · simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num

private theorem anchors_closed (D : Trial) : IsClosed (clockAnchors D) := by
  apply IsClosed.union _ (show IsClosed ({0, 1} : Set ℝ) from Set.Finite.isClosed (by simp))
  exact ((isCompact_univ.of_isClosed_subset (freeMeasure D).isClosed_support
    (subset_univ _)).image continuous_subtype_val).isClosed

private theorem measurable_extendedMean (D : Trial) : Measurable (extendedMean D) := by
  let A := clockAnchors D
  have h0 : (0 : ℝ) ∈ A := Or.inr (by simp)
  have h1 : (1 : ℝ) ∈ A := Or.inr (by simp)
  have hb : ∀ x ∈ A, x ∈ Icc (0 : ℝ) 1 := fun _ h => anchors_bounds D h
  have hl : Monotone (fun q : Level => sSup (A ∩ Iic (q : ℝ))) := by
    intro a b hab
    exact csSup_le_csSup ⟨1, fun _ hx => (hb _ hx.1).2⟩
      ⟨0, h0, a.property.1⟩ (fun _ hx => ⟨hx.1, hx.2.trans hab⟩)
  have hr : Monotone (fun q : Level => sInf (A ∩ Ici (q : ℝ))) := by
    intro a b hab
    exact csInf_le_csInf ⟨0, fun _ hx => (hb _ hx.1).1⟩
      ⟨1, h1, b.property.2⟩ (fun _ hx => ⟨hx.1, (show (a : ℝ) ≤ (b : ℝ) from hab).trans hx.2⟩)
  have hA : MeasurableSet A := (anchors_closed D).measurableSet
  have ha : Measurable (anchorMean D) := by
    unfold anchorMean
    have hm : Continuous (expectedSelfOverlap D) :=
      QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _
    exact measurable_const.ite (measurableSet_singleton 1)
      (measurable_const.ite (measurableSet_singleton 0) (hm.comp continuous_projIcc).measurable)
  have hv : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  unfold extendedMean
  apply Measurable.ite (hA.preimage hv) (ha.comp hv)
  exact (ha.comp hl.measurable).add
    (((hv.sub hl.measurable).div (hr.measurable.sub hl.measurable)).mul
      ((ha.comp hr.measurable).sub (ha.comp hl.measurable)))

private theorem measurable_twoProbeClock (D : Trial) (ζ : SourceParameters)
    (i : Fin ((D.N-1)+2)) : Measurable ((twoProbeRow D ζ).clock i) := by
  unfold twoProbeRow
  dsimp only
  by_cases hi : i.val < D.N-1
  · simp only [ite_eq_left hi]
    exact (measurable_subtype_coe.const_mul _).add measurable_const
  · simp only [ite_eq_right hi]
    exact (measurable_subtype_coe.const_mul _).add
      ((measurable_extendedMean D).const_mul _)

private theorem measurable_brownian :
    Measurable (Function.uncurry Paper.canonicalBrownian) :=
  measurable_uncurry_of_continuous_of_measurable
    Paper.continuous_canonicalBrownian Paper.measurable_canonicalBrownian

private theorem measurable_edgeField {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i))
    {X : Type} [MeasurableSpace X] {a b : X → Level} {x : X → Fin m → ℝ}
    {w : X → VectorBrownianSample m}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun p => edgeField R (a p) (x p) (w p) (b p)) := by
  apply Measurable.of_eval
  intro i
  have ht := continuous_real_toNNReal.measurable.comp ((hR i).comp hb |>.sub ((hR i).comp ha))
  exact ((measurable_pi_apply i).comp hx).add
    (measurable_brownian.comp (ht.prodMk ((measurable_pi_apply i).comp hw)))

private theorem measurable_rowEnergy {m : ℕ} (R : CascadeRow m)
    {X : Type} [MeasurableSpace X] {g : X → Couplings m} {x : X → Fin m → ℝ}
    {σ : X → Configuration m}
    (hg : Measurable g) (hx : Measurable x) (hσ : Measurable σ) :
    Measurable (fun p => rowEnergy R (g p) (x p) (σ p)) := by
  have hs : ∀ i, Measurable (fun p => Paper.spinSign (σ p i)) :=
    fun i => (Measurable.of_discrete : Measurable Paper.spinSign).comp
      ((measurable_pi_apply i).comp hσ)
  unfold rowEnergy
  exact (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hx).mul (hs i)).add
    (Finset.measurable_sum _ fun e _ =>
      ((((measurable_pi_apply e).comp hg).const_mul _).add_const _).mul (hs e.val.1)
        |>.mul (hs e.val.2))

private abbrev PotentialInput (m : ℕ) := Couplings m × Level × (Fin m → ℝ)

private theorem measurable_gridPotential {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (n j : ℕ) :
    Measurable (fun p : PotentialInput m => gridPotential R p.1 p.2.1 n j p.2.2) := by
  induction j with
  | zero =>
    simp only [gridPotential]
    exact (Finset.measurable_sum _ fun σ _ =>
      (measurable_rowEnergy R measurable_fst measurable_snd.snd measurable_const).exp).log
  | succ j ih =>
    let grid := fun (i : ℕ) (p : PotentialInput m) =>
      projIcc 0 1 (by norm_num) (1-(1-(p.2.1:ℝ))*(i:ℝ)/(n:ℝ))
    have hg (i : ℕ) : Measurable (grid i) := by
      unfold grid
      apply continuous_projIcc.measurable.comp
      exact (measurable_const.sub
        (((measurable_const.sub (measurable_subtype_coe.comp measurable_snd.fst)).mul_const _).div_const _))
    let mass := fun p => Paper.parisiCDF R.μ (grid (j+1) p : ℝ)
    have hm : Measurable mass := (Paper.parisiCDF_measurable R.μ).comp
      (measurable_subtype_coe.comp (hg (j+1)))
    let u := fun z : PotentialInput m × VectorBrownianSample m =>
      gridPotential R z.1.1 z.1.2.1 n j
        (edgeField R (grid (j+1) z.1) z.1.2.2 z.2 (grid j z.1))
    have hu : Measurable u := ih.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_edgeField hR ((hg _).comp measurable_fst)
        ((hg _).comp measurable_fst) measurable_fst.snd.snd measurable_snd)))
    have hui := (hu.stronglyMeasurable.integral_prod_right'
      (ν := vectorBrownianMeasure m)).measurable
    have hex := ((hm.comp measurable_fst).mul hu).exp
    have hei := (hex.stronglyMeasurable.integral_prod_right'
      (ν := vectorBrownianMeasure m)).measurable
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const) hui (hei.log.div hm)

private theorem measurable_rowPotential {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) :
    Measurable (fun p : PotentialInput m => rowPotential R p.1 p.2.1 p.2.2) :=
  (StronglyMeasurable.limUnder (l := atTop) (fun n : ℕ =>
    (measurable_gridPotential hR (2^n) (2^n)).stronglyMeasurable)).measurable

private theorem measurable_rowPotential_apply {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) {X : Type} [MeasurableSpace X]
    {g : X → Couplings m} {a : X → Level} {x : X → Fin m → ℝ}
    (hg : Measurable g) (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun z => rowPotential R (g z) (a z) (x z)) := by
  let f : X → PotentialInput m := fun z => (g z,a z,x z)
  have hf : Measurable f := hg.prodMk (ha.prodMk hx)
  change Measurable ((fun p : PotentialInput m => rowPotential R p.1 p.2.1 p.2.2) ∘ f)
  exact (measurable_rowPotential hR).comp hf

private theorem measurable_rowPotential_at {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (a : Level) (x : Fin m → ℝ) :
    Measurable (fun g : Couplings m => rowPotential R g a x) :=
  measurable_rowPotential_apply hR (measurable_id : Measurable (id : Couplings m → Couplings m))
    (measurable_const (a := a)) (measurable_const (a := x))

private abbrev Records (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T

private theorem measurable_spinAt {m j : ℕ} (T : FiniteTerminalGenealogy j)
    (a : SpinAddress T) :
    Measurable (spinAt (E := VectorBrownianSample m) (S := Configuration m) a) := by
  induction T with
  | leaf => exact measurable_id
  | advance _ ih => exact (ih a).comp measurable_snd
  | fork _ _ ihS ihU =>
    cases a with
    | inl a => exact (ihS a).comp measurable_fst
    | inr a => exact (ihU a).comp measurable_snd

private theorem measurable_fieldAlong {m j : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (a : SpinAddress T) :
    Measurable (fun z : (Fin m → ℝ) × Records m T × Level =>
      fieldAlong R q T a z.1 z.2.1 z.2.2) := by
  induction T with
  | leaf => exact measurable_fst
  | fork S U ihS ihU =>
    cases a with
    | inl a => exact (ihS a).comp (measurable_fst.prodMk
        (measurable_snd.fst.fst.prodMk measurable_snd.snd))
    | inr a => exact (ihU a).comp (measurable_fst.prodMk
        (measurable_snd.fst.snd.prodMk measurable_snd.snd))
  | @advance j T ih =>
    simp only [fieldAlong]
    refine Measurable.ite (measurableSet_le measurable_snd.snd measurable_const) ?_ ?_
    · exact measurable_edgeField hR measurable_const
        (measurable_const.max (measurable_const.min measurable_snd.snd))
        measurable_fst measurable_snd.fst.fst
    · exact (ih a).comp ((measurable_edgeField hR measurable_const measurable_const
        measurable_fst measurable_snd.fst.fst).prodMk
        (measurable_snd.fst.snd.prodMk measurable_snd.snd))

private theorem measurable_sourceAddressField {m k : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (H : HistoryTree k) :
    Measurable (fun p : TreeAddress H.vertices × RowRecord m k H =>
      sourceAddressField R H p.1 p.2) := by
  let f := fun p : Fin (H.vertices+1) × (Level × RowRecord m k H) =>
    sourceAddressField R H (p.1, p.2.1) p.2.2
  have hf : Measurable f := measurable_from_prod_countable_right fun i => by
    by_cases hi : ∃ j : Fin k, onAncestry H.skeleton i (H.skeleton.terminal j)
    · simp only [f, sourceAddressField, dite_eq_left hi]
      exact (measurable_fieldAlong hR H.original.level H.original.tree
        (H.original.labels hi.choose)).comp
        ((measurable_const (a := (0 : Fin m → ℝ))).prodMk
          (measurable_snd.snd.prodMk measurable_fst))
    · simp [f, sourceAddressField, hi, measurable_const]
  exact hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

private instance addressMeasure_finite (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    IsFiniteMeasure (addressMeasure D T) := by
  unfold addressMeasure
  let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  let _ (i : Fin (v+1)) :
      IsFiniteMeasure (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

set_option maxHeartbeats 700000 in
private theorem measurable_sourceLogDensity (D : Trial) (ζ : SourceParameters)
    {k : ℕ} (H : HistoryTree k) : Measurable (sourceLogDensity D ζ H) := by
  let R := twoProbeRow D ζ
  have hR := measurable_twoProbeClock D ζ
  have hsum : Measurable (fun z : RowRecord ((D.N-1)+2) k H => ∑ i : Fin k, rowEnergy R z.1
      (fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 1)
      (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2)) := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_rowEnergy R measurable_fst
      ((measurable_fieldAlong hR _ _ _).comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_const)))
      ((measurable_spinAt H.original.tree _).comp measurable_snd)
  have hpotential : Measurable (fun p : TreeAddress H.vertices × RowRecord ((D.N-1)+2) k H =>
      rowPotential R p.2.1 p.1.2 (sourceAddressField R H p.1 p.2)) :=
    (measurable_rowPotential hR).comp (measurable_snd.fst.prodMk
      (measurable_fst.snd.prodMk (measurable_sourceAddressField hR H)))
  exact (hsum.sub (hpotential.stronglyMeasurable.integral_prod_left'
    (μ := addressMeasure D H.skeleton)).measurable).sub_const _

private theorem anchorMean_monotoneOn (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
  have ht : oldTime D < 1 := by
    unfold oldTime
    linarith
  have hm : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D)
      D.s D.positiveBeta.ne' ht
  have hb (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _
  intro x hx y hy hxy
  by_cases hx1 : x = 1
  · have hy1 : y = 1 := le_antisymm hy.2 (hx1 ▸ hxy)
    rw [hx1, hy1]
  by_cases hy1 : y = 1
  · rw [anchorMean, anchorMean, ite_eq_right hx1, ite_eq_left hy1]
    split
    · exact zero_le_one
    · exact (hb _).2
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := le_antisymm (hy0 ▸ hxy) hx.1
    rw [hx0, hy0]
  rw [anchorMean, anchorMean, ite_eq_right hx1, ite_eq_right hy1, ite_eq_right hy0]
  split
  · exact (hb _).1
  · exact hm (monotone_projIcc (by norm_num) hxy)

private theorem extendedMean_monotone (D : Trial) (hρ : 0 < D.ρ) :
    Monotone (extendedMean D) := by
  let A := clockAnchors D
  let l := fun q : Level => sSup (A ∩ Iic (q : ℝ))
  let r := fun q : Level => sInf (A ∩ Ici (q : ℝ))
  let f := anchorMean D
  have hA := anchors_closed D
  have h0 : (0 : ℝ) ∈ A := Or.inr (by simp)
  have h1 : (1 : ℝ) ∈ A := Or.inr (by simp)
  have hb := anchors_bounds D
  have hf {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≤ y) : f x ≤ f y :=
    anchorMean_monotoneOn D hρ (hb hx) (hb hy) hxy
  have lTop (q : Level) : BddAbove (A ∩ Iic (q : ℝ)) := ⟨q, fun _ h => h.2⟩
  have rBot (q : Level) : BddBelow (A ∩ Ici (q : ℝ)) := ⟨q, fun _ h => h.2⟩
  have lMem (q : Level) : l q ∈ A ∩ Iic (q : ℝ) :=
    (hA.inter isClosed_Iic).csSup_mem ⟨0, h0, q.property.1⟩ (lTop q)
  have rMem (q : Level) : r q ∈ A ∩ Ici (q : ℝ) :=
    (hA.inter isClosed_Ici).csInf_mem ⟨1, h1, q.property.2⟩ (rBot q)
  have lMax (q : Level) {x : ℝ} (hx : x ∈ A) (h : x ≤ q) : x ≤ l q :=
    le_csSup (lTop q) ⟨hx, h⟩
  have rMin (q : Level) {x : ℝ} (hx : x ∈ A) (h : (q : ℝ) ≤ x) : r q ≤ x :=
    csInf_le (rBot q) ⟨hx, h⟩
  have he (q : Level) : extendedMean D q =
      f (l q) + ((q:ℝ) - l q) / (r q - l q) * (f (r q) - f (l q)) := by
    by_cases hq : (q:ℝ) ∈ A
    · have hl : l q = q := le_antisymm (lMem q).2 (lMax q hq le_rfl)
      have hr : r q = q := le_antisymm (rMin q hq le_rfl) (rMem q).2
      simp [extendedMean, f, show (q:ℝ) ∈ clockAnchors D from hq, hl, hr]
    · exact ite_eq_right hq
  have sandwich (q : Level) : f (l q) ≤ extendedMean D q ∧ extendedMean D q ≤ f (r q) := by
    have hl : l q ≤ q := (lMem q).2
    have hr : (q : ℝ) ≤ r q := (rMem q).2
    have hd := sub_nonneg.mpr (hl.trans hr)
    have hdf := sub_nonneg.mpr (hf (lMem q).1 (rMem q).1 (hl.trans hr))
    have hp : 0 ≤ ((q:ℝ)-l q)/(r q-l q) := div_nonneg (sub_nonneg.mpr hl) hd
    have hp1 : ((q:ℝ)-l q)/(r q-l q) ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hr _) hd
    rw [he]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp hdf),
      by linarith [mul_le_mul_of_nonneg_right hp1 hdf]⟩
  intro a b hab
  change (a : ℝ) ≤ (b : ℝ) at hab
  by_cases h : r a ≤ l b
  · exact (sandwich a).2.trans ((hf (rMem a).1 (lMem b).1 h).trans (sandwich b).1)
  · have ha : l b ≤ a := by
      by_contra! ha
      exact h (rMin a (lMem b).1 ha.le)
    have hb' : (b : ℝ) ≤ r a := by
      by_contra! hb'
      exact h (lMax b (rMem a).1 hb'.le)
    have hl : l a = l b :=
      le_antisymm (lMax b (lMem a).1 ((lMem a).2.trans hab)) (lMax a (lMem b).1 ha)
    have hr : r a = r b :=
      le_antisymm (rMin a (rMem b).1 (hab.trans (rMem b).2)) (rMin b (rMem a).1 hb')
    have hgap : l b ≤ r b := (lMem b).2.trans (rMem b).2
    rw [he, he, hl, hr]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hab _) (sub_nonneg.mpr hgap))
      (sub_nonneg.mpr (hf (lMem b).1 (rMem b).1 hgap))) _

private theorem twoProbeClock_monotone (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ)
    (i : Fin ((D.N-1)+2)) : Monotone ((twoProbeRow D ζ).clock i) := by
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hv : 0 ≤ incidentVariance D := by
    unfold incidentVariance oldTime
    have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
    positivity [D.timeRange.2, sub_nonneg.mpr D.timeRange.2, sub_nonneg.mpr hN]
  intro a b hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  unfold twoProbeRow
  dsimp only
  split
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hab' hs) _
  · apply add_le_add (mul_le_mul_of_nonneg_left hab' hs)
    apply mul_le_mul_of_nonneg_left (extendedMean_monotone D hρ hab)
    apply mul_nonneg _ hv
    split
    · exact sub_nonneg.mpr (ζ 0).property.2
    · exact sub_nonneg.mpr (ζ 1).property.2

private theorem sourceTestDomain_pos {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hs := h.2.2.2.2
  cases tag with
  | ordinary => exact hs.2.1
  | hard =>
    obtain ⟨μ, hμ⟩ := hs.2.2
    exact hμ.2.2.1
  | middle =>
    obtain ⟨μ, hμ⟩ := hs.2.2.2
    exact hμ.2.1

set_option maxHeartbeats 900000 in
private theorem brownian_exp_sum {m : ℕ} (t : Fin m → ℝ≥0) (c : Fin m → ℝ) :
    let F := fun w : VectorBrownianSample m =>
      Real.exp (∑ i, c i * Paper.canonicalBrownian (t i) (w i))
    Integrable F (vectorBrownianMeasure m) ∧
      (∫ w, F w ∂vectorBrownianMeasure m) = Real.exp (∑ i, (t i : ℝ) * c i ^ 2 / 2) := by
  let X := fun i w => Paper.canonicalBrownian (t i) w
  let f := fun i w => Real.exp (c i * X i w)
  have hX (i : Fin m) : HasLaw (X i) (gaussianReal 0 (t i)) Paper.canonicalBrownianMeasure :=
    Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval (t i)
  have he (w : VectorBrownianSample m) :
      Real.exp (∑ i, c i * Paper.canonicalBrownian (t i) (w i)) = ∏ i, f i (w i) := by
    simp only [f, X, Real.exp_sum]
  dsimp only
  simp_rw [he]
  change Integrable _ (Measure.pi _) ∧ (∫ w, _ ∂Measure.pi _) = _
  constructor
  · apply Integrable.fintype_prod
    intro i
    change Integrable ((fun v : ℝ => Real.exp (c i * v)) ∘ X i) _
    exact (hX i).integrable_comp (integrable_exp_mul_gaussianReal (c i))
  · rw [integral_fintype_prod_eq_prod, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [mgf, f, zero_mul, zero_add] using mgf_gaussianReal (hX i) (c i)

private theorem rowEnergy_exp_edge {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (σ : Configuration m) (p : ℝ) :
    let F := fun w => Real.exp (p * rowEnergy R g (edgeField R a x w b) σ)
    Integrable F (vectorBrownianMeasure m) ∧
      (∫ w, F w ∂vectorBrownianMeasure m) =
        Real.exp (p * rowEnergy R g x σ +
          (∑ i, ((R.clock i b - R.clock i a).toNNReal : ℝ) * p ^ 2 / 2)) := by
  let t := fun i => (R.clock i b - R.clock i a).toNNReal
  let c := fun i => p * Paper.spinSign (σ i)
  have hE (w : VectorBrownianSample m) :
      p * rowEnergy R g (edgeField R a x w b) σ =
        p * rowEnergy R g x σ + ∑ i, c i * Paper.canonicalBrownian (t i) (w i) := by
    simp only [rowEnergy, edgeField, add_mul, Finset.sum_add_distrib, mul_add, t, c,
      Finset.mul_sum]
    have h (i : Fin m) :
        p * (Paper.canonicalBrownian (R.clock i b - R.clock i a).toNNReal (w i) *
            Paper.spinSign (σ i)) =
          p * Paper.spinSign (σ i) *
            Paper.canonicalBrownian (R.clock i b - R.clock i a).toNNReal (w i) := by ring
    simp_rw [h]
    abel
  rcases brownian_exp_sum t c with ⟨hi, hI⟩
  dsimp only
  simp_rw [hE, Real.exp_add]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hI]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp [c, t, mul_pow, Paper.spinSign_sq]

private def rowGrid (a : Level) (n j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1 - (1-(a:ℝ))*(j:ℝ)/(n:ℝ))

private theorem rowGrid_zero (a : Level) (n : ℕ) : rowGrid a n 0 = 1 := by
  simp [rowGrid]

private theorem rowGrid_antitone (a : Level) (n : ℕ) : Antitone (rowGrid a n) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij)
      (sub_nonneg.mpr a.property.2)) (Nat.cast_nonneg n)) _

private def rowPartition {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) : ℝ :=
  ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)

private theorem rowPartition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) : 0 < rowPartition R g x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem rowGrid_exp_bound {m : ℕ} (R : CascadeRow m)
    (hRm : ∀ i, Monotone (R.clock i)) (hR : ∀ i, Measurable (R.clock i))
    (hμ : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (g : Couplings m) (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    (∀ σ, rowEnergy R g x σ ≤ gridPotential R g a n j x) ∧
    Real.exp (gridPotential R g a n j x) ≤
      Real.exp (∑ i, (R.clock i 1 - R.clock i (rowGrid a n j)) / 2) *
        rowPartition R g x := by
  induction j generalizing x with
  | zero =>
    rw [gridPotential, rowGrid_zero]
    simp only [sub_self, zero_div, Finset.sum_const_zero, Real.exp_zero, one_mul]
    change (∀ σ, rowEnergy R g x σ ≤ Real.log (rowPartition R g x)) ∧
      Real.exp (Real.log (rowPartition R g x)) ≤ rowPartition R g x
    rw [Real.exp_log (rowPartition_pos R g x)]
    refine ⟨fun σ => ?_, le_rfl⟩
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (rowPartition_pos R g x)]
    exact Finset.single_le_sum (f := fun σ => Real.exp (rowEnergy R g x σ))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)
  | succ j ih =>
    let l := rowGrid a n (j+1)
    let r := rowGrid a n j
    let mass := Paper.parisiCDF R.μ l
    let y := fun w => edgeField R l x w r
    let u := fun w => gridPotential R g a n j (y w)
    let V := fun q : Level => ∑ i, (R.clock i 1 - R.clock i q) / 2
    let Δ := ∑ i, (R.clock i r - R.clock i l) / 2
    let P := vectorBrownianMeasure m
    have hlr : l ≤ r := rowGrid_antitone a n (Nat.le_succ _)
    have hm : 0 < mass := hμ l
    have hm1 : mass ≤ 1 := Paper.parisiCDF_le_one R.μ l
    have hΔ : ∀ i, 0 ≤ R.clock i r - R.clock i l := fun i => sub_nonneg.mpr (hRm i hlr)
    have hV : V r + Δ = V l := by
      dsimp [V, Δ]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hu : Measurable u := (measurable_gridPotential hR n j).comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_edgeField hR measurable_const measurable_const measurable_const measurable_id)))
    have hiZ : Integrable (fun w => rowPartition R g (y w)) P :=
      integrable_finsetSum _ (fun σ _ =>
        by simpa only [one_mul] using (rowEnergy_exp_edge R g l r x σ 1).1)
    have hiexp : Integrable (fun w => Real.exp (u w)) P :=
      (hiZ.const_mul _).mono' hu.exp.aestronglyMeasurable
        (.of_forall fun w => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (ih (y w)).2)
    have hiexpm : Integrable (fun w => Real.exp (mass * u w)) P := by
      apply ((integrable_const (1 : ℝ)).add hiexp).mono' (hu.const_mul mass).exp.aestronglyMeasurable
      apply Eventually.of_forall
      intro w
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      by_cases hw : 0 ≤ u w
      · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left hw hm1)).trans (le_add_of_nonneg_left zero_le_one)
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_ge hw))).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hpos (p : ℝ) (hp : Integrable (fun w => Real.exp (p * u w)) P) :
        0 < ∫ w, Real.exp (p * u w) ∂P := by
      rw [integral_pos_iff_support_of_nonneg (fun w => (Real.exp_pos _).le) hp]
      simp [Function.support]
    have hI : 0 < ∫ w, Real.exp (u w) ∂P := by
      simpa only [one_mul] using hpos 1 (by simpa only [one_mul] using hiexp)
    have hIm : 0 < ∫ w, Real.exp (mass * u w) ∂P := hpos mass hiexpm
    have hstep : gridPotential R g a n (j+1) x =
        Real.log (∫ w, Real.exp (mass * u w) ∂P) / mass := by
      rw [gridPotential]
      exact ite_eq_right hm.ne'
    have hJ := (Real.concaveOn_rpow hm.le hm1).le_map_integral
      (Real.continuous_rpow_const hm.le).continuousOn isClosed_Ici
      (.of_forall fun w => (Real.exp_pos _).le)
      hiexp (by simpa only [Function.comp_def, Real.exp_mul, mul_comm mass] using hiexpm)
    have hJ' : ∫ w, Real.exp (mass * u w) ∂P ≤
        Real.exp (mass * Real.log (∫ w, Real.exp (u w) ∂P)) := by
      calc
        _ = ∫ w, (Real.exp (u w)) ^ mass ∂P := by simp only [Real.exp_mul, mul_comm mass]
        _ ≤ (∫ w, Real.exp (u w) ∂P) ^ mass := hJ
        _ = _ := by rw [← Real.exp_log hI, ← Real.exp_mul, mul_comm mass, Real.log_exp]
    have hupper : Real.exp (gridPotential R g a n (j+1) x) ≤
        ∫ w, Real.exp (u w) ∂P := by
      rw [hstep, ← Real.exp_log hI, Real.exp_le_exp, div_le_iff₀ hm]
      have hh := Real.log_le_log hIm hJ'
      rwa [Real.log_exp, ← Real.exp_log hI, Real.log_exp, mul_comm mass] at hh
    constructor
    · intro σ
      have hh := integral_mono (rowEnergy_exp_edge R g l r x σ mass).1 hiexpm
        (fun w => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((ih (y w)).1 σ) hm.le))
      rw [(rowEnergy_exp_edge R g l r x σ mass).2] at hh
      have hh' := Real.log_le_log (Real.exp_pos _) hh
      rw [Real.log_exp] at hh'
      rw [hstep, le_div_iff₀ hm, mul_comm _ mass]
      exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by positivity))).trans hh'
    · have hb := integral_mono hiexp (hiZ.const_mul (Real.exp (V r))) (fun w => (ih (y w)).2)
      rw [integral_const_mul] at hb
      have hZ : (∫ w, rowPartition R g (y w) ∂P) = Real.exp Δ * rowPartition R g x := by
        unfold rowPartition
        rw [integral_finsetSum _ (fun σ _ => by
          simpa only [one_mul] using (rowEnergy_exp_edge R g l r x σ 1).1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hnn (i : Fin m) :
            ((R.clock i r - R.clock i l).toNNReal : ℝ) = R.clock i r - R.clock i l :=
          Real.coe_toNNReal _ (hΔ i)
        simpa only [one_mul, one_pow, mul_one, hnn, Real.exp_add,
          mul_comm (Real.exp Δ), Δ, y] using (rowEnergy_exp_edge R g l r x σ 1).2
      rw [hZ, ← mul_assoc, ← Real.exp_add, hV] at hb
      exact hupper.trans hb

private def rowLimitDefault : ℝ := Classical.choice (inferInstance : Nonempty ℝ)

private def rowVarianceBound {m : ℕ} (R : CascadeRow m) : ℝ :=
  ∑ i, (R.clock i 1 - R.clock i 0) / 2

private theorem rowPotential_bounds {m : ℕ} (R : CascadeRow m)
    (hRm : ∀ i, Monotone (R.clock i)) (hR : ∀ i, Measurable (R.clock i))
    (hμ : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    (∀ σ, min (rowEnergy R g x σ) rowLimitDefault ≤ rowPotential R g a x) ∧
    Real.exp (rowPotential R g a x) ≤
      Real.exp rowLimitDefault + Real.exp (rowVarianceBound R) * rowPartition R g x := by
  let U := fun n : ℕ => gridPotential R g a (2^n) (2^n) x
  by_cases h : ∃ u, Tendsto U atTop (𝓝 u)
  · obtain ⟨u, hu⟩ := h
    have he : rowPotential R g a x = u := hu.limUnder_eq
    rw [he]
    constructor
    · intro σ
      exact ge_of_tendsto' hu fun n => (min_le_left _ _).trans
        ((rowGrid_exp_bound R hRm hR hμ g a (2^n) (2^n) x).1 σ)
    · have hv : ∀ n : ℕ, ∑ i, (R.clock i 1 - R.clock i (rowGrid a (2^n) (2^n))) / 2
          ≤ rowVarianceBound R := by
        intro n
        apply Finset.sum_le_sum
        intro i _
        exact div_le_div_of_nonneg_right (sub_le_sub_left
          (hRm i ((rowGrid a (2^n) (2^n)).property.1 : (0 : Level) ≤ _)) _) (by norm_num)
      apply le_of_tendsto' ((Real.continuous_exp.tendsto u).comp hu)
      intro n
      exact ((rowGrid_exp_bound R hRm hR hμ g a (2^n) (2^n) x).2.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hv n)) (rowPartition_pos R g x).le)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  · change (∀ σ, _ ≤ limUnder atTop U) ∧ Real.exp (limUnder atTop U) ≤ _
    rw [limUnder_of_not_tendsto h]
    exact ⟨fun _ => min_le_right _ _, le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (rowPartition_pos R g x).le)⟩

private theorem cdf_pos (D : Trial) (q : Level) : 0 < cdf D q :=
  D.floorRange.1.trans_le (scalarFloor_cdf_lower D.profile.property q.property.1)

private theorem exp_abs_linear_couplings {m : ℕ} (c : Edge m → ℝ) :
    Integrable (fun g : Couplings m => Real.exp (∑ e, c e * |g e|)) (couplingLaw m) := by
  simp_rw [Real.exp_sum]
  unfold couplingLaw Paper.skCouplingLaw
  apply Integrable.fintype_prod (f := fun e x => Real.exp (c e * |x|))
  intro e
  apply ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (c e)).add
    (integrable_exp_mul_gaussianReal (-c e))).mono' (by fun_prop)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos (le_of_not_ge hx), mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private def couplingEnvelopeForRow {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ :=
  ∑ e, (Real.sqrt (R.bondVar e) * |g e| + |R.bondShift e|)

private theorem abs_rowEnergy_le {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) :
    |rowEnergy R g x σ| ≤ (∑ i, |x i|) + couplingEnvelopeForRow R g := by
  unfold rowEnergy couplingEnvelopeForRow
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul, Paper.abs_spinSign, mul_one, le_refl]
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e _
    simp only [abs_mul, Paper.abs_spinSign, mul_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem couplingEnvelope_nonneg {m : ℕ} (R : CascadeRow m) (g : Couplings m) :
    0 ≤ couplingEnvelopeForRow R g := by
  unfold couplingEnvelopeForRow
  exact Finset.sum_nonneg fun _ _ =>
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (abs_nonneg _)

private theorem couplingEnvelope_exp_integrable {m : ℕ} (R : CascadeRow m) (c : ℝ) :
    Integrable (fun g => Real.exp (c * couplingEnvelopeForRow R g)) (couplingLaw m) := by
  have he (g : Couplings m) :
      Real.exp (c * couplingEnvelopeForRow R g) =
        Real.exp (c * (∑ e : Edge m, |R.bondShift e|)) *
          Real.exp (∑ e : Edge m, (c * Real.sqrt (R.bondVar e)) * |g e|) := by
    unfold couplingEnvelopeForRow
    simp only [Finset.sum_add_distrib, mul_add, Real.exp_add, Finset.mul_sum, mul_assoc]
    rw [mul_comm]
  simp_rw [he]
  exact (exp_abs_linear_couplings (fun e => c * Real.sqrt (R.bondVar e))).const_mul _

private theorem rowPartition_le {m : ℕ} (R : CascadeRow m) (g : Couplings m) :
    rowPartition R g 0 ≤ (Fintype.card (Configuration m) : ℝ) *
      Real.exp (couplingEnvelopeForRow R g) := by
  calc
    _ ≤ ∑ _σ : Configuration m, Real.exp (couplingEnvelopeForRow R g) := by
      apply Finset.sum_le_sum
      intro σ _
      apply Real.exp_le_exp.mpr
      have hE := abs_rowEnergy_le R g 0 σ
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add] at hE
      exact (le_abs_self _).trans hE
    _ = _ := by simp [nsmul_eq_mul]

private def rootPotentialEnvelope {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ :=
  (1 + Real.exp rowLimitDefault) +
    (Real.exp (rowVarianceBound R) * (Fintype.card (Configuration m) : ℝ)) *
      Real.exp (couplingEnvelopeForRow R g)

private theorem rootPotentialEnvelope_integrable {m : ℕ} (R : CascadeRow m) :
    Integrable (rootPotentialEnvelope R) (couplingLaw m) := by
  have h : Integrable (fun g : Couplings m => Real.exp (couplingEnvelopeForRow R g)) (couplingLaw m) :=
    by simpa only [one_mul] using couplingEnvelope_exp_integrable R 1
  exact (integrable_const _).add (h.const_mul _)

private theorem exp_rootPotential_le {m : ℕ} (R : CascadeRow m)
    (hRm : ∀ i, Monotone (R.clock i)) (hR : ∀ i, Measurable (R.clock i))
    (hμ : ∀ q : Level, 0 < Paper.parisiCDF R.μ q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (g : Couplings m) : Real.exp (s * rowPotential R g 0 0) ≤ rootPotentialEnvelope R g := by
  let U := rowPotential R g 0 0
  let B := Real.exp (rowVarianceBound R) * (Fintype.card (Configuration m) : ℝ)
  change Real.exp (s * U) ≤ (1 + Real.exp rowLimitDefault) + B *
    Real.exp (couplingEnvelopeForRow R g)
  rw [add_assoc]
  by_cases h : 0 ≤ U
  · have hnow : Real.exp (s * U) ≤ Real.exp U :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left h hs.2)
    apply hnow.trans ((rowPotential_bounds R hRm hR hμ g 0 0).2.trans _)
    have hp : Real.exp (rowVarianceBound R) * rowPartition R g 0 ≤ B *
        Real.exp (couplingEnvelopeForRow R g) := by
      dsimp only [B]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (rowPartition_le R g) (Real.exp_pos _).le
    exact (add_le_add_right hp _).trans (le_add_of_nonneg_left zero_le_one)
  · have hnow : Real.exp (s * U) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_ge h))
    have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    exact hnow.trans (le_add_of_nonneg_right (add_nonneg (Real.exp_pos _).le
      (mul_nonneg hB (Real.exp_pos _).le)))

private theorem root_exp_integrable_of_clock {m : ℕ} (R : CascadeRow m)
    (hRm : ∀ i, Monotone (R.clock i)) (hR : ∀ i, Measurable (R.clock i))
    (hμ : ∀ q : Level, 0 < Paper.parisiCDF R.μ q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun g : Couplings m => Real.exp (s * rowPotential R g 0 0)) (couplingLaw m) := by
  have hu : Measurable (fun g : Couplings m => rowPotential R g 0 0) :=
    measurable_rowPotential_at hR 0 0
  refine (rootPotentialEnvelope_integrable R).mono' (hu.const_mul s).exp.aestronglyMeasurable
    (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_rootPotential_le R hRm hR hμ hs g

private theorem root_exp_integrable (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ) :
    Integrable (fun g => Real.exp (D.s * rowPotential (twoProbeRow D ζ) g 0 0))
      (couplingLaw ((D.N-1)+2)) :=
  root_exp_integrable_of_clock (twoProbeRow D ζ) (twoProbeClock_monotone D ζ hρ)
    (measurable_twoProbeClock D ζ) (cdf_pos D) (s := D.s)
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩

private theorem rootNormalizer_positive (D : Trial) (ζ : SourceParameters)
    (hρ : 0 < D.ρ) : 0 < rootNormalizer (twoProbeRow D ζ) := by
  change (0 : ℝ) < ∫ g, Real.exp (D.s * rowPotential (twoProbeRow D ζ) g 0 0) ∂_
  rw [integral_pos_iff_support_of_nonneg (fun g => (Real.exp_pos _).le)
    (root_exp_integrable D ζ hρ)]
  simp [Function.support]

private theorem probability_normalized_density {X : Type} [MeasurableSpace X]
    {μ : Measure X} {F : X → ℝ} (hF : Integrable F μ) (hn : ∀ x, 0 ≤ F x)
    (hpos : 0 < ∫ x, F x ∂μ) :
    IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (F x / ∫ y, F y ∂μ))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hF.div_const _)
      (.of_forall fun x => div_nonneg (hn x) hpos.le),
    integral_div, div_self hpos.ne', ENNReal.ofReal_one]

private theorem rowRoot_probability (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ) :
    IsProbabilityMeasure (rowRoot (twoProbeRow D ζ)) :=
  probability_normalized_density (root_exp_integrable D ζ hρ)
    (fun _ => (Real.exp_pos _).le) (rootNormalizer_positive D ζ hρ)

private theorem rowGibbs_probability {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) : IsProbabilityMeasure (rowGibbs R g x) := by
  have hi : Integrable (fun σ => Real.exp (rowEnergy R g x σ)) Measure.count :=
    Integrable.of_finite
  rw [rowGibbs, ← integral_count]
  exact probability_normalized_density hi (fun σ => (Real.exp_pos _).le)
    (by rw [integral_count]; exact rowPartition_pos R g x)

private def horizonClock (B : ℝ≥0) : C(Level, ℝ≥0) :=
  ⟨fun q => (q : ℝ).toNNReal * B,
    (continuous_real_toNNReal.comp continuous_subtype_val).mul continuous_const⟩

private theorem horizon_sup_bound (B : ℝ≥0) (hB : 0 < B) (w : Paper.BrownianSample)
    {t : ℝ≥0} (ht : t ≤ B) :
    |Paper.canonicalBrownian t w| ≤ ‖clockBrownianPath (horizonClock B) w‖ := by
  let q : Level := ⟨(t : ℝ) / (B : ℝ), div_nonneg t.coe_nonneg B.coe_nonneg,
    (div_le_one (NNReal.coe_pos.mpr hB)).mpr ht⟩
  have hq : horizonClock B q = t := by
    apply NNReal.eq
    change (((t : ℝ) / (B : ℝ)).toNNReal : ℝ) * (B : ℝ) = t
    rw [Real.coe_toNNReal _ (div_nonneg t.coe_nonneg B.coe_nonneg),
      div_mul_cancel₀ _ (NNReal.coe_pos.mpr hB).ne']
  simpa only [Real.norm_eq_abs, clockBrownianPath, ContinuousMap.coe_mk, hq] using
    (clockBrownianPath (horizonClock B) w).norm_coe_le_norm q

private theorem horizon_exp_integrable (B : ℝ≥0) (hB : 0 < B) (c : ℝ) :
    Integrable (fun w => Real.exp (c * ‖clockBrownianPath (horizonClock B) w‖))
      Paper.canonicalBrownianMeasure := by
  let β := Real.sqrt (B : ℝ)
  have hβ : 0 < β := Real.sqrt_pos.2 (NNReal.coe_pos.mpr hB)
  have hb : (β ^ 2).toNNReal = B := by simp [β, Real.sq_sqrt B.coe_nonneg]
  have hp (w : Paper.BrownianSample) :
      rescaledClockBrownianPath β (horizonClock B) w = β • Paper.canonicalBrownianPath w := by
    ext q
    change β * Paper.canonicalBrownian ((q : ℝ).toNNReal * B / (β ^ 2).toNNReal) w =
      β * Paper.canonicalBrownian (q : ℝ).toNNReal w
    rw [hb, mul_div_cancel_right₀ _ hB.ne']
  let f := fun p : C(Level, ℝ) => Real.exp (c * ‖p‖)
  have hf : Measurable f := by fun_prop
  change Integrable (f ∘ clockBrownianPath (horizonClock B) : Paper.BrownianSample → ℝ)
    Paper.canonicalBrownianMeasure
  rw [← integrable_map_measure hf.aestronglyMeasurable
    (measurable_clockBrownianPath (horizonClock B)).aemeasurable,
    clockBrownianPath_rescaling_law β hβ.ne' (horizonClock B),
    integrable_map_measure hf.aestronglyMeasurable
      (measurable_rescaledClockBrownianPath β (horizonClock B)).aemeasurable]
  have he : f ∘ rescaledClockBrownianPath β (horizonClock B) =
      (fun w => Real.exp ((c * β) * ‖Paper.canonicalBrownianPath w‖)) := by
    funext w
    change Real.exp (c * ‖rescaledClockBrownianPath β (horizonClock B) w‖) = _
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ.le, mul_assoc]
  rw [he]
  exact integrable_exp_norm_canonicalBrownianPath (c * β)

private def edgeOscillation {m : ℕ} (B : ℝ≥0) (w : VectorBrownianSample m) : ℝ :=
  ∑ i, ‖clockBrownianPath (horizonClock B) (w i)‖

private theorem edgeOscillation_nonneg {m : ℕ} (B : ℝ≥0) (w : VectorBrownianSample m) :
    0 ≤ edgeOscillation B w := Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem edgeOscillation_exp_integrable (m : ℕ) (B : ℝ≥0) (hB : 0 < B) (c : ℝ) :
    Integrable (fun w : VectorBrownianSample m => Real.exp (c * edgeOscillation B w))
      (vectorBrownianMeasure m) := by
  simp_rw [edgeOscillation, Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (fun _ => horizon_exp_integrable B hB c)

private def treeOscillation (m : ℕ) (B : ℝ≥0) {j : ℕ}
    (T : FiniteTerminalGenealogy j) : Records m T → ℝ :=
  match T with
  | .leaf => fun _ => 0
  | .fork S U => fun z => treeOscillation m B S z.1 + treeOscillation m B U z.2
  | .advance S => fun z => edgeOscillation B z.1 + treeOscillation m B S z.2
termination_by structural T

private theorem treeOscillation_nonneg {m j : ℕ} (B : ℝ≥0) (T : FiniteTerminalGenealogy j)
    (z : Records m T) : 0 ≤ treeOscillation m B T z := by
  induction T with
  | leaf => exact le_rfl
  | fork S U ihS ihU => exact add_nonneg (ihS z.1) (ihU z.2)
  | advance S ih => exact add_nonneg (edgeOscillation_nonneg B z.1) (ih z.2)

private instance finite_referenceContinuation (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (referenceContinuation m T) := by
  induction T with
  | leaf => rw [referenceContinuation]; infer_instance
  | fork S U ihS ihU => rw [referenceContinuation]; infer_instance
  | advance S ih => rw [referenceContinuation]; infer_instance

private theorem treeOscillation_exp_integrable (m : ℕ) (B : ℝ≥0) (hB : 0 < B) (c : ℝ)
    {j : ℕ} (T : FiniteTerminalGenealogy j) :
    Integrable (fun z : Records m T => Real.exp (c * treeOscillation m B T z))
      (referenceContinuation m T) := by
  induction T with
  | leaf =>
    simp only [treeOscillation, mul_zero, Real.exp_zero, referenceContinuation]
    exact integrable_const 1
  | fork S U ihS ihU =>
    simp only [treeOscillation, referenceContinuation, mul_add, Real.exp_add]
    exact ihS.mul_prod ihU
  | advance S ih =>
    simp only [treeOscillation, referenceContinuation, mul_add, Real.exp_add]
    exact (edgeOscillation_exp_integrable m B hB c).mul_prod ih

private def rowHorizon {m : ℕ} (R : CascadeRow m) : ℝ≥0 :=
  (1 + ∑ i, |R.clock i 1 - R.clock i 0|).toNNReal

private theorem rowHorizon_pos {m : ℕ} (R : CascadeRow m) : 0 < rowHorizon R := by
  apply Real.toNNReal_pos.mpr
  positivity

private theorem edgeField_abs_bound {m : ℕ} {R : CascadeRow m}
    (hRm : ∀ i, Monotone (R.clock i)) (a b : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) :
    (∑ i, |edgeField R a x w b i|) ≤ (∑ i, |x i|) + edgeOscillation (rowHorizon R) w := by
  rw [edgeOscillation, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi : R.clock i b - R.clock i a ≤ |R.clock i 1 - R.clock i 0| := by
    have h0 := hRm i (show (0 : Level) ≤ a from a.property.1)
    have h1 := hRm i (show b ≤ (1 : Level) from b.property.2)
    exact (sub_le_sub h1 h0).trans (le_abs_self _)
  have ht : (R.clock i b - R.clock i a).toNNReal ≤ rowHorizon R := by
    apply Real.toNNReal_le_toNNReal
    exact hi.trans ((Finset.single_le_sum (f := fun i => |R.clock i 1 - R.clock i 0|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (by linarith))
  exact (abs_add_le _ _).trans (add_le_add_right
    (horizon_sup_bound _ (rowHorizon_pos R) (w i) ht) _)

private theorem fieldAlong_abs_bound {m j : ℕ} {R : CascadeRow m}
    (hRm : ∀ i, Monotone (R.clock i)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (a : SpinAddress T) (x : Fin m → ℝ) (z : Records m T) (r : Level) :
    (∑ i, |fieldAlong R q T a x z r i|) ≤
      (∑ i, |x i|) + treeOscillation m (rowHorizon R) T z := by
  induction T generalizing x with
  | leaf => simp [fieldAlong, treeOscillation]
  | fork S U ihS ihU =>
    simp only [treeOscillation]
    cases a with
    | inl a =>
      exact (ihS a x z.1).trans (by
        linarith [treeOscillation_nonneg (rowHorizon R) U z.2])
    | inr a =>
      exact (ihU a x z.2).trans (by
        linarith [treeOscillation_nonneg (rowHorizon R) S z.1])
  | @advance d S ih =>
    by_cases hr : r ≤ q d
    · simp only [treeOscillation, fieldAlong, ite_eq_left hr, observedSegment]
      exact (edgeField_abs_bound hRm _ _ _ _).trans (by
        linarith [treeOscillation_nonneg (rowHorizon R) S z.2])
    · simp only [treeOscillation, fieldAlong, ite_eq_right hr]
      exact (ih a _ z.2).trans (by
        linarith [edgeField_abs_bound hRm (q (d+1)) (q d) x z.1])

private theorem sourceAddressField_abs_bound {m k : ℕ} {R : CascadeRow m}
    (hRm : ∀ i, Monotone (R.clock i)) (H : HistoryTree k) (a : TreeAddress H.vertices)
    (z : RowRecord m k H) :
    (∑ i, |sourceAddressField R H a z i|) ≤
      treeOscillation m (rowHorizon R) H.original.tree z.2 := by
  unfold sourceAddressField
  split
  · simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add] using
      (fieldAlong_abs_bound hRm H.original.level H.original.tree _ 0 z.2 a.2)
  · simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
    exact treeOscillation_nonneg (rowHorizon R) H.original.tree z.2

set_option maxHeartbeats 1300000 in
private theorem sourceLogDensity_exp_integrable (D : Trial) (ζ : SourceParameters)
    (hρ : 0 < D.ρ) {k : ℕ} (H : HistoryTree k) :
    Integrable (fun z => Real.exp (sourceLogDensity D ζ H z))
      (referenceTreeLaw ((D.N-1)+2) k H) := by
  let m := (D.N-1)+2
  let R := twoProbeRow D ζ
  let ω := addressMeasure D H.skeleton
  let c := (k : ℝ) + ω.real univ
  let C := Real.exp (ω.real univ * |rowLimitDefault| - Real.log (rootNormalizer R))
  let E := fun z : RowRecord m k H =>
    couplingEnvelopeForRow R z.1 + treeOscillation m (rowHorizon R) H.original.tree z.2
  have hR := measurable_twoProbeClock D ζ
  have hRm := twoProbeClock_monotone D ζ hρ
  have hProd := (couplingEnvelope_exp_integrable R c).mul_prod
    (treeOscillation_exp_integrable m (rowHorizon R) (rowHorizon_pos R) c H.original.tree)
  have hi : Integrable (fun z => C * Real.exp (c * E z)) (referenceTreeLaw m k H) := by
    simpa only [E, referenceTreeLaw, mul_add, Real.exp_add] using hProd.const_mul C
  apply hi.mono' (measurable_sourceLogDensity D ζ H).exp.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have hE : 0 ≤ E z := add_nonneg (couplingEnvelope_nonneg R z.1)
    (treeOscillation_nonneg _ _ _)
  have hF (a : TreeAddress H.vertices) :
      -(E z + |rowLimitDefault|) ≤ rowPotential R z.1 a.2 (sourceAddressField R H a z) := by
    let x := sourceAddressField R H a z
    let σ : Configuration m := fun _ => true
    have hx := sourceAddressField_abs_bound hRm H a z
    have he := abs_rowEnergy_le R z.1 x σ
    have hU := (rowPotential_bounds R hRm hR (cdf_pos D) z.1 a.2 x).1 σ
    apply le_trans (le_min _ _) hU
    · dsimp only [E] at *
      linarith [neg_abs_le (rowEnergy R z.1 x σ), abs_nonneg rowLimitDefault]
    · linarith [neg_abs_le rowLimitDefault]
  have hI : -(E z + |rowLimitDefault|) * ω.real univ ≤
      ∫ a, rowPotential R z.1 a.2 (sourceAddressField R H a z) ∂ω := by
    by_cases hz : Integrable (fun a => rowPotential R z.1 a.2 (sourceAddressField R H a z)) ω
    · simpa only [integral_const, smul_eq_mul, mul_comm (ω.real univ)] using
        integral_mono (integrable_const (-(E z + |rowLimitDefault|))) hz hF
    · rw [integral_undef hz]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg hE (abs_nonneg _)))
        ENNReal.toReal_nonneg
  have hT (i : Fin k) :
      rowEnergy R z.1
        (fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 1)
        (spinAt (E := VectorBrownianSample m) (H.original.labels i) z.2) ≤ E z := by
    apply (le_abs_self _).trans ((abs_rowEnergy_le R _ _ _).trans _)
    have hx := fieldAlong_abs_bound hRm H.original.level H.original.tree
      (H.original.labels i) 0 z.2 1
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add] at hx
    simpa only [E, add_comm] using add_le_add_left hx (couplingEnvelopeForRow R z.1)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hT i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (sourceLogDensity D ζ H z) ≤ C * Real.exp (c * E z)
  dsimp only [C]
  rw [← Real.exp_add, Real.exp_le_exp]
  change (∑ i : Fin k, rowEnergy R z.1
      (fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 1)
      (spinAt (E := VectorBrownianSample m) (H.original.labels i) z.2)) -
      (∫ a, rowPotential R z.1 a.2 (sourceAddressField R H a z) ∂ω) -
      Real.log (rootNormalizer R) ≤ _
  calc
    _ ≤ (k : ℝ) * E z + (E z + |rowLimitDefault|) * ω.real univ -
        Real.log (rootNormalizer R) := by linarith only [hs, hI]
    _ = _ := by dsimp only [c]; ring

private def edgeLogWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) -
      Paper.parisiCDF R.μ a * rowPotential R g a x -
      ∫ q in Ioo a b, rowPotential R g q (edgeField R a x w q)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

private abbrev RowEntrance (m : ℕ) := Couplings m × (Fin m → ℝ)

set_option maxHeartbeats 500000 in
private theorem measurable_edgeLogWeight {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (a b : Level) :
    Measurable (fun z : RowEntrance m × VectorBrownianSample m =>
      edgeLogWeight R z.1.1 a b z.1.2 z.2) := by
  unfold edgeLogWeight
  split
  · exact measurable_const
  · have hend : Measurable (fun z : RowEntrance m × VectorBrownianSample m =>
        rowPotential R z.1.1 b (edgeField R a z.1.2 z.2 b)) :=
      measurable_rowPotential_apply hR measurable_fst.fst (measurable_const (a := b))
        (measurable_edgeField hR (measurable_const (a := a)) (measurable_const (a := b))
          measurable_fst.snd measurable_snd)
    have hstart : Measurable (fun z : RowEntrance m × VectorBrownianSample m =>
        rowPotential R z.1.1 a z.1.2) :=
      measurable_rowPotential_apply hR measurable_fst.fst (measurable_const (a := a))
        measurable_fst.snd
    have hq : Measurable (fun z : (RowEntrance m × VectorBrownianSample m) × Level =>
        rowPotential R z.1.1.1 z.2 (edgeField R a z.1.1.2 z.1.2 z.2)) :=
      measurable_rowPotential_apply hR measurable_fst.fst.fst measurable_snd
        (measurable_edgeField hR (measurable_const (a := a))
          measurable_snd measurable_fst.fst.snd measurable_fst.snd)
    have hI := (hq.stronglyMeasurable.integral_prod_right'
      (ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b))).measurable
    exact ((hend.const_mul _).sub (hstart.const_mul _)).sub hI

private theorem pairedDensity_apply {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (f : X × Y → ℝ≥0∞) {S : Set (X × Y)} (hS : MeasurableSet S) (x : X) :
    ((ν.withDensity (fun y => f (x,y))).map (Prod.mk x)) S =
      ∫⁻ y, S.indicator f (x,y) ∂ν := by
  have hx : Measurable (Prod.mk x : Y → X × Y) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hx hS, withDensity_apply _ (hx hS), ← lintegral_indicator (hx hS)]
  rfl

private theorem measurable_pairedDensity {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => (ν.withDensity (fun y => f (x,y))).map (Prod.mk x)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [pairedDensity_apply ν f hS]
  exact (hf.indicator hS).lintegral_prod_right'

private theorem bind_withDensity_pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {u : X → ℝ≥0∞} {f : X × Y → ℝ≥0∞} (hu : Measurable u) (hf : Measurable f) :
    (μ.withDensity u).bind (fun x => (ν.withDensity (fun y => f (x,y))).map (Prod.mk x)) =
      (μ.prod ν).withDensity (fun z => u z.1 * f z) := by
  ext S hS
  have hm := measurable_pairedDensity ν hf
  have hmS : Measurable (fun x => ((ν.withDensity (fun y => f (x,y))).map (Prod.mk x)) S) :=
    (Measure.measurable_coe hS).comp hm
  have hfS : Measurable (S.indicator (fun z : X × Y => u z.1 * f z)) :=
    ((hu.comp measurable_fst).mul hf).indicator hS
  rw [Measure.bind_apply hS hm.aemeasurable, lintegral_withDensity_eq_lintegral_mul μ hu hmS,
    withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_prod _ hfS.aemeasurable]
  refine lintegral_congr fun x => ?_
  change u x * ((ν.withDensity (fun y => f (x,y))).map (Prod.mk x)) S = _
  have hx : Measurable (fun y => S.indicator f (x,y)) :=
    (hf.indicator hS).comp (measurable_const.prodMk measurable_id)
  rw [pairedDensity_apply ν f hS, ← lintegral_const_mul _ hx]
  refine lintegral_congr fun y => ?_
  by_cases h : (x,y) ∈ S <;> simp [h]

private def nativeTreeLogWeight {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) : RowEntrance m → Records m T → ℝ :=
  match T with
  | .leaf => fun z σ => rowEnergy R z.1 z.2 σ - Real.log (rowPartition R z.1 z.2)
  | .fork S U => fun z y => nativeTreeLogWeight R q S z y.1 + nativeTreeLogWeight R q U z y.2
  | @FiniteTerminalGenealogy.advance d S => fun z y =>
      edgeLogWeight R z.1 (q (d+1)) (q d) z.2 y.1 +
        nativeTreeLogWeight R q S (z.1, edgeField R (q (d+1)) z.2 y.1 (q d)) y.2
termination_by structural T

set_option maxHeartbeats 950000 in
private theorem measurable_nativeTreeLogWeight {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) :
    Measurable (fun z : RowEntrance m × Records m T => nativeTreeLogWeight R q T z.1 z.2) := by
  induction T with
  | leaf =>
    exact (measurable_rowEnergy R measurable_fst.fst measurable_fst.snd measurable_snd).sub
      ((Finset.measurable_sum _ fun σ _ =>
        (measurable_rowEnergy R measurable_fst.fst measurable_fst.snd
          (measurable_const (a := σ))).exp).log)
  | fork S U ihS ihU =>
    exact (ihS.comp (measurable_fst.prodMk measurable_snd.fst)).add
      (ihU.comp (measurable_fst.prodMk measurable_snd.snd))
  | @advance d S ih =>
    have he := measurable_edgeField hR (measurable_const (a := q (d+1)))
      (measurable_const (a := q d)) (measurable_fst.snd :
        Measurable (fun p : RowEntrance m × Records m S.advance => p.1.2)) measurable_snd.fst
    exact ((measurable_edgeLogWeight hR (q (d+1)) (q d)).comp
      (measurable_fst.prodMk measurable_snd.fst)).add
      (ih.comp ((measurable_fst.fst.prodMk he).prodMk measurable_snd.snd))

private theorem measurable_weight_section {m j : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) {X : Type} [MeasurableSpace X]
    {f : X → RowEntrance m} (hf : Measurable f) :
    Measurable (fun p : X × Records m T =>
      ENNReal.ofReal (Real.exp (nativeTreeLogWeight R q T (f p.1) p.2))) :=
  ((measurable_nativeTreeLogWeight hR q T).comp
    ((hf.comp measurable_fst).prodMk measurable_snd)).exp.ennreal_ofReal

private def expDensity (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp z)

private theorem expDensity_add (x y : ℝ) : expDensity (x + y) = expDensity x * expDensity y := by
  unfold expDensity
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem measurable_expDensity {X : Type} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable (fun x => expDensity (f x)) :=
  hf.exp.ennreal_ofReal

set_option maxHeartbeats 1000000 in
private theorem treeContinuation_density {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (g : Couplings m) (x : Fin m → ℝ) :
    treeContinuation R g q T x = (referenceContinuation m T).withDensity
      (fun y => expDensity (nativeTreeLogWeight R q T (g,x) y)) := by
  induction T generalizing x with
  | leaf =>
    rw [treeContinuation, referenceContinuation]
    unfold rowGibbs
    congr 1
    funext σ
    change _ = ENNReal.ofReal (Real.exp (rowEnergy R g x σ - Real.log (rowPartition R g x)))
    rw [Real.exp_sub, Real.exp_log (rowPartition_pos R g x)]
    rfl
  | fork S U ihS ihU =>
    have hs : Measurable (fun y : Records m S => expDensity (nativeTreeLogWeight R q S (g,x) y)) :=
      measurable_expDensity ((measurable_nativeTreeLogWeight hR q S).comp
        (measurable_const.prodMk measurable_id))
    have hu : Measurable (fun y : Records m U => expDensity (nativeTreeLogWeight R q U (g,x) y)) :=
      measurable_expDensity ((measurable_nativeTreeLogWeight hR q U).comp
        (measurable_const.prodMk measurable_id))
    rw [treeContinuation, referenceContinuation, ihS, ihU, prod_withDensity hs hu]
    congr 1
    funext y
    rw [nativeTreeLogWeight, expDensity_add]
  | @advance d S ih =>
    let L := fun w => edgeField R (q (d+1)) x w (q d)
    let u := fun w => expDensity (edgeLogWeight R g (q (d+1)) (q d) x w)
    let f := fun y : VectorBrownianSample m × Records m S =>
      expDensity (nativeTreeLogWeight R q S (g, L y.1) y.2)
    have hm : Measurable (fun w : VectorBrownianSample m =>
        edgeLogWeight R g (q (d+1)) (q d) x w) := by
      change Measurable ((fun z : RowEntrance m × VectorBrownianSample m =>
        edgeLogWeight R z.1.1 (q (d+1)) (q d) z.1.2 z.2) ∘ Prod.mk (g,x))
      exact (measurable_edgeLogWeight hR (q (d+1)) (q d)).comp measurable_prodMk_left
    have hu : Measurable u := measurable_expDensity hm
    have hL : Measurable L := measurable_edgeField hR
      (measurable_const (a := q (d+1))) (measurable_const (a := q d))
      (measurable_const (a := x)) measurable_id
    have hf : Measurable f :=
      measurable_weight_section hR q S ((measurable_const (a := g)).prodMk hL)
    have he : treeContinuation R g q S.advance x =
        ((vectorBrownianMeasure m).withDensity u).bind
          (fun w => ((referenceContinuation m S).withDensity (fun y => f (w,y))).map (Prod.mk w)) := by
      rw [treeContinuation]
      simp_rw [ih]
      rfl
    rw [he, referenceContinuation, bind_withDensity_pair _ _ hu hf]
    congr 1
    funext y
    simp only [u, f, nativeTreeLogWeight, L, expDensity_add]

set_option maxHeartbeats 650000 in
private theorem rawLaw_native_density {m j : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Measurable (R.clock i)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (hZ : 0 < rootNormalizer R) :
    rawLaw R q T = ((couplingLaw m).prod (referenceContinuation m T)).withDensity (fun z =>
      expDensity (R.s * rowPotential R z.1 0 0 - Real.log (rootNormalizer R) +
        nativeTreeLogWeight R q T (z.1, 0) z.2)) := by
  let u := fun g : Couplings m => ENNReal.ofReal
    (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)
  let f := fun y : Couplings m × Records m T =>
    expDensity (nativeTreeLogWeight R q T (y.1,0) y.2)
  have hU : Measurable (fun g : Couplings m => rowPotential R g 0 0) :=
    measurable_rowPotential_at hR 0 0
  have hu : Measurable u := ((hU.const_mul R.s).exp.div_const (rootNormalizer R)).ennreal_ofReal
  have hf : Measurable f :=
    measurable_weight_section hR q T
      (measurable_id.prodMk (measurable_const (a := (0 : Fin m → ℝ))))
  have he : rawLaw R q T = ((couplingLaw m).withDensity u).bind
      (fun g => ((referenceContinuation m T).withDensity (fun y => f (g,y))).map (Prod.mk g)) := by
    unfold rawLaw
    simp_rw [treeContinuation_density hR q T]
    rfl
  rw [he, bind_withDensity_pair _ _ hu hf]
  congr 1
  funext z
  simp only [u, f, expDensity]
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sub, Real.exp_log hZ]

private theorem measurable_mapped_continuation {m j : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    {X : Type} [MeasurableSpace X] {e : X → RowEntrance m} (he : Measurable e) :
    Measurable (fun x => (treeContinuation R (e x).1 q T (e x).2).map (Prod.mk x)) := by
  let f : X × Records m T → ℝ≥0∞ := fun p =>
    expDensity (nativeTreeLogWeight R q T (e p.1) p.2)
  have hf : Measurable f := measurable_weight_section hR q T he
  have hh := measurable_pairedDensity (referenceContinuation m T) hf
  simp_rw [treeContinuation_density hR q T]
  exact hh

private theorem rowPotential_one {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) : rowPotential R g 1 x = Real.log (rowPartition R g x) := by
  have hg (n j : ℕ) : gridPotential R g 1 n j x = Real.log (rowPartition R g x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hclock (i : ℕ) :
          projIcc (0 : ℝ) 1 (by norm_num) (1 - (1 - ((1 : Level) : ℝ)) *
            (i : ℝ)/(n : ℝ)) = (1 : Level) := by simp
      have hfield (w : VectorBrownianSample m) : edgeField R 1 x w 1 = x := by
        funext i
        simp [edgeField]
      have hcd : Paper.parisiCDF R.μ ((1 : Level) : ℝ) = 1 :=
        Paper.parisiCDF_eq_one_of_one_le _ (by norm_num)
      simp only [gridPotential, hclock, hcd, one_ne_zero, ite_false, hfield, ih, one_mul,
        integral_const, probReal_univ, one_smul, div_one, Real.log_exp]
  unfold rowPotential
  simp_rw [hg]
  exact tendsto_const_nhds.limUnder_eq

private theorem freshEdge_equal {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) :
    freshEdge R g a a x = vectorBrownianMeasure m := by
  simp [freshEdge]

private theorem treeContinuation_probability_of_edges {m : ℕ} {R : CascadeRow m}
    (hR : ∀ i, Measurable (R.clock i))
    (hedge : ∀ g a b x, a ≤ b → IsProbabilityMeasure (freshEdge R g a b x))
    (q : ℕ → Level) (hq : Antitone q)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (g : Couplings m) (x : Fin m → ℝ) :
    IsProbabilityMeasure (treeContinuation R g q T x) := by
  induction T generalizing x with
  | leaf => exact rowGibbs_probability R g x
  | fork S U ihS ihU =>
    rw [treeContinuation]
    let _ := ihS x
    let _ := ihU x
    infer_instance
  | @advance d S ih =>
    rw [treeContinuation]
    let _ := hedge g (q (d+1)) (q d) x (hq (Nat.le_succ _))
    have hL : Measurable (fun w : VectorBrownianSample m => edgeField R (q (d+1)) x w (q d)) :=
      measurable_edgeField hR measurable_const measurable_const measurable_const measurable_id
    apply isProbabilityMeasure_bind
    · exact (measurable_mapped_continuation hR q S
        ((measurable_const (a := g)).prodMk hL)).aemeasurable
    · exact .of_forall fun w =>
        (Measure.isProbabilityMeasure_map_iff
          (measurable_const.prodMk measurable_id).aemeasurable).mpr (ih _)

private theorem rawLaw_probability_of_edges (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ)
    (hedge : ∀ g a b x, a ≤ b → IsProbabilityMeasure (freshEdge (twoProbeRow D ζ) g a b x))
    {k : ℕ} (H : HistoryTree k) :
    IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) H.original.level H.original.tree) := by
  let _ := rowRoot_probability D ζ hρ
  have hR := measurable_twoProbeClock D ζ
  unfold rawLaw
  apply isProbabilityMeasure_bind
  · exact (measurable_mapped_continuation hR H.original.level H.original.tree
      (measurable_id.prodMk (measurable_const (a := (0 : Fin ((D.N-1)+2) → ℝ))))).aemeasurable
  · exact .of_forall fun g =>
      (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk measurable_id).aemeasurable).mpr
        (treeContinuation_probability_of_edges hR hedge _ H.original.schedule.1 _ g 0)

private theorem fieldAlong_at_entrance {m j : ℕ} (R : CascadeRow m)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy j)
    (a : SpinAddress T) (x : Fin m → ℝ) (z : Records m T) (r : Level)
    (hr : r ≤ q j) : fieldAlong R q T a x z r = x := by
  induction T with
  | leaf => rfl
  | fork S U ihS ihU =>
    cases a with
    | inl a => exact ihS a z.1 hr
    | inr a => exact ihU a z.2 hr
  | @advance d S _ =>
    have hab : q (d+1) ≤ q d := hq (Nat.le_succ _)
    simp only [fieldAlong, ite_eq_left (hr.trans hab), observedSegment,
      min_eq_right (hr.trans hab), max_eq_left hr]
    funext i
    simp [edgeField]

private theorem sourceAddressField_zero {m k : ℕ} (R : CascadeRow m)
    (H : HistoryTree k) (i : Fin (H.vertices+1)) (z : RowRecord m k H) :
    sourceAddressField R H (i,0) z = 0 := by
  unfold sourceAddressField
  split
  · apply fieldAlong_at_entrance R _ H.original.schedule.1
    rw [H.original.schedule.2.2]
  · rfl

private theorem level_zero_charge (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) :
    vertexCharge D T 0 = (outgoingCount T 0 : ℝ) * cdf D 0 - D.s := by
  have hs : D.s ∈ Icc (0:ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have he : {q : Level | (q : ℝ) ≤ 0} = {(0 : Level)} := by
    ext q
    constructor
    · intro hq
      change (q : ℝ) ≤ 0 at hq
      exact Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm hq q.property.1))
    · rintro rfl
      change ((0 : Level) : ℝ) ≤ (0 : ℝ)
      exact le_rfl
  have hf := QuantitativeFollowup.parisiFreeMeasure_cdf D.profile.val D.s 0 hs
    D.profile.property (by norm_num)
  rw [he] at hf
  have ht : (freeMeasure D).real {(0 : Level)} = cdf D 0 - D.s := by
    unfold freeMeasure Measure.real
    rw [hf, ENNReal.toReal_ofReal (sub_nonneg.mpr
      (scalarFloor_cdf_lower D.profile.property le_rfl))]
    rfl
  unfold vertexCharge
  rw [T.rootLevel, ht]
  change cdf D 0 - D.s + ((outgoingCount T 0 : ℝ) - 1) * cdf D 0 = _
  ring

private theorem tilt_mass_mono {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {m m' : ℝ} (hm : 0 < m) (hmm : m ≤ m')
    (hA : Integrable (fun ω => Real.exp (m * f ω)) P)
    (hA' : Integrable (fun ω => Real.exp (m' * f ω)) P) :
    Real.log (∫ ω, Real.exp (m * f ω) ∂P) / m ≤
      Real.log (∫ ω, Real.exp (m' * f ω) ∂P) / m' := by
  have hm' : 0 < m' := hm.trans_le hmm
  set p := m / m' with hp
  have hp0 : 0 ≤ p := div_nonneg hm.le hm'.le
  have hp1 : p ≤ 1 := div_le_one_of_le₀ hmm hm'.le
  have hpos (t : ℝ) (h : Integrable (fun ω => Real.exp (t * f ω)) P) :
      0 < ∫ ω, Real.exp (t * f ω) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => (Real.exp_pos _).le) h]
    simp [Function.support]
  have hJ := (Real.concaveOn_rpow hp0 hp1).le_map_integral
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (.of_forall fun ω => (Real.exp_pos (m' * f ω)).le) hA' (by
      refine hA.congr (.of_forall fun ω => ?_)
      simp only [Function.comp_apply, ← Real.exp_mul]
      congr 1
      rw [hp]; field_simp)
  have hJ' : ∫ ω, Real.exp (m * f ω) ∂P ≤ (∫ ω, Real.exp (m' * f ω) ∂P) ^ p := by
    refine le_trans (le_of_eq ?_) hJ
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [← Real.exp_mul]
    congr 1
    rw [hp]; field_simp
  have hl := Real.log_le_log (hpos m hA) hJ'
  rw [Real.log_rpow (hpos m' hA')] at hl
  rw [div_le_div_iff₀ hm hm']
  calc Real.log (∫ ω, Real.exp (m * f ω) ∂P) * m'
      ≤ p * Real.log (∫ ω, Real.exp (m' * f ω) ∂P) * m' := mul_le_mul_of_nonneg_right hl hm'.le
    _ = Real.log (∫ ω, Real.exp (m' * f ω) ∂P) * m := by rw [hp]; field_simp

private theorem ascend_succ_start {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ) :
    ascend T (T.parent i) n = ascend T i (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.parent ih

private theorem ascend_add' {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n t : ℕ) :
    ascend T (ascend T i n) t = ascend T i (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg T.parent ih

private theorem ascend_zero' {v k} (T : MarkedSkeleton v k) (n : ℕ) :
    ascend T 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend, ih, T.rootParent]

private theorem ascend_hits_root {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ)
    (h : i.val ≤ n) : ascend T i n = 0 := by
  induction n generalizing i with
  | zero =>
      exact Fin.ext (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
      by_cases hi : i = 0
      · subst i
        exact ascend_zero' T _
      · rw [← ascend_succ_start]
        apply ih
        have hp := (T.parentEarlier i hi).1
        change (T.parent i).val < i.val at hp
        omega

private theorem ancestry_of_ascend {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ) :
    onAncestry T (ascend T i n) i := by
  by_cases hn : n ≤ v
  · exact ⟨n, hn, rfl⟩
  · have hi := i.isLt
    exact ⟨v, le_rfl, (ascend_hits_root T i v (by omega)).trans
      (ascend_hits_root T i n (by omega)).symm⟩

private theorem ancestry_refl' {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T i i := ⟨0, Nat.zero_le _, rfl⟩

private theorem ancestry_parent' {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T (T.parent i) i := ancestry_of_ascend T i 1

private theorem ancestry_trans' {v k} {T : MarkedSkeleton v k} {i j l : Fin (v+1)}
    (hij : onAncestry T i j) (hjl : onAncestry T j l) : onAncestry T i l := by
  obtain ⟨n, _, rfl⟩ := hij
  obtain ⟨t, _, rfl⟩ := hjl
  rw [ascend_add']
  exact ancestry_of_ascend _ _ _

private theorem ancestry_comparable {v k} {T : MarkedSkeleton v k} {i j t : Fin (v+1)}
    (hi : onAncestry T i t) (hj : onAncestry T j t) : onAncestry T i j ∨ onAncestry T j i := by
  obtain ⟨n, _, rfl⟩ := hi
  obtain ⟨s, _, rfl⟩ := hj
  rcases le_total n s with h | h
  · right
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← ascend_add']
    exact ancestry_of_ascend _ _ _
  · left
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← ascend_add']
    exact ancestry_of_ascend _ _ _

private theorem ancestry_level {v k} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) : T.level i ≤ T.level j := by
  obtain ⟨n, hn, rfl⟩ := h
  clear hn
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      rw [ascend]
      by_cases he : ascend T j n = 0
      · simpa only [he, T.rootParent] using ih
      · exact (T.parentEarlier _ he).2.le.trans ih

private theorem ancestry_step {v k} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) (hn : i ≠ j) : onAncestry T i (T.parent j) := by
  obtain ⟨n,_,rfl⟩ := h
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    rw [← ascend_succ_start]
    exact ancestry_of_ascend _ _ _

private theorem exists_label_below {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    ∃ l, onAncestry T i (T.terminal l) := by
  by_cases hi : T.level i = 1
  · obtain ⟨l, hl⟩ := T.occupied i hi
    exact ⟨l, hl ▸ ancestry_refl' T i⟩
  · obtain ⟨j,hj,hp⟩ := T.continues i (lt_of_le_of_ne (T.level i).property.2 hi)
    obtain ⟨l, hl⟩ := exists_label_below T j
    exact ⟨l, ancestry_trans' (hp ▸ ancestry_parent' T j) hl⟩
termination_by v+1 - i.val
decreasing_by
  have he := (T.parentEarlier j hj).1
  rw [hp] at he
  have hj' := j.isLt
  change i.val < j.val at he
  omega

private def edgeLabel {v k} (T : MarkedSkeleton v k) (i : Fin (v+1)) : Fin k :=
  (exists_label_below T i).choose

private theorem address_field_label {m k} (R : CascadeRow m) (H : HistoryTree k)
    (i : Fin (H.vertices+1)) (t : Level) (z : RowRecord m k H) :
    sourceAddressField R H (i,t) z =
      fieldAlong R H.original.level H.original.tree (H.original.labels (edgeLabel H.skeleton i))
        0 z.2 t := dite_eq_left (exists_label_below H.skeleton i)

private theorem owner_unique {v k} {T : MarkedSkeleton v k} {l i j : Fin (v+1)}
    (hi : onAncestry T i l) (hj : onAncestry T j l) {r : Level}
    (hpi : T.level (T.parent i) < r) (hri : r ≤ T.level i)
    (hpj : T.level (T.parent j) < r) (hrj : r ≤ T.level j) : i = j := by
  by_contra hn
  rcases ancestry_comparable hi hj with hij | hji
  · exact hpj.not_ge (hri.trans (ancestry_level (ancestry_step hij hn)))
  · exact hpi.not_ge (hrj.trans (ancestry_level (ancestry_step hji (Ne.symm hn))))

private theorem child_node_depth {j} (T : FiniteTerminalGenealogy j) (p : List FieldStep)
    (s : FieldStep) {d : ℕ} (h : fieldNodeDepth T (p++[s]) = some d) :
    ∃ e, fieldNodeDepth T p = some e ∧ d ≤ e := by
  induction T generalizing p with
  | leaf =>
    cases p <;> cases s <;> simp [fieldNodeDepth] at h
  | @advance j S ih =>
    cases p with
    | nil =>
        cases s <;> simp [fieldNodeDepth] at h
        subst d
        exact ⟨_,rfl,Nat.le_succ _⟩
    | cons u p =>
        cases u <;> simp [fieldNodeDepth] at h ⊢
        exact ih p h
  | @fork j S U ihS ihU =>
    cases p with
    | nil =>
        cases s <;> simp [fieldNodeDepth] at h
        all_goals subst d; exact ⟨_,rfl,le_rfl⟩
    | cons u p =>
        cases u <;> simp [fieldNodeDepth] at h ⊢
        · exact ihS p h
        · exact ihU p h

private theorem prefix_node_depth {j} (T : FiniteTerminalGenealogy j) (p q : List FieldStep)
    {d : ℕ} (h : fieldNodeDepth T (p++q) = some d) :
    ∃ e, fieldNodeDepth T p = some e ∧ d ≤ e := by
  induction q using List.reverseRecOn generalizing d with
  | nil => exact ⟨d, by simpa using h, le_rfl⟩
  | append_singleton q s ih =>
    rw [← List.append_assoc] at h
    obtain ⟨e,he,hde⟩ := child_node_depth T (p++q) s h
    obtain ⟨f,hf,hef⟩ := ih he
    exact ⟨f,hf,hde.trans hef⟩

private theorem prefix_ancestor {k} (H : HistoryTree k) (p r : List FieldStep)
    {d : ℕ} (h : fieldNodeDepth H.original.tree (p++r) = some d) :
    onAncestry H.skeleton (H.contraction.point p).1 (H.contraction.point (p++r)).1 := by
  induction r using List.reverseRecOn generalizing d with
  | nil => simpa only [List.append_nil] using ancestry_refl' H.skeleton (H.contraction.point p).1
  | append_singleton r s ih =>
    rw [← List.append_assoc] at h ⊢
    obtain ⟨e,he,_⟩ := child_node_depth H.original.tree (p++r) s h
    apply ancestry_trans' (ih he)
    have hc := H.contraction.edge (p++r) s e d he h
    split at hc
    · rw [hc]
      exact ancestry_refl' _ _
    · rcases hc.2 with hh | ⟨_,_,hh⟩
      · rw [hh]
        exact ancestry_refl' _ _
      · rw [← hh]
        exact ancestry_parent' _ _

private theorem terminal_depth {j} (T : FiniteTerminalGenealogy j) (u : SpinAddress T) :
    fieldNodeDepth T (terminalNode T u) = some 0 := by
  induction T with
  | leaf => rfl
  | advance S ih => exact ih u
  | fork S U ihS ihU => cases u with
    | inl u => exact ihS u
    | inr u => exact ihU u

private theorem ancestor_of_terminal_prefix {k} (H : HistoryTree k) (p : List FieldStep) (l : Fin k)
    (hp : p <+: terminalNode H.original.tree (H.original.labels l)) :
    onAncestry H.skeleton (H.contraction.point p).1 (H.skeleton.terminal l) := by
  obtain ⟨r,hr⟩ := hp
  have h := terminal_depth H.original.tree (H.original.labels l)
  rw [← hr] at h
  have hh := prefix_ancestor H p r h
  rwa [hr, H.contraction.terminals] at hh

private theorem walk_cut {j} (T : FiniteTerminalGenealogy j) (u : SpinAddress T) (d : ℕ)
    (hd : d < j) :
    ∃ p, fieldNodeDepth T p = some (d+1) ∧ fieldNodeDepth T (p++[.advance]) = some d ∧
      p++[.advance] <+: terminalNode T u := by
  induction T with
  | leaf => omega
  | @advance j S ih =>
    by_cases he : d = j
    · subst d
      exact ⟨[],rfl,by simp [fieldNodeDepth],⟨terminalNode S u,rfl⟩⟩
    · obtain ⟨p,hp,hc,r,hr⟩ := ih u (by omega)
      exact ⟨.advance::p,hp,hc,⟨r,congrArg (List.cons FieldStep.advance) hr⟩⟩
  | fork S U ihS ihU =>
    cases u with
    | inl u =>
      obtain ⟨p,hp,hc,r,hr⟩ := ihS u hd
      exact ⟨.left::p,hp,hc,⟨r,congrArg (List.cons FieldStep.left) hr⟩⟩
    | inr u =>
      obtain ⟨p,hp,hc,r,hr⟩ := ihU u hd
      exact ⟨.right::p,hp,hc,⟨r,congrArg (List.cons FieldStep.right) hr⟩⟩

private theorem prefix_eq_at_new_level {k} (G : OriginalTree k) {c p r : List FieldStep}
    (hprefix : p ++ [.advance] = c ++ r) {d e : ℕ}
    (hp : fieldNodeDepth G.tree p = some (d+1))
    (hc : fieldNodeDepth G.tree c = some e) (he : G.level e = G.level d)
    (hstrict : G.level (d+1) < G.level d) : c = p ++ [.advance] := by
  by_contra hn
  have hl : c.length ≤ p.length := by
    have hlen := congrArg List.length hprefix
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    cases r with
    | nil => simp_all
    | cons s r => simp only [List.length_cons] at hlen; omega
  have hcp : c <+: p := (List.isPrefix_append_of_length hl).mp ⟨r,hprefix.symm⟩
  obtain ⟨s,hs⟩ := hcp
  rw [← hs] at hp
  obtain ⟨f,hf,hdf⟩ := prefix_node_depth G.tree c s hp
  rw [hc] at hf
  cases hf
  exact hstrict.not_ge (he ▸ G.schedule.1 hdf)

private theorem crossing_unique {k} (H : HistoryTree k) {p p' : List FieldStep} {d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hp' : fieldNodeDepth H.original.tree p' = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d)
    (hc' : fieldNodeDepth H.original.tree (p'++[.advance]) = some d)
    (he : H.contraction.point (p++[.advance]) = H.contraction.point (p'++[.advance]))
    (hlt : H.original.level (d+1) < H.original.level d) : p = p' := by
  obtain ⟨c,r,r',e,hh,hh',hc₀,he₀,_⟩ := H.contraction.zeroOnly _ _ _ _ hc hc' he
  have hf := prefix_eq_at_new_level H.original hh hp hc₀ he₀ hlt
  have hf' := prefix_eq_at_new_level H.original hh' hp' hc₀ he₀ hlt
  exact List.append_cancel_right (hf.symm.trans hf')

private theorem crossing_bounds {k} (H : HistoryTree k) {p : List FieldStep} {d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d)
    (hlt : H.original.level (d+1) < H.original.level d) :
    let i := (H.contraction.point (p++[.advance])).1
    H.skeleton.level (H.skeleton.parent i) ≤ H.original.level (d+1) ∧
      H.original.level d ≤ H.skeleton.level i := by
  let C := H.contraction
  let T := H.skeleton
  let u := C.point p
  let w := C.point (p++[.advance])
  have h₁ : legalAddress T u ∧ u.2 = H.original.level (d+1) := C.location _ _ hp
  have h₂ : legalAddress T w ∧ w.2 = H.original.level d := C.location _ _ hc
  have hpar (i) : T.level (T.parent i) ≤ T.level i := ancestry_level (ancestry_parent' T i)
  have hlow : T.level (T.parent u.1) ≤ u.2 := h₁.1.elim (fun he => he ▸ hpar u.1) (fun h => h.1.le)
  have hhigh : w.2 ≤ T.level w.1 := h₂.1.elim Eq.le (fun h => h.2.le)
  have hh : samePositiveSegment T u w := by
    simpa only [ite_eq_right hlt.ne] using C.edge p .advance _ _ hp hc
  change T.level (T.parent w.1) ≤ _ ∧ _ ≤ T.level w.1
  rw [← h₁.2, ← h₂.2]
  refine ⟨?_,hhigh⟩
  rcases hh.2 with he | ⟨hu,_,he⟩
  · rwa [← he]
  · rw [he, hu]

private theorem levels_outside_crossing {k} (H : HistoryTree k) (d : ℕ)
    (i : Fin (H.vertices+1)) :
    H.skeleton.level i ≤ H.original.level (d+1) ∨ H.original.level d ≤ H.skeleton.level i := by
  obtain ⟨p,j,hp,he⟩ := H.contraction.onto i
  have hloc := (H.contraction.location p j hp).2
  rw [he] at hloc
  change H.skeleton.level i = H.original.level j at hloc
  rw [hloc]
  rcases le_or_gt (d+1) j with h | h
  · exact Or.inl (H.original.schedule.1 h)
  · exact Or.inr (H.original.schedule.1 (by omega))

private theorem cut_prefix_for_label {k} (H : HistoryTree k) {p : List FieldStep} {d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d)
    (hlt : H.original.level (d+1) < H.original.level d) (l : Fin k)
    (hl : onAncestry H.skeleton (H.contraction.point (p++[.advance])).1 (H.skeleton.terminal l)) :
    p++[.advance] <+: terminalNode H.original.tree (H.original.labels l) := by
  have hh := prefix_node_depth H.original.tree [] p (by simpa using hp)
  obtain ⟨e,he,hde⟩ := hh
  simp only [fieldNodeDepth, Option.some.injEq] at he
  obtain ⟨q,hq,hq',hpre⟩ := walk_cut H.original.tree (H.original.labels l) d (by omega)
  have hqA := ancestor_of_terminal_prefix H _ l hpre
  have h₁ := crossing_bounds H hp hc hlt
  have h₂ := crossing_bounds H hq hq' hlt
  have hi := owner_unique hl hqA (h₁.1.trans_lt hlt) h₁.2 (h₂.1.trans_lt hlt) h₂.2
  have hpoints := Prod.ext hi ((H.contraction.location _ _ hc).2.trans
    (H.contraction.location _ _ hq').2.symm)
  rwa [crossing_unique H hp hq hc hq' hpoints hlt]

private theorem fields_at_prefix {m j} (R : CascadeRow m) (q : ℕ → Level) (hq : Antitone q)
    (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) (z : Records m T)
    (u v : SpinAddress T) (p : List FieldStep) {d : ℕ} (hd : fieldNodeDepth T p = some d)
    (hu : p <+: terminalNode T u) (hv : p <+: terminalNode T v)
    (r : Level) (hr : r ≤ q d) : fieldAlong R q T u x z r = fieldAlong R q T v x z r := by
  induction T generalizing p x with
  | leaf => rfl
  | @advance j S ih =>
    cases p with
    | nil =>
      simp only [fieldNodeDepth, Option.some.injEq] at hd
      subst d
      rw [fieldAlong_at_entrance _ _ hq _ _ _ _ _ hr, fieldAlong_at_entrance _ _ hq _ _ _ _ _ hr]
    | cons s p =>
      cases s <;> simp only [fieldNodeDepth, reduceCtorEq] at hd
      simp only [terminalNode, List.cons_prefix_cons] at hu hv
      simp only [fieldAlong]
      split
      · rfl
      · exact ih _ z.2 u v p hd hu.2 hv.2
  | @fork j S U ihS ihU =>
    cases p with
    | nil =>
      simp only [fieldNodeDepth, Option.some.injEq] at hd
      subst d
      rw [fieldAlong_at_entrance _ _ hq _ _ _ _ _ hr, fieldAlong_at_entrance _ _ hq _ _ _ _ _ hr]
    | cons s p =>
      cases s <;> cases u <;> cases v <;>
        simp_all only [fieldNodeDepth, terminalNode, List.cons_prefix_cons, reduceCtorEq,
          Sum.elim_inl, Sum.elim_inr, false_and, true_and,
          fieldAlong]
      · apply ihS <;> assumption
      · apply ihU <;> assumption

private theorem level_incoming_step {k} (H : HistoryTree k) (i : Fin (H.vertices+1))
    (hi : i ≠ 0) : ∃ d, H.original.level d = H.skeleton.level i ∧
      H.original.level (d+1) < H.original.level d ∧ d < H.original.depth := by
  have hpos : 0 < H.skeleton.level i :=
    (show (0 : Level) ≤ H.skeleton.level (H.skeleton.parent i) from
      (H.skeleton.level _).property.1).trans_lt (H.skeleton.parentEarlier _ hi).2
  obtain ⟨p,j,hp,he⟩ := H.contraction.onto i
  have hq := (H.contraction.location _ _ hp).2
  rw [he] at hq
  let q := H.original.level
  let t := H.skeleton.level i
  have hlast : q H.original.depth < t := by simpa only [q,H.original.schedule.2.2] using hpos
  have hex : ∃ n, q n < t := ⟨H.original.depth, hlast⟩
  let n := Nat.find hex
  have hn : q n < t := Nat.find_spec hex
  have hj : j < n := by
    by_contra! h
    exact hn.not_ge (hq.trans_le (H.original.schedule.1 h))
  have hnd : n ≤ H.original.depth := Nat.find_min' hex hlast
  have hpred : n-1 < n := by omega
  have ha : q (n-1) = t := le_antisymm ((H.original.schedule.1 (show j ≤ n-1 by omega)).trans hq.symm.le)
    (le_of_not_gt (Nat.find_min hex hpred))
  refine ⟨n-1,ha,?_,by omega⟩
  change q (n-1+1) < q (n-1)
  rw [show n-1+1=n by omega,ha]
  exact hn

private theorem vertex_fields_agree {k m} (H : HistoryTree k) (R : CascadeRow m)
    (z : RowRecord m k H) (i : Fin (H.vertices+1)) (l l' : Fin k)
    (hl : onAncestry H.skeleton i (H.skeleton.terminal l))
    (hl' : onAncestry H.skeleton i (H.skeleton.terminal l')) :
    fieldAlong R H.original.level H.original.tree (H.original.labels l) 0 z.2 (H.skeleton.level i) =
      fieldAlong R H.original.level H.original.tree (H.original.labels l') 0 z.2 (H.skeleton.level i) := by
  by_cases hi : i = 0
  · subst i
    rw [H.skeleton.rootLevel]
    have h := H.original.schedule.2.2.ge
    rw [fieldAlong_at_entrance _ _ H.original.schedule.1 _ _ _ _ _ h,
      fieldAlong_at_entrance _ _ H.original.schedule.1 _ _ _ _ _ h]
  obtain ⟨d,hd,hlt,hdepth⟩ := level_incoming_step H i hi
  obtain ⟨p,hp,hc,hpre⟩ := walk_cut H.original.tree (H.original.labels l) d hdepth
  have hown := crossing_bounds H hp hc hlt
  have hidx := owner_unique (ancestor_of_terminal_prefix H _ _ hpre) hl
    (hown.1.trans_lt hlt) hown.2 (hd.symm ▸ (H.skeleton.parentEarlier i hi).2) hd.le
  have hpre' := cut_prefix_for_label H hp hc hlt l' (hidx.symm ▸ hl')
  exact fields_at_prefix _ _ H.original.schedule.1 _ _ _ _ _ _ hc hpre hpre' _ hd.ge

private def fieldSize {m : ℕ} (x : Fin m → ℝ) := ∑ i, |x i|

private theorem potential_bounded {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hRm : ∀ i, Monotone (R.clock i)) (hR : ∀ i, Measurable (R.clock i))
    (hμ : ∀ q : Level, 0 < Paper.parisiCDF R.μ q) (B : ℝ) :
    ∃ M : ℝ, ∀ (q : Level) (x : Fin m → ℝ), fieldSize x ≤ B → |rowPotential R g q x| ≤ M := by
  let C := B + couplingEnvelopeForRow R g
  let Z := (Fintype.card (Configuration m) : ℝ) * Real.exp C
  let U := Real.exp rowLimitDefault + Real.exp (rowVarianceBound R) * Z
  refine ⟨max (max C (-rowLimitDefault)) U, fun q x hx => abs_le.mpr ⟨?_,?_⟩⟩
  · let σ : Configuration m := fun _ => true
    have h₁ : |rowEnergy R g x σ| ≤ C :=
      (abs_rowEnergy_le R g x σ).trans (add_le_add_left hx _)
    have h₂ := (rowPotential_bounds R hRm hR hμ g q x).1 σ
    exact (neg_le_neg (le_max_left _ _)).trans ((le_min
      ((neg_le_neg (le_max_left _ _)).trans ((neg_le_of_abs_le h₁)))
      (by simpa only [neg_neg] using neg_le_neg (le_max_right C (-rowLimitDefault)))).trans h₂)
  · have hp : rowPartition R g x ≤ Z := by
      calc
        _ ≤ ∑ _σ : Configuration m, Real.exp C := by
          apply Finset.sum_le_sum
          intro σ _
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_rowEnergy_le R g x σ).trans
            (add_le_add_left hx _)))
        _ = Z := by simp [Z, nsmul_eq_mul]
    have h₂ := (rowPotential_bounds R hRm hR hμ g q x).2
    have he := Real.add_one_le_exp (rowPotential R g q x)
    apply le_trans _ (le_max_right _ _)
    exact (by linarith only [he] : rowPotential R g q x ≤ Real.exp (rowPotential R g q x)).trans
      (h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) _))

private def vertexPotentialPath (D : Trial) (ζ : SourceParameters) {k : ℕ} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) (i : Fin (H.vertices+1)) (q : Level) : ℝ :=
  rowPotential (twoProbeRow D ζ) z.1 q (sourceAddressField (twoProbeRow D ζ) H (i,q) z)

private theorem vertexPotentialPath_integrable (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ)
    {k : ℕ} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H) (i : Fin (H.vertices+1)) :
    Integrable (vertexPotentialPath D ζ H z i) (freeMeasure D) := by
  let R := twoProbeRow D ζ
  have hm := measurable_twoProbeClock D ζ
  have hmo := twoProbeClock_monotone D ζ hρ
  have hf : Measurable (vertexPotentialPath D ζ H z i) :=
    measurable_rowPotential_apply hm measurable_const measurable_id
      ((measurable_sourceAddressField hm H).comp ((measurable_const.prodMk measurable_id).prodMk
        measurable_const))
  let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  obtain ⟨M,hM⟩ := potential_bounded R z.1 hmo hm (cdf_pos D)
    (treeOscillation _ (rowHorizon R) H.original.tree z.2)
  exact (integrable_const M).mono' hf.aestronglyMeasurable (.of_forall fun q =>
    hM q _ (sourceAddressField_abs_bound hmo H (i,q) z))

private def actionPrimitive (D : Trial) (f : Level → ℝ) (t : Level) : ℝ :=
  cdf D t * f t - ∫ r in Iic t, f r ∂freeMeasure D

private theorem cdf_sub_atom {D : Trial} {b : Level} (hb : 0 < b) :
    cdf D b - (freeMeasure D).real {b} = (D.profile.val : Measure Level).real (Iio b) := by
  let μ : Measure Level := D.profile.val
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hh := congrArg (fun M : Measure Level => M {b})
    (QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property)
  have he : (0 : Level) ∉ ({b} : Set Level) := fun h => hb.ne' (Set.mem_singleton_iff.mp h).symm
  change (ENNReal.ofReal D.s • Measure.dirac (0 : Level) + freeMeasure D) {b} = μ {b} at hh
  simp [Measure.add_apply, Measure.smul_apply, he] at hh
  have hf : (freeMeasure D).real {b} = μ.real {b} := congrArg ENNReal.toReal hh
  change μ.real (Iic b) - _ = _
  rw [hf, ← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton b)]
  ring

private theorem actionPrimitive_sub (D : Trial) {f : Level → ℝ} (hf : Integrable f (freeMeasure D))
    {a b : Level} (hab : a < b) :
    actionPrimitive D f b - actionPrimitive D f a =
      (D.profile.val : Measure Level).real (Iio b) * f b - cdf D a * f a -
        ∫ r in Ioo a b, f r ∂freeMeasure D := by
  have hu : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab.le
  have hu' : Ioo a b ∪ {b} = Ioc a b := Ioo_union_right hab
  have hi : (∫ r in Iic b, f r ∂freeMeasure D) =
      (∫ r in Iic a, f r ∂freeMeasure D) + ((∫ r in Ioo a b, f r ∂freeMeasure D) +
      (freeMeasure D).real {b} * f b) := by
    rw [← hu, setIntegral_union (by exact Set.disjoint_left.mpr fun _ ha hb => hb.1.not_ge ha)
      measurableSet_Ioc hf.integrableOn hf.integrableOn, ← hu',
      setIntegral_union (by simp) (measurableSet_singleton _) hf.integrableOn hf.integrableOn,
      integral_singleton, smul_eq_mul]
  rw [actionPrimitive, actionPrimitive,hi,← cdf_sub_atom
    ((show (0 : Level) ≤ a from a.property.1).trans_lt hab)]
  ring

private def edgePrimitive (D : Trial) (ζ : SourceParameters) {k : ℕ} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) (i : Fin (H.vertices+1)) (t : Level) : ℝ :=
  actionPrimitive D (vertexPotentialPath D ζ H z i)
    (max (H.skeleton.level (H.skeleton.parent i)) (min (H.skeleton.level i) t))

private def labelPath {k} (H : HistoryTree k) (l : Fin k) := terminalNode H.original.tree (H.original.labels l)

private def pathShare {k} (H : HistoryTree k) (p : List FieldStep) (d : ℕ)
    (B : Fin (H.vertices+1) → Level → ℝ) : ℝ :=
  ∑ i, if p++[.advance] <+: labelPath H (edgeLabel H.skeleton i) then
    B i (H.original.level d) - B i (H.original.level (d+1)) else 0

private theorem pathShare_crossing (D : Trial) (ζ : SourceParameters) {k} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) {p : List FieldStep} {d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d)
    (hlt : H.original.level (d+1) < H.original.level d) :
    let i := (H.contraction.point (p++[.advance])).1
    let P := actionPrimitive D (vertexPotentialPath D ζ H z i)
    pathShare H p d (edgePrimitive D ζ H z) = P (H.original.level d) - P (H.original.level (d+1)) := by
  let i := (H.contraction.point (p++[.advance])).1
  have h₁ : H.skeleton.level (H.skeleton.parent i) ≤ H.original.level (d+1) ∧
      H.original.level d ≤ H.skeleton.level i := crossing_bounds H hp hc hlt
  have hpre := cut_prefix_for_label H hp hc hlt (edgeLabel H.skeleton i) (exists_label_below _ i).choose_spec
  change p++[.advance] <+: labelPath H (edgeLabel H.skeleton i) at hpre
  dsimp only
  unfold pathShare
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hpre]
    simp only [edgePrimitive, min_eq_right h₁.2, min_eq_right (hlt.le.trans h₁.2),
      max_eq_right h₁.1, max_eq_right (h₁.1.trans hlt.le)]
    rfl
  · intro j _ hji
    split
    next h =>
      have hj := ancestor_of_terminal_prefix H _ _ h
      by_cases hu : H.skeleton.level j ≤ H.original.level (d+1)
      · simp only [edgePrimitive, min_eq_left hu, min_eq_left (hu.trans hlt.le), sub_self]
      by_cases hl : H.original.level d ≤ H.skeleton.level (H.skeleton.parent j)
      · have hp' := ancestry_level (ancestry_parent' H.skeleton j)
        simp only [edgePrimitive, min_eq_right (hl.trans hp'),
          min_eq_right (hlt.le.trans (hl.trans hp')), max_eq_left hl, max_eq_left (hlt.le.trans hl),
          sub_self]
      · have hhigh := (levels_outside_crossing H d j).resolve_left hu
        exact (hji (owner_unique (exists_label_below H.skeleton j).choose_spec hj
          (lt_of_not_ge hl) hhigh (h₁.1.trans_lt hlt) h₁.2)).elim
    next => rfl
  · simp

private theorem fieldAlong_after {m d} (R : CascadeRow m) (q : ℕ → Level) (hq : Antitone q)
    (S : FiniteTerminalGenealogy d) (u : SpinAddress S) (x : Fin m → ℝ)
    (y : Records m (.advance S)) (r : Level) (hr : q d ≤ r) :
    fieldAlong R q (.advance S) u x y r =
      fieldAlong R q S u (edgeField R (q (d+1)) x y.1 (q d)) y.2 r := by
  by_cases he : r ≤ q d
  · have h := le_antisymm he hr
    subst r
    rw [fieldAlong_at_entrance _ _ hq S _ _ _ _ le_rfl]
    simp [fieldAlong, observedSegment, max_eq_right (hq (Nat.le_succ d))]
  · exact ite_eq_right he

private structure SubtreeView {m k} (H : HistoryTree k) (R : CascadeRow m) (z : RowRecord m k H)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) (y : Records m T)
    (p : List FieldStep) : Prop where
  depth : ∀ r, fieldNodeDepth H.original.tree (p++r) = fieldNodeDepth T r
  labels : ∀ l, p <+: labelPath H l → ∃ u : SpinAddress T,
    labelPath H l = p++terminalNode T u ∧ ∀ r, H.original.level j ≤ r →
      fieldAlong R H.original.level H.original.tree (H.original.labels l) 0 z.2 r =
        fieldAlong R H.original.level T u x y r

private theorem view_advance {m k d} {H : HistoryTree k} {R : CascadeRow m} {z : RowRecord m k H}
    {S : FiniteTerminalGenealogy d} {x y p}
    (V : SubtreeView H R z (.advance S) x y p) :
    SubtreeView H R z S (edgeField R (H.original.level (d+1)) x y.1 (H.original.level d)) y.2
      (p++[.advance]) := by
  constructor
  · intro r
    rw [List.append_assoc,V.depth]
    rfl
  · intro l h
    obtain ⟨u,hu,hf⟩ := V.labels l ((List.prefix_append _ _).trans h)
    refine ⟨u,by simpa [List.append_assoc,terminalNode] using hu,fun r hr => ?_⟩
    rw [hf _ ((H.original.schedule.1 (Nat.le_succ d)).trans hr)]
    exact fieldAlong_after _ _ H.original.schedule.1 _ _ _ _ _ hr

private theorem view_left {m k d} {H : HistoryTree k} {R : CascadeRow m} {z : RowRecord m k H}
    {S U : FiniteTerminalGenealogy d} {x y p}
    (V : SubtreeView H R z (.fork S U) x y p) :
    SubtreeView H R z S x y.1 (p++[.left]) := by
  constructor
  · intro r
    rw [List.append_assoc,V.depth]
    rfl
  · intro l h
    obtain ⟨u,hu,hf⟩ := V.labels l ((List.prefix_append _ _).trans h)
    cases u with
    | inl u => exact ⟨u,by simpa [List.append_assoc,terminalNode] using hu,hf⟩
    | inr u => simp [hu,terminalNode] at h

private theorem view_right {m k d} {H : HistoryTree k} {R : CascadeRow m} {z : RowRecord m k H}
    {S U : FiniteTerminalGenealogy d} {x y p}
    (V : SubtreeView H R z (.fork S U) x y p) :
    SubtreeView H R z U x y.2 (p++[.right]) := by
  constructor
  · intro r
    rw [List.append_assoc,V.depth]
    rfl
  · intro l h
    obtain ⟨u,hu,hf⟩ := V.labels l ((List.prefix_append _ _).trans h)
    cases u with
    | inl u => simp [hu,terminalNode] at h
    | inr u => exact ⟨u,by simpa [List.append_assoc,terminalNode] using hu,hf⟩

private theorem arc_eq_share (D : Trial) (ζ : SourceParameters)
    {k d} {H : HistoryTree k} {z : RowRecord ((D.N-1)+2) k H}
    (hf : ∀ i, Integrable (vertexPotentialPath D ζ H z i) (freeMeasure D))
    {S : FiniteTerminalGenealogy d} {x y p} (V : SubtreeView H (twoProbeRow D ζ) z (.advance S) x y p) :
    edgeLogWeight (twoProbeRow D ζ) z.1 (H.original.level (d+1)) (H.original.level d) x y.1 =
      pathShare H p d (edgePrimitive D ζ H z) := by
  let q := H.original.level
  let R := twoProbeRow D ζ
  let a := q (d+1)
  let b := q d
  have hab : a ≤ b := H.original.schedule.1 (Nat.le_succ d)
  rcases hab.eq_or_lt with he | hlt
  · simp [edgeLogWeight,pathShare,show H.original.level (d+1) = H.original.level d from he]
  have hp := V.depth []
  have hc := V.depth [.advance]
  simp only [List.append_nil,fieldNodeDepth] at hp hc
  rw [pathShare_crossing D ζ H z hp hc hlt, actionPrimitive_sub D
    (hf _) hlt]
  let i := (H.contraction.point (p++[.advance])).1
  let l := edgeLabel H.skeleton i
  have hpre := cut_prefix_for_label H hp hc hlt l (exists_label_below _ i).choose_spec
  obtain ⟨u,_,hu⟩ := V.labels l ((List.prefix_append _ _).trans hpre)
  have heval (r : Level) (har : a ≤ r) (hrb : r ≤ b) :
      vertexPotentialPath D ζ H z i r = rowPotential R z.1 r (edgeField R a x y.1 r) := by
    unfold vertexPotentialPath
    rw [address_field_label, show edgeLabel H.skeleton i = l from rfl,hu _ har]
    change H.original.level (d+1) ≤ r at har
    change r ≤ H.original.level d at hrb
    simp only [fieldAlong,ite_eq_left hrb,observedSegment,
      min_eq_right hrb,max_eq_right har,R,a,q]
  have he0 : edgeField R a x y.1 a = x := by funext t; simp [edgeField]
  change edgeLogWeight R z.1 a b x y.1 =
    _ * vertexPotentialPath D ζ H z i b - _ * vertexPotentialPath D ζ H z i a - _
  rw [edgeLogWeight,ite_eq_right hlt.ne,heval b hab le_rfl, heval a le_rfl hab,he0]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact (heval t ht.1.le ht.2.le).symm

private def remainingFlow {k} (H : HistoryTree k) (B : Fin (H.vertices+1) → Level → ℝ)
    (p : List FieldStep) (t : Level) :=
  ∑ i, if p <+: labelPath H (edgeLabel H.skeleton i) then B i 1 - B i t else 0

private theorem flow_advance {m k d} {H : HistoryTree k} {R : CascadeRow m} {z : RowRecord m k H}
    {S : FiniteTerminalGenealogy d} {x y p}
    (V : SubtreeView H R z (.advance S) x y p) (B : Fin (H.vertices+1) → Level → ℝ) :
    pathShare H p d B + remainingFlow H B (p++[.advance]) (H.original.level d) =
      remainingFlow H B p (H.original.level (d+1)) := by
  unfold pathShare remainingFlow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let l := edgeLabel H.skeleton i
  by_cases h : p <+: labelPath H l
  · obtain ⟨u,hu,_⟩ := V.labels l h
    have h' : p++[.advance] <+: labelPath H l := ⟨terminalNode S u,by
      rw [List.append_assoc]; exact hu.symm⟩
    simp only [← show l = edgeLabel H.skeleton i from rfl, ite_eq_left h,ite_eq_left h']
    ring
  · have h' : ¬p++[.advance] <+: labelPath H l := fun e => h ((List.prefix_append _ _).trans e)
    simp only [← show l = edgeLabel H.skeleton i from rfl, ite_eq_right h,ite_eq_right h',zero_add]

private theorem flow_fork {m k d} {H : HistoryTree k} {R : CascadeRow m} {z : RowRecord m k H}
    {S U : FiniteTerminalGenealogy d} {x y p}
    (V : SubtreeView H R z (.fork S U) x y p) (B : Fin (H.vertices+1) → Level → ℝ) :
    remainingFlow H B (p++[.left]) (H.original.level d) +
      remainingFlow H B (p++[.right]) (H.original.level d) =
        remainingFlow H B p (H.original.level d) := by
  unfold remainingFlow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let l := edgeLabel H.skeleton i
  by_cases h : p <+: labelPath H l
  · obtain ⟨u,hu,_⟩ := V.labels l h
    cases u <;> simp [← show l = edgeLabel H.skeleton i from rfl,hu,terminalNode]
  · have h' (s : FieldStep) : ¬p++[s] <+: labelPath H l :=
      fun e => h ((List.prefix_append _ _).trans e)
    simp only [← show l = edgeLabel H.skeleton i from rfl,ite_eq_right h,ite_eq_right (h' _),zero_add]

private instance leafFintype : {j : ℕ} → (T : FiniteTerminalGenealogy j) → Fintype (SpinAddress T)
  | _, .leaf => inferInstanceAs (Fintype Unit)
  | _, .advance S => leafFintype S
  | _, .fork S U =>
    @instFintypeSum _ _ (leafFintype S) (leafFintype U)

private def terminalPayoff {m j} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) (y : Records m T) (u : SpinAddress T) :=
  let f := fieldAlong R q T u x y 1
  rowEnergy R g f (spinAt (E := VectorBrownianSample m) u y) - rowPotential R g 1 f

private theorem tree_weight_flow (D : Trial) (ζ : SourceParameters)
    {k j} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H)
    (hf : ∀ i, Integrable (vertexPotentialPath D ζ H z i) (freeMeasure D))
    (S : FiniteTerminalGenealogy j) (x) (y : Records ((D.N-1)+2) S) (p)
    (V : SubtreeView H (twoProbeRow D ζ) z S x y p) :
    let R := twoProbeRow D ζ
    let q := H.original.level
    nativeTreeLogWeight R q S (z.1,x) y =
      (∑ u : SpinAddress S, terminalPayoff R z.1 q S x y u) +
        remainingFlow H (edgePrimitive D ζ H z) p (q j) := by
  let R := twoProbeRow D ζ
  let q := H.original.level
  let B := edgePrimitive D ζ H z
  dsimp only
  induction S generalizing p x with
  | leaf =>
    simp only [nativeTreeLogWeight,remainingFlow,H.original.schedule.2.1,sub_self,ite_self,
      Finset.sum_const_zero,add_zero]
    change _ = ∑ u : Unit, _
    simp only [Fintype.sum_unique,terminalPayoff,fieldAlong,rowPotential_one]
    rfl
  | @advance d S ih =>
    simp only [nativeTreeLogWeight]
    rw [ih _ y.2 _ (view_advance V),arc_eq_share D ζ hf V]
    rw [add_left_comm,flow_advance V]
    congr 1
    change (∑ u : SpinAddress S, _) = ∑ u : SpinAddress S, _
    apply Finset.sum_congr rfl
    intro u _
    unfold terminalPayoff
    rw [fieldAlong_after _ _ H.original.schedule.1 S u x y _ (H.original.level d).property.2]
    rfl
  | @fork d S U ihS ihU =>
    simp only [nativeTreeLogWeight]
    rw [ihS _ y.1 _ (view_left V),ihU _ y.2 _ (view_right V)]
    change _ = (∑ u : SpinAddress S ⊕ SpinAddress U, _) + _
    rw [Fintype.sum_sum_type,← flow_fork V,add_add_add_comm]
    rfl

private theorem vertexCharge_nonnegative (D : Trial) {v k} (T : MarkedSkeleton v k) (i) :
    0 ≤ vertexCharge D T i := by
  have hcnt : 0 < outgoingCount T i := by
    unfold outgoingCount
    rcases lt_or_eq_of_le (show T.level i ≤ 1 from (T.level i).property.2) with h | h
    · obtain ⟨j,hj,he⟩ := T.continues i h
      have hn := Finset.card_pos.mpr (show (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).Nonempty from
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,he⟩⟩)
      omega
    · obtain ⟨l,he⟩ := T.occupied i h
      have hn := Finset.card_pos.mpr (show (Finset.univ.filter (fun l => T.terminal l = i)).Nonempty from
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)
      omega
  unfold vertexCharge
  exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hcnt))
    (cdf_pos D _).le)

private theorem address_integral (D : Trial) (ζ : SourceParameters)
    {k} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H)
    (hf : ∀ i, Integrable (vertexPotentialPath D ζ H z i) (freeMeasure D)) :
    let T := H.skeleton
    let f := vertexPotentialPath D ζ H z
    (∫ a, f a.1 a.2 ∂addressMeasure D T) =
      ∑ i, (vertexCharge D T i * f i (T.level i) + ∫ r in Ioo (T.level (T.parent i))
        (T.level i), f i r ∂freeMeasure D) := by
  let f := vertexPotentialPath D ζ H z
  let F := fun (a : TreeAddress H.vertices) => f a.1 a.2
  let T := H.skeleton
  have hm : Measurable F := measurable_rowPotential_apply (measurable_twoProbeClock D ζ)
    measurable_const measurable_snd ((measurable_sourceAddressField (measurable_twoProbeClock D ζ) H).comp
      (measurable_id.prodMk measurable_const))
  let ν := fun i => (freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))
  have hmap (i) : Measurable (Prod.mk i : Level → TreeAddress H.vertices) :=
    measurable_const.prodMk measurable_id
  have hi (i) : Integrable F ((ν i).map (Prod.mk i)) :=
    (integrable_map_measure hm.aestronglyMeasurable (hmap i).aemeasurable).mpr
      (hf i).integrableOn
  have hd (i) : Integrable F (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i)) :=
    (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  dsimp only
  unfold addressMeasure
  rw [integral_finsetSum_measure (fun i _ => (hd i).add_measure (hi i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (hd i) (hi i), integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (vertexCharge_nonnegative D T i), smul_eq_mul,
    integral_map (hmap i).aemeasurable hm.aestronglyMeasurable]

private theorem outgoing_weight (v k : ℕ) (T : MarkedSkeleton v k) (w : Fin (v+1) → ℝ) :
    (∑ i, (outgoingCount T i : ℝ)*w i) =
      (∑ j, if j ≠ 0 then w (T.parent j) else 0) + ∑ l, w (T.terminal l) := by
  have hi (i) : (outgoingCount T i : ℝ)*w i =
      (∑ j, if j ≠ 0 ∧ T.parent j = i then w i else 0) +
      ∑ l, if T.terminal l = i then w i else 0 := by
    simp [outgoingCount,← Finset.sum_filter,add_mul,nsmul_eq_mul]
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = 0 <;> simp [hj]
  · rw [Finset.sum_comm]
    simp

private theorem primitive_charge_sum (D : Trial) {v k} (T : MarkedSkeleton v k)
    (f : Fin (v+1) → Level → ℝ) (hf : ∀ i, Integrable (f i) (freeMeasure D))
    (hparent : ∀ i, f i (T.level (T.parent i)) = f (T.parent i) (T.level (T.parent i))) :
    let X := fun i => f i (T.level i)
    let P := fun i t => actionPrimitive D (f i) t
    D.s * X 0 + (∑ i, (P i (T.level i) - P i (T.level (T.parent i)))) -
        (∑ l, X (T.terminal l)) =
      -(∑ i, (vertexCharge D T i * X i + ∫ r in Ioo (T.level (T.parent i)) (T.level i),
        f i r ∂freeMeasure D)) := by
  let X := fun i => f i (T.level i)
  let W := fun i => cdf D (T.level i) * X i
  let P := fun i t => actionPrimitive D (f i) t
  let C := fun i => vertexCharge D T i * X i +
    ∫ r in Ioo (T.level (T.parent i)) (T.level i), f i r ∂freeMeasure D
  let A := fun i => P i (T.level i) - P i (T.level (T.parent i))
  have hlocal (i) : A i + C i + (if i = 0 then D.s*X 0 else 0) +
      (if i ≠ 0 then W (T.parent i) else 0) = (outgoingCount T i : ℝ)*W i := by
    by_cases h : i = 0
    · subst i
      simp only [A,C,T.rootParent,sub_self,Ioo_self,Measure.restrict_empty,integral_zero_measure,
        ite_true, ne_eq, not_true_eq_false,ite_false,add_zero,zero_add,level_zero_charge,W,T.rootLevel,show ((0 : Level) : ℝ) = 0 from rfl]
      ring
    · have ht := (T.parentEarlier i h).2
      have hp : 0 < T.level i := (show (0 : Level) ≤ T.level (T.parent i) from
        (T.level _).property.1).trans_lt ht
      simp only [A,P,actionPrimitive_sub D (hf i) ht,← cdf_sub_atom hp,hparent i,
        C,X,vertexCharge,W,ite_eq_right h,ite_eq_left h,add_zero]
      ring
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hlocal i
  rw [outgoing_weight _ _ T W] at he
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  have hterm (l : Fin k) : W (T.terminal l) = X (T.terminal l) := by
    simp only [W,T.ends]
    rw [show cdf D ((1 : Level) : ℝ) = 1 from Paper.parisiCDF_eq_one_of_one_le _ le_rfl, one_mul]
  simp_rw [hterm] at he
  change D.s*X 0 + ∑ i, A i - ∑ l, X (T.terminal l) = -(∑ i, C i)
  linarith only [he]

private theorem charge_identity (D : Trial) (ζ : SourceParameters)
    {k} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H)
    (hf : ∀ i, Integrable (vertexPotentialPath D ζ H z i) (freeMeasure D)) :
    let R := twoProbeRow D ζ
    D.s * rowPotential R z.1 0 0 - Real.log (rootNormalizer R) +
      nativeTreeLogWeight R H.original.level H.original.tree (z.1,0) z.2 = sourceLogDensity D ζ H z := by
  let R := twoProbeRow D ζ
  let G := H.original
  let T := H.skeleton
  let f := vertexPotentialPath D ζ H z
  let P := fun i t => actionPrimitive D (f i) t
  let X := fun i => f i (T.level i)
  let E := fun l => rowEnergy R z.1 (fieldAlong R G.level G.tree (G.labels l) 0 z.2 1)
    (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels l) z.2)
  have hv : SubtreeView H R z G.tree 0 z.2 [] := by
    refine ⟨fun _ => rfl, fun l _ => ⟨G.labels l,rfl,fun _ _ => rfl⟩⟩
  have hh := tree_weight_flow D ζ H z hf G.tree 0 z.2 [] hv
  dsimp only at hh
  have hpar (i) : f i (T.level (T.parent i)) = X (T.parent i) := by
    dsimp only [X,f,vertexPotentialPath]
    simp only [address_field_label]
    congr 1
    exact vertex_fields_agree H R z _ _ _
      (ancestry_trans' (ancestry_parent' _ i) (exists_label_below T i).choose_spec)
      (exists_label_below T (T.parent i)).choose_spec
  have ht (l : Fin k) : terminalPayoff R z.1 G.level G.tree 0 z.2 (G.labels l) =
      E l - X (T.terminal l) := by
    change E l - rowPotential R z.1 1 (fieldAlong R G.level G.tree (G.labels l) 0 z.2 1) = E l - _
    apply congrArg (E l - ·)
    change rowPotential R z.1 1 _ = rowPotential R z.1 (T.level (T.terminal l))
      (sourceAddressField R H (T.terminal l,T.level (T.terminal l)) z)
    rw [T.ends,address_field_label]
    congr 1
    have ht := vertex_fields_agree H R z (T.terminal l) l (edgeLabel H.skeleton (T.terminal l))
      (ancestry_refl' _ _) (exists_label_below T (T.terminal l)).choose_spec
    simpa only [G,show H.skeleton.level (T.terminal l) = 1 from T.ends l] using ht
  have hpay : (∑ u : SpinAddress G.tree, terminalPayoff R z.1 G.level G.tree 0 z.2 u) =
      (∑ l, E l) - ∑ l, X (T.terminal l) := by
    rw [← G.labels.sum_comp,Finset.sum_congr rfl (fun l _ => ht l), Finset.sum_sub_distrib]
  have hflow : remainingFlow H (edgePrimitive D ζ H z) [] (G.level G.depth) =
      ∑ i, (P i (T.level i) - P i (T.level (T.parent i))) := by
    unfold remainingFlow
    rw [G.schedule.2.2]
    apply Finset.sum_congr rfl
    intro i _
    have hp := ancestry_level (ancestry_parent' T i)
    have h0 : (0 : Level) ≤ T.level (T.parent i) := (T.level _).property.1
    have h1 : T.level i ≤ 1 := (T.level i).property.2
    simp only [List.nil_prefix,ite_true]
    change P i (max (T.level (T.parent i)) (min (T.level i) 1)) -
      P i (max (T.level (T.parent i)) (min (T.level i) 0)) = _
    rw [min_eq_left h1,min_eq_right (h0.trans hp),max_eq_left h0,max_eq_right hp]
  have h0 : X 0 = rowPotential R z.1 0 0 := by
    change rowPotential R z.1 (T.level 0) (sourceAddressField R H (0,T.level 0) z) = _
    rw [T.rootLevel,sourceAddressField_zero]
  have hcharge := primitive_charge_sum D T f hf hpar
  have hI := address_integral D ζ H z hf
  change nativeTreeLogWeight R G.level G.tree (z.1,0) z.2 =
    (∑ u, terminalPayoff R _ _ _ _ _ u) + remainingFlow H _ [] (G.level G.depth) at hh
  rw [hpay,hflow] at hh
  change D.s * rowPotential R z.1 0 0 - Real.log (rootNormalizer R) +
    nativeTreeLogWeight R G.level G.tree (z.1,0) z.2 =
    ∑ l, E l - (∫ a, f a.1 a.2 ∂addressMeasure D T) - Real.log (rootNormalizer R)
  rw [hI, ← h0,hh]
  linarith only [hcharge]

private theorem source_likelihood_density (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ)
    {k} (H : HistoryTree k) :
    let R := twoProbeRow D ζ
    rawLaw R H.original.level H.original.tree =
      (referenceTreeLaw ((D.N-1)+2) k H).withDensity
        (fun z => ENNReal.ofReal (Real.exp (sourceLogDensity D ζ H z))) := by
  dsimp only
  rw [rawLaw_native_density _ (measurable_twoProbeClock D ζ) _ _ (rootNormalizer_positive D ζ hρ)]
  change (referenceTreeLaw ((D.N-1)+2) k H).withDensity _ = _
  congr 1
  funext z
  exact congrArg expDensity (charge_identity D ζ H z (vertexPotentialPath_integrable D ζ hρ H z))

private theorem likelihood_of_edge_normalization
    (h : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
      ∀ (ζ : SourceParameters) g a b x, a < b → IsProbabilityMeasure (freshEdge (twoProbeRow D ζ) g a b x)) :
    CompensatedSourceLabelledRowLikelihoodStatement := by
  intro D K tag hdom k H _ ζ
  have hρ := sourceTestDomain_pos hdom
  refine ⟨measurable_sourceLogDensity D ζ H,sourceLogDensity_exp_integrable D ζ hρ H,
    source_likelihood_density D ζ hρ H,rawLaw_probability_of_edges D ζ hρ ?_ H,
    rootNormalizer_positive D ζ hρ⟩
  intro g a b x hab
  rcases hab.eq_or_lt with rfl | hlt
  · rw [freshEdge_equal]
    infer_instance
  · exact h D K tag hdom ζ g a b x hlt

private abbrev RowState (m : ℕ) := Fin m → ℝ

private def gaussianIncrements {m : ℕ} (v : Fin m → ℝ≥0) : Measure (RowState m) :=
  Measure.pi fun i => gaussianReal 0 (v i)

private instance gaussianIncrements_prob {m : ℕ} (v : Fin m → ℝ≥0) :
    IsProbabilityMeasure (gaussianIncrements v) := by unfold gaussianIncrements; infer_instance

private def elapsedVariance {m} (R : CascadeRow m) (a b : Level) (i : Fin m) :=
  (R.clock i b - R.clock i a).toNNReal

private def evalBrownian {m} (v : Fin m → ℝ≥0) (z : VectorBrownianSample m) : RowState m :=
  fun i => Paper.canonicalBrownian (v i) (z i)

private theorem evalBrownian_law {m} (v : Fin m → ℝ≥0) :
    MeasurePreserving (evalBrownian v) (vectorBrownianMeasure m) (gaussianIncrements v) :=
  measurePreserving_pi _ _ fun i =>
    (Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval (v i)).measurePreserving
      (Paper.measurable_canonicalBrownian _)

private theorem sumIncrements_law {m} (v w : Fin m → ℝ≥0) :
    MeasurePreserving (fun p : RowState m × RowState m => p.1 + p.2)
      ((gaussianIncrements v).prod (gaussianIncrements w)) (gaussianIncrements (v+w)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
    (fun i => gaussianReal 0 (v i)) (fun i => gaussianReal 0 (w i))).symm e
  have hadd (i : Fin m) : MeasurePreserving (fun u : ℝ × ℝ => u.1+u.2)
      ((gaussianReal 0 (v i)).prod (gaussianReal 0 (w i))) (gaussianReal 0 ((v+w) i)) :=
    ⟨measurable_fst.add measurable_snd,by simpa only [Measure.conv,zero_add,Pi.add_apply] using
      (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v i) (v₂ := w i))⟩
  exact (measurePreserving_pi _ _ hadd).comp he

private def gaussianStep {m} (v : Fin m → ℝ≥0) (s : ℝ) (f : RowState m → ℝ) (x : RowState m) :=
  Real.log (∫ y, Real.exp (s * f (x+y)) ∂gaussianIncrements v) / s

private def oneNorm {m} (x : RowState m) := ∑ i, |x i|

private structure SpatialPotential {m} (f : RowState m → ℝ) : Prop where
  measurable : Measurable f
  difference : ∀ x y, |f x - f y| ≤ oneNorm (x-y)

private theorem gaussian_exp_oneNorm {m} (v : Fin m → ℝ≥0) (c : ℝ) :
    Integrable (fun y => Real.exp (c * oneNorm y)) (gaussianIncrements v) := by
  simp_rw [oneNorm,Finset.mul_sum,Real.exp_sum]
  apply Integrable.fintype_prod (f := fun _ x => Real.exp (c*|x|))
  intro i
  apply ((integrable_exp_mul_gaussianReal (μ := 0) (v := v i) c).add
    (integrable_exp_mul_gaussianReal (-c))).mono' (by fun_prop)
  apply Eventually.of_forall
  intro y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hy,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem SpatialPotential.integrable_exp {m} {f : RowState m → ℝ} (hf : SpatialPotential f)
    (v : Fin m → ℝ≥0) (s : ℝ) (hs : 0 ≤ s) (x : RowState m) :
    Integrable (fun y => Real.exp (s * f (x+y))) (gaussianIncrements v) := by
  have hm := (hf.measurable.comp ((measurable_const (a := x)).add measurable_id)).const_mul s
  apply ((gaussian_exp_oneNorm v s).const_mul (Real.exp (s*f x))).mono' hm.exp.aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  have h := hf.difference (x+y) x
  rw [add_sub_cancel_left] at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp _ ≤ Real.exp _ * Real.exp _
  rw [← Real.exp_add,← mul_add, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hs
  change f (x+y) ≤ f x + oneNorm y
  linarith [le_abs_self (f (x+y)-f x)]

private theorem pos_exp_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable (fun y => Real.exp (f y)) P) :
    0 < ∫ y, Real.exp (f y) ∂P := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hf]
  simp [Function.support]

private theorem exp_gaussianStep {m} {f : RowState m → ℝ} (hf : SpatialPotential f)
    (v : Fin m → ℝ≥0) {s : ℝ} (hs : 0 < s) (x : RowState m) :
    Real.exp (s * gaussianStep v s f x) = ∫ y, Real.exp (s * f (x+y)) ∂gaussianIncrements v := by
  rw [gaussianStep,mul_div_cancel₀ _ hs.ne',Real.exp_log (pos_exp_int (hf.integrable_exp _ _ hs.le _))]

private theorem gaussianStep_compare {m} {f g : RowState m → ℝ} (hf : SpatialPotential f)
    (hg : SpatialPotential g) (v : Fin m → ℝ≥0) {s : ℝ} (hs : 0 < s)
    (x x' : RowState m) (C : ℝ) (h : ∀ y, f (x+y) ≤ C+g (x'+y)) :
    gaussianStep v s f x ≤ C + gaussianStep v s g x' := by
  apply (le_of_mul_le_mul_left (a := s) _ hs)
  apply Real.exp_le_exp.mp
  rw [exp_gaussianStep hf _ hs, mul_add,Real.exp_add,exp_gaussianStep hg _ hs,← integral_const_mul]
  exact integral_mono (hf.integrable_exp _ _ hs.le _) ((hg.integrable_exp _ _ hs.le _).const_mul _)
    fun y => by
      rw [← Real.exp_add,← mul_add, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (h y) hs.le

private theorem SpatialPotential.step {m} {f : RowState m → ℝ} (hf : SpatialPotential f)
    (v : Fin m → ℝ≥0) {s : ℝ} (hs : 0 < s) : SpatialPotential (gaussianStep v s f) := by
  constructor
  · have h := ((hf.measurable.comp (measurable_fst.add measurable_snd)).const_mul s).exp
    exact ((h.stronglyMeasurable.integral_prod_right' (ν := gaussianIncrements v)).measurable.log).div_const _
  · have h (x y : RowState m) :
        gaussianStep v s f x ≤ oneNorm (x-y) + gaussianStep v s f y := by
      apply gaussianStep_compare hf hf _ hs
      intro z
      have hh := hf.difference (x+z) (y+z)
      rw [add_sub_add_right_eq_sub] at hh
      linarith [le_abs_self (f (x+z)-f (y+z))]
    intro x y
    have hn : oneNorm (y-x) = oneNorm (x-y) := by simp [oneNorm,abs_sub_comm]
    have hy := h y x
    rw [hn] at hy
    exact abs_le.mpr ⟨by linarith,by linarith [h x y]⟩

private theorem gaussianStep_mono {m} {f g : RowState m → ℝ} (hf : SpatialPotential f)
    (hg : SpatialPotential g) (v : Fin m → ℝ≥0) {s : ℝ} (hs : 0 < s) (h : ∀ y, f y ≤ g y) (x) :
    gaussianStep v s f x ≤ gaussianStep v s g x := by
  simpa only [zero_add] using gaussianStep_compare hf hg v hs x x 0 (fun y => by simpa only [zero_add] using h (x+y))

private theorem gaussianStep_mass_mono {m} {f : RowState m → ℝ} (hf : SpatialPotential f)
    (v : Fin m → ℝ≥0) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x) :
    gaussianStep v s f x ≤ gaussianStep v t f x :=
  tilt_mass_mono hs hst (hf.integrable_exp _ _ hs.le _) (hf.integrable_exp _ _ (hs.le.trans hst) _)

private theorem gaussianStep_join {m} {f : RowState m → ℝ} (hf : SpatialPotential f)
    (v w : Fin m → ℝ≥0) {s : ℝ} (hs : 0 < s) (x : RowState m) :
    gaussianStep v s (gaussianStep w s f) x = gaussianStep (v+w) s f x := by
  apply (mul_right_injective₀ hs.ne')
  apply Real.exp_injective
  rw [exp_gaussianStep (hf.step _ hs) _ hs,exp_gaussianStep hf _ hs]
  simp_rw [exp_gaussianStep hf _ hs]
  let F := fun y => Real.exp (s * f (x+y))
  have hF := hf.integrable_exp (v+w) s hs.le x
  have hh := (sumIncrements_law v w).hasLaw
  have hprod := hh.integrable_comp hF
  have hval := hh.integral_comp hF.aestronglyMeasurable
  rw [integral_prod _ hprod] at hval
  simpa only [Function.comp_apply,add_assoc] using hval

private theorem elapsed_add {m} {R : CascadeRow m} (hR : ∀ i, Monotone (R.clock i))
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) :
    elapsedVariance R a b + elapsedVariance R b c = elapsedVariance R a c := by
  funext i
  apply NNReal.eq
  simp only [Pi.add_apply,NNReal.coe_add,elapsedVariance,Real.coe_toNNReal _
    (sub_nonneg.mpr (hR i hab)),Real.coe_toNNReal _ (sub_nonneg.mpr (hR i hbc)),
    Real.coe_toNNReal _ (sub_nonneg.mpr (hR i (hab.trans hbc)))]
  ring

private theorem logPartition_spatial {m} (R : CascadeRow m) (g : Couplings m) :
    SpatialPotential (fun x => Real.log (rowPartition R g x)) := by
  have h (x y : RowState m) (σ : Configuration m) :
      rowEnergy R g x σ ≤ oneNorm (x-y) + rowEnergy R g y σ := by
    have hh (i : Fin m) : x i * Paper.spinSign (σ i) - y i * Paper.spinSign (σ i) ≤ |x i-y i| := by
      rw [← sub_mul]
      simpa only [abs_mul, Paper.abs_spinSign,mul_one] using le_abs_self ((x i - y i) * Paper.spinSign (σ i))
    have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)
    unfold rowEnergy oneNorm
    rw [Finset.sum_sub_distrib] at he
    simp only [Pi.sub_apply]
    linarith only [he]
  have hh (x y : RowState m) : Real.log (rowPartition R g x) ≤ oneNorm (x-y) + Real.log (rowPartition R g y) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (rowPartition_pos _ _ _), Real.exp_add,Real.exp_log (rowPartition_pos _ _ _)]
    unfold rowPartition
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (h x y σ)
  constructor
  · exact (Finset.measurable_sum _ fun σ _ =>
      (measurable_rowEnergy R measurable_const measurable_id (measurable_const (a := σ))).exp).log
  · intro x y
    have hy := hh y x
    have hn : oneNorm (y-x) = oneNorm (x-y) := by simp [oneNorm,abs_sub_comm]
    rw [hn] at hy
    exact abs_le.mpr ⟨by linarith,by linarith [hh x y]⟩

private theorem grid_step {m} {R : CascadeRow m} (hR : ∀ i, Measurable (R.clock i))
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) (g : Couplings m) (a : Level) (n j : ℕ) :
    let l := rowGrid a n (j+1)
    let r := rowGrid a n j
    gridPotential R g a n (j+1) = gaussianStep (elapsedVariance R l r)
      (Paper.parisiCDF R.μ l) (gridPotential R g a n j) := by
  intro l r
  funext x
  let s := Paper.parisiCDF R.μ l
  have hF : Measurable (fun y : RowState m => Real.exp (s*gridPotential R g a n j (x+y))) :=
    (((measurable_gridPotential hR n j).comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.add measurable_id)))).const_mul s).exp
  rw [gridPotential]
  change (if s = 0 then _ else _) = _
  rw [ite_eq_right (hm l).ne']
  unfold gaussianStep
  congr 2
  exact (evalBrownian_law (elapsedVariance R l r)).hasLaw.integral_comp hF.aestronglyMeasurable

private theorem grid_spatial {m} {R : CascadeRow m} (hR : ∀ i, Measurable (R.clock i))
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) (g : Couplings m) (a : Level) (n j : ℕ) :
    SpatialPotential (gridPotential R g a n j) := by
  induction j with
  | zero => exact logPartition_spatial R g
  | succ j ih =>
    rw [grid_step hR hm]
    exact ih.step _ (hm _)

private theorem rowGrid_double (a : Level) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    rowGrid a (2*n) (2*j) = rowGrid a n j := by
  unfold rowGrid
  congr 2
  push_cast
  field_simp

private theorem grid_refinement {m} {R : CascadeRow m} (hR : ∀ i, Measurable (R.clock i))
    (hRm : ∀ i, Monotone (R.clock i)) (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a)
    (g : Couplings m) (a : Level) {n : ℕ} (hn : 0 < n) (j : ℕ) (x : RowState m) :
    gridPotential R g a n j x ≤ gridPotential R g a (2*n) (2*j) x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    let p := rowGrid a n (j+1)
    let u := rowGrid a (2*n) (2*j+1)
    let r := rowGrid a n j
    let s := Paper.parisiCDF R.μ p
    let t := Paper.parisiCDF R.μ u
    let v := elapsedVariance R p u
    let w := elapsedVariance R u r
    let F := gridPotential R g a n j
    let G := gridPotential R g a (2*n) (2*j)
    have hp : rowGrid a (2*n) (2*j+1+1) = p := by
      rw [show 2*j+1+1=2*(j+1) by omega,rowGrid_double a hn]
    have h₁ : p ≤ u := hp ▸ rowGrid_antitone a (2*n) (Nat.le_succ (2*j+1))
    have h₂ : u ≤ r := by
      change u ≤ rowGrid a n j
      rw [← rowGrid_double a hn j]
      exact rowGrid_antitone a (2*n) (Nat.le_succ (2*j))
    have hst : s ≤ t := Paper.parisiCDF_monotone R.μ h₁
    have hF := grid_spatial hR hm g a n j
    have hG := grid_spatial hR hm g a (2*n) (2*j)
    rw [show 2*(j+1) = 2*j+1+1 by omega,grid_step hR hm g a n j,
      grid_step hR hm g a (2*n) (2*j+1),grid_step hR hm g a (2*n) (2*j),hp,rowGrid_double a hn]
    change gaussianStep (elapsedVariance R p r) s F x ≤ gaussianStep v s (gaussianStep w t G) x
    rw [← elapsed_add hRm h₁ h₂,← gaussianStep_join hF v w (hm p)]
    apply gaussianStep_mono (hF.step w (hm p)) (hG.step w (hm u)) _ (hm p)
    intro y
    exact (gaussianStep_mono hF hG w (hm p) ih y).trans
      (gaussianStep_mass_mono hG w (hm p) hst y)

private theorem grid_tendsto {m} {R : CascadeRow m} (hR : ∀ i, Measurable (R.clock i))
    (hRm : ∀ i, Monotone (R.clock i)) (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a)
    (g : Couplings m) (a : Level) (x : RowState m) :
    Tendsto (fun n : ℕ => gridPotential R g a (2^n) (2^n) x) atTop (𝓝 (rowPotential R g a x)) := by
  let u := fun n : ℕ => gridPotential R g a (2^n) (2^n) x
  have hmono : Monotone u := monotone_nat_of_le_succ fun n => by
    simpa only [u,pow_succ',Nat.mul_comm _ 2] using
      grid_refinement hR hRm hm g a (show 0 < (2:ℕ)^n by positivity) (2^n) x
  have hb : BddAbove (Set.range u) := by
    refine ⟨Real.log (Real.exp (rowVarianceBound R) * rowPartition R g x), ?_⟩
    rintro _ ⟨n,rfl⟩
    apply Real.le_log_iff_exp_le (mul_pos (Real.exp_pos _) (rowPartition_pos _ _ _)) |>.mpr
    apply (rowGrid_exp_bound R hRm hR hm g a (2^n) (2^n) x).2.trans
    apply mul_le_mul_of_nonneg_right _ (rowPartition_pos _ _ _).le
    apply Real.exp_le_exp.mpr
    exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (sub_le_sub_left
      (hRm i (show (0 : Level) ≤ rowGrid a (2^n) (2^n) from (rowGrid _ _ _).property.1)) _) (by norm_num)
  have hc := tendsto_atTop_ciSup hmono hb
  change Tendsto u atTop (𝓝 (limUnder atTop u))
  rwa [hc.limUnder_eq]

private theorem gaussianStep_zero {m} (s : ℝ) (hs : 0 < s) (f : RowState m → ℝ) (x : RowState m) :
    gaussianStep 0 s f x = f x := by
  have hp : gaussianIncrements (0 : Fin m → ℝ≥0) = Measure.dirac 0 := by
    rw [← (evalBrownian_law (0 : Fin m → ℝ≥0)).map_eq]
    have he : evalBrownian (0 : Fin m → ℝ≥0) = fun _ => 0 := by funext z i; simp [evalBrownian]
    simp [he]
  simp [gaussianStep,hp,hs.ne']

private theorem variance_same {m} (R : CascadeRow m) (a : Level) : elapsedVariance R a a = 0 := by
  funext i
  simp [elapsedVariance]

private def finiteTail {m} (R : CascadeRow m) (g : Couplings m) :
    List Level → Level → RowState m → ℝ
  | [], a => gaussianStep (elapsedVariance R a 1) (Paper.parisiCDF R.μ a)
      (fun x => Real.log (rowPartition R g x))
  | b::bs, a => gaussianStep (elapsedVariance R a b) (Paper.parisiCDF R.μ a)
      (finiteTail R g bs b)

private theorem tail_spatial {m} (R : CascadeRow m) (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a)
    (g : Couplings m) (xs : List Level) (a : Level) : SpatialPotential (finiteTail R g xs a) := by
  induction xs generalizing a with
  | nil => exact (logPartition_spatial R g).step _ (hm a)
  | cons b bs ih => exact (ih b).step _ (hm a)

private theorem step_insertion {m} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) {f : RowState m → ℝ} (hf : SpatialPotential f)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : RowState m) :
    gaussianStep (elapsedVariance R a c) (Paper.parisiCDF R.μ a) f x ≤
      gaussianStep (elapsedVariance R a b) (Paper.parisiCDF R.μ a)
        (gaussianStep (elapsedVariance R b c) (Paper.parisiCDF R.μ b) f) x := by
  rw [← elapsed_add hR hab hbc, ← gaussianStep_join hf _ _ (hm a)]
  exact gaussianStep_mono (hf.step _ (hm a)) (hf.step _ (hm b)) _ (hm a)
    (gaussianStep_mass_mono hf _ (hm a) (Paper.parisiCDF_monotone R.μ hab)) x

private theorem tail_insert {m} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) (g : Couplings m) (xs : List Level)
    {a b : Level} (hab : a ≤ b) (hbs : ∀ t ∈ xs, b ≤ t) (x : RowState m) :
    finiteTail R g xs a x ≤ finiteTail R g (b::xs) a x := by
  cases xs with
  | nil => exact step_insertion R hR hm (logPartition_spatial R g) hab b.property.2 x
  | cons c cs =>
    exact step_insertion R hR hm (tail_spatial _ hm _ cs c) hab (hbs c (by simp)) x

private theorem tail_refines {m} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) (g : Couplings m)
    (a : Level) (xs ys : List Level)
    (hx : (a::xs).Pairwise (· ≤ ·)) (hy : (a::ys).Pairwise (· ≤ ·)) (hsub : xs ⊆ a::ys)
    (x : RowState m) : finiteTail R g xs a x ≤ finiteTail R g ys a x := by
  suffices aux : ∀ (N : ℕ) (a : Level) (xs ys : List Level), xs.length+ys.length ≤ N →
      (a::xs).Pairwise (· ≤ ·) → (a::ys).Pairwise (· ≤ ·) → xs ⊆ a::ys →
      ∀ x, finiteTail R g xs a x ≤ finiteTail R g ys a x from
    aux _ a xs ys le_rfl hx hy hsub x
  intro N
  induction N with
  | zero =>
    intro a xs ys hlen hx hy hsub x
    have hx' : xs.length = 0 := by omega
    have hy' : ys.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hx',List.length_eq_zero_iff.mp hy']
  | succ N ih =>
    intro a xs ys hlen hx hy hsub x
    cases xs with
    | nil =>
      cases ys with
      | nil => exact le_rfl
      | cons b bs =>
        apply (tail_insert _ hR hm g [] ((List.pairwise_cons.mp hy).1 b List.mem_cons_self) (by simp) x).trans
        apply gaussianStep_mono (tail_spatial _ hm g [] b) (tail_spatial _ hm g bs b) _ (hm a)
        exact ih b [] bs (by simp only [List.length_cons,List.length_nil] at hlen ⊢; omega) (by simp) hy.tail (by simp)
    | cons c cs =>
      by_cases hc : c = a
      · subst c
        rw [finiteTail,variance_same,gaussianStep_zero _ (hm a)]
        apply ih a cs ys (by simp only [List.length_cons] at hlen ⊢; omega) hx.tail hy (fun _ h => hsub (List.mem_cons_of_mem _ h)) x
      have hc' : c ∈ ys := (List.mem_cons.mp (hsub List.mem_cons_self)).resolve_left hc
      cases ys with
      | nil => simp at hc'
      | cons b bs =>
        have hab : a ≤ b := (List.pairwise_cons.mp hy).1 b List.mem_cons_self
        rcases List.mem_cons.mp hc' with he | hcs
        · subst c
          apply gaussianStep_mono (tail_spatial _ hm _ cs b) (tail_spatial _ hm _ bs b) _ (hm a)
          apply ih b cs bs (by simp only [List.length_cons] at hlen ⊢; omega) hx.tail hy.tail
          intro t ht
          rcases List.mem_cons.mp (hsub (List.mem_cons_of_mem _ ht)) with rfl | hb
          · exact (hc (le_antisymm ((List.pairwise_cons.mp (List.pairwise_cons.mp hx).2).1 _ ht) hab)).elim
          · exact hb
        · have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hy).2).1 _ hcs
          have hbxs : ∀ t ∈ c::cs, b ≤ t := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hbc
            · exact hbc.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp hx).2).1 _ ht)
          apply (tail_insert R hR hm g (c::cs) hab hbxs x).trans
          apply gaussianStep_mono (tail_spatial _ hm _ (c::cs) b) (tail_spatial _ hm _ bs b) _ (hm a)
          apply ih b (c::cs) bs (by simp only [List.length_cons] at hlen ⊢; omega) (List.pairwise_cons.mpr ⟨hbxs,hx.tail⟩) hy.tail
          intro t ht
          rcases List.mem_cons.mp (hsub ht) with heq | hh
          · subst t
            have hca : c ≤ a := by
              rcases List.mem_cons.mp ht with he | ht
              · exact he.ge
              · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hx).2).1 _ ht
            exact (hc (le_antisymm hca ((List.pairwise_cons.mp hx).1 c List.mem_cons_self))).elim
          · exact hh

private def meshTail (a : Level) (n : ℕ) : ℕ → List Level
  | 0 => []
  | j+1 => rowGrid a n j :: meshTail a n j

private theorem meshTail_mem (a : Level) (n j : ℕ) (t : Level) :
    t ∈ meshTail a n j ↔ ∃ l < j, rowGrid a n l = t := by
  induction j with
  | zero => simp [meshTail]
  | succ j ih =>
    rw [meshTail,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨l,hl,rfl⟩)
      · exact ⟨_,Nat.lt_succ_self _,rfl⟩
      · exact ⟨l,by omega,rfl⟩
    · rintro ⟨l,hl,rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h | rfl
      · exact Or.inr ⟨l,h,rfl⟩
      · exact Or.inl rfl

private theorem meshTail_sorted (a : Level) (n j : ℕ) :
    ((rowGrid a n j)::meshTail a n j).Pairwise (· ≤ ·) := by
  induction j with
  | zero => simp [meshTail]
  | succ j ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro t ht
    obtain ⟨l,hl,rfl⟩ := (meshTail_mem _ _ _ _).mp ht
    exact rowGrid_antitone a n hl.le

private theorem meshTail_value {m} (R : CascadeRow m) (hR : ∀ i, Measurable (R.clock i))
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) (g : Couplings m) (a : Level) (n j : ℕ) :
    finiteTail R g (meshTail a n j) (rowGrid a n j) = gridPotential R g a n j := by
  induction j with
  | zero =>
    funext x
    rw [meshTail, rowGrid_zero,finiteTail,variance_same,gaussianStep_zero _ (hm 1)]
    rfl
  | succ j ih => rw [grid_step hR hm,meshTail,finiteTail,ih]

private def upperIndex (a t : Level) (n : ℕ) : ℕ :=
  ⌊(1-(t:ℝ))/(1-(a:ℝ))*n⌋₊

private theorem upperIndex_le {a t : Level} (ha : a < 1) (hat : a ≤ t) (n : ℕ) :
    upperIndex a t n ≤ n := by
  apply Nat.floor_le_of_le
  have h : (1-(t:ℝ))/(1-(a:ℝ)) ≤ 1 := (div_le_one (sub_pos.mpr (show (a:ℝ)<1 from ha))).mpr (sub_le_sub_left (show (a:ℝ) ≤ t from hat) _)
  exact mul_le_of_le_one_left (Nat.cast_nonneg n) h

private theorem upperIndex_self {a : Level} (ha : a < 1) (n : ℕ) : upperIndex a a n = n := by
  simp [upperIndex, (sub_pos.mpr (show (a:ℝ)<1 from ha)).ne']

private theorem upperIndex_anti {a : Level} (ha : a < 1) (n : ℕ) : Antitone (upperIndex a · n) := by
  intro b c h
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub_left (show (b:ℝ) ≤ c from h) _)
    (sub_nonneg.mpr (show (a:ℝ) ≤ 1 from ha.le))) (Nat.cast_nonneg _)

private theorem rowGrid_val (a : Level) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (rowGrid a n j : ℝ) = 1 - (1-(a:ℝ))*j/n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 := sub_nonneg.mpr a.property.2
  unfold rowGrid
  suffices h : 1 - (1-(a:ℝ))*j/n ∈ Icc (0:ℝ) 1 by exact congrArg Subtype.val (projIcc_of_mem _ h)
  constructor
  · have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j : ℝ) ≤ n) h0
    have h1 : (1-(a:ℝ)) ≤ 1 := by linarith [a.property.1]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hn').mpr
    exact hh.trans (mul_le_mul_of_nonneg_right h1 hn'.le)
  · exact sub_le_self _ (div_nonneg (mul_nonneg h0 (Nat.cast_nonneg _)) hn'.le)

private theorem rowGrid_end (a : Level) {n : ℕ} (hn : 0 < n) : rowGrid a n n = a := by
  apply Subtype.ext
  rw [rowGrid_val a hn le_rfl,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']
  ring

private def upperNode (a t : Level) (n : ℕ) := rowGrid a n (upperIndex a t n)

private theorem upperNode_bounds {a t : Level} (ha : a < 1) (hat : a ≤ t)
    {n : ℕ} (hn : 0 < n) :
    t ≤ upperNode a t n ∧ (upperNode a t n : ℝ) ≤ (t:ℝ)+1/n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha' : 0 < 1-(a:ℝ) := sub_pos.mpr ha
  have hz : 0 ≤ (1-(t:ℝ))/(1-(a:ℝ))*n := by positivity [sub_nonneg.mpr t.property.2]
  have hl := Nat.floor_le hz
  have hr := (Nat.lt_floor_add_one ((1-(t:ℝ))/(1-(a:ℝ))*n)).le
  change (upperIndex a t n : ℝ) ≤ _ at hl
  change _ ≤ (upperIndex a t n : ℝ)+1 at hr
  have he : ((1-(t:ℝ))/(1-(a:ℝ))*n)*(1-(a:ℝ)) = (1-(t:ℝ))*n := by field_simp
  have h₁ := mul_le_mul_of_nonneg_right hl ha'.le
  have h₂ := mul_le_mul_of_nonneg_right hr ha'.le
  rw [he] at h₁ h₂
  change (t : ℝ) ≤ (upperNode a t n : ℝ) ∧ _
  rw [upperNode,rowGrid_val a hn (upperIndex_le ha hat n)]
  constructor <;> field_simp <;> nlinarith [a.property.1]

private theorem upperNode_tendsto {a t : Level} (ha : a < 1) (hat : a ≤ t) :
    Tendsto (fun n : ℕ => upperNode a t (2^n)) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  have hmesh : Tendsto (fun n : ℕ => (1 : ℝ)/(↑((2 : ℕ)^n) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hmesh)
    (.of_forall fun n => (show (t:ℝ) ≤ (upperNode a t (2^n):ℝ) from (upperNode_bounds ha hat (n := 2^n) (by positivity)).1))
    (.of_forall fun n => (upperNode_bounds ha hat (n := 2^n) (by positivity)).2)

private theorem statewise_tendsto {m} {f : ℕ → RowState m → ℝ} {F : RowState m → ℝ}
    (hf : ∀ n, SpatialPotential (f n)) (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    {x : ℕ → RowState m} {x₀ : RowState m} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (F x₀)) := by
  have hc : Continuous (oneNorm (m := m)) := by unfold oneNorm; fun_prop
  have hz : Tendsto (fun n => oneNorm (x n-x₀)) atTop (𝓝 0) := by
    simpa [Function.comp_def,oneNorm] using (hc.tendsto (x₀-x₀)).comp (hx.sub_const x₀)
  have hh (n : ℕ) := abs_le.mp ((hf n).difference (x n) x₀)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (h x₀).sub hz)
    (by simpa only [add_zero] using (h x₀).add hz)
    (fun n => by linarith [(hh n).1]) (fun n => by linarith [(hh n).2])

private def scaleState {m} (v : Fin m → ℝ≥0) (y : RowState m) : RowState m :=
  fun i => Real.sqrt (v i : ℝ) * y i

private theorem scaleState_law {m} (v : Fin m → ℝ≥0) :
    MeasurePreserving (scaleState v) (gaussianIncrements 1) (gaussianIncrements v) := by
  apply measurePreserving_pi
  intro i
  refine ⟨measurable_const.mul measurable_id,?_⟩
  change (gaussianReal 0 1).map (fun y => Real.sqrt (v i : ℝ) * y) = _
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt (v i).coe_nonneg]

private theorem gaussianStep_tendsto {m} {f : ℕ → RowState m → ℝ} {F : RowState m → ℝ}
    (hf : ∀ n, SpatialPotential (f n)) (hF : SpatialPotential F)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    {v : ℕ → Fin m → ℝ≥0} {v₀ : Fin m → ℝ≥0} (hv : ∀ i, Tendsto (v · i) atTop (𝓝 (v₀ i)))
    {s : ℕ → ℝ} {s₀ : ℝ} (hs : ∀ n, s n ∈ Ioc (0:ℝ) 1) (hs₀ : 0 < s₀)
    (hsl : Tendsto s atTop (𝓝 s₀)) (x : RowState m) :
    Tendsto (fun n => gaussianStep (v n) (s n) (f n) x) atTop (𝓝 (gaussianStep v₀ s₀ F x)) := by
  let P := gaussianIncrements (1 : Fin m → ℝ≥0)
  let Z := fun (n : ℕ) (y : RowState m) => Real.exp (s n * f n (x+scaleState (v n) y))
  let Z₀ := fun y => Real.exp (s₀ * F (x+scaleState v₀ y))
  have hval (w : Fin m → ℝ≥0) (g : RowState m → ℝ) (hg : SpatialPotential g) (a : ℝ) :
      gaussianStep w a g x = Real.log (∫ y, Real.exp (a*g (x+scaleState w y)) ∂P) / a := by
    rw [gaussianStep]
    congr 2
    exact ((scaleState_law w).hasLaw.integral_comp
      (((hg.measurable.comp ((measurable_const (a := x)).add measurable_id)).const_mul a).exp.aestronglyMeasurable)).symm
  have hlim (y : RowState m) : Tendsto (Z · y) atTop (𝓝 (Z₀ y)) := by
    apply (Real.continuous_exp.tendsto _).comp (hsl.mul (statewise_tendsto hf h (x := fun n => x+scaleState (v n) y) (x₀ := x+scaleState v₀ y) ?_))
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.add (((Real.continuous_sqrt.tendsto _).comp
      ((NNReal.continuous_coe.tendsto _).comp (hv i))).mul_const (y i))
  obtain ⟨B,hB⟩ := (h x).abs.bddAbove_range
  have hb (n) : |f n x| ≤ B := hB ⟨n,rfl⟩
  have hBn := (abs_nonneg _).trans (hb 0)
  have hvb (i) := ((Real.continuous_sqrt.tendsto _).comp
    ((NNReal.continuous_coe.tendsto _).comp (hv i))).bddAbove_range
  choose V hV using hvb
  have hVn (i) : 0 ≤ V i := (Real.sqrt_nonneg _).trans (hV i ⟨0,rfl⟩)
  let C := ∑ i, V i
  have hnorm (n : ℕ) (y : RowState m) : oneNorm (scaleState (v n) y) ≤ C*oneNorm y := by
    unfold oneNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change |Real.sqrt _ * y i| ≤ _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hV i ⟨n,rfl⟩).trans
      (Finset.single_le_sum (f := V) (fun j _ => hVn j) (Finset.mem_univ i))) (abs_nonneg _)
  have hpos : 0 < ∫ y, Z₀ y ∂P := pos_exp_int ((scaleState_law v₀).hasLaw.integrable_comp
    (hF.integrable_exp v₀ s₀ hs₀.le x))
  have hi : Tendsto (fun n => ∫ y, Z n y ∂P) atTop (𝓝 (∫ y, Z₀ y ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => Real.exp B * Real.exp (C*oneNorm y))
    · intro n
      exact ((scaleState_law (v n)).hasLaw.integrable_comp ((hf n).integrable_exp _ _ (hs n).1.le x)).aestronglyMeasurable
    · exact (gaussian_exp_oneNorm _ C).const_mul _
    · intro n
      apply Eventually.of_forall
      intro y
      simp only [Z,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
      have hdiff := (hf n).difference (x+scaleState (v n) y) x
      rw [add_sub_cancel_left] at hdiff
      have hu : f n (x+scaleState (v n) y) ≤ B+C*oneNorm y := by
        linarith [hnorm n y,le_abs_self (f n (x+scaleState (v n) y)-f n x),
          (le_abs_self _).trans (hb n)]
      rcases le_total 0 (f n (x+scaleState (v n) y)) with hsign | hsign
      · exact (mul_le_of_le_one_left hsign (hs n).2).trans hu
      · exact (mul_nonpos_of_nonneg_of_nonpos (hs n).1.le hsign).trans
          (add_nonneg hBn ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hnorm n y)))
    · exact .of_forall hlim
  simp_rw [hval _ _ (hf _) _,hval _ _ hF _]
  exact (hi.log hpos.ne').div hsl hs₀.ne'

private theorem mass_right_limit (μ : Paper.ParisiMeasure) {x : ℕ → Level} {a : Level}
    (hx : Tendsto x atTop (𝓝 a)) (ha : ∀ n, a ≤ x n) :
    Tendsto (fun n => Paper.parisiCDF μ (x n)) atTop (𝓝 (Paper.parisiCDF μ a)) :=
  (FRSB.parisiCDF_right_continuous μ _).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtype_val.tendsto _).comp hx,.of_forall ha⟩)

private theorem rounded_tail_limit {m} (R : CascadeRow m)
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) (g : Couplings m) (L : List Level)
    (r : ℕ → Level → Level) (hr : ∀ n t, t ≤ r n t) (hlim : ∀ t, Tendsto (r · t) atTop (𝓝 t))
    (hclock : ∀ i t, Tendsto (fun n => R.clock i (r n t)) atTop (𝓝 (R.clock i t))) (a : Level)
    (x : RowState m) :
    Tendsto (fun n => finiteTail R g (L.map (r n)) (r n a) x) atTop (𝓝 (finiteTail R g L a x)) := by
  have hm' (t : Level) (n : ℕ) : Paper.parisiCDF R.μ (r n t) ∈ Ioc (0:ℝ) 1 :=
    ⟨hm _, Paper.parisiCDF_le_one _ _⟩
  induction L generalizing a x with
  | nil =>
    apply gaussianStep_tendsto (fun _ => logPartition_spatial R g) (logPartition_spatial R g)
      (fun _ => tendsto_const_nhds) _ (hm' a) (hm a) (mass_right_limit _ (hlim a) (hr · a))
    intro i
    exact (continuous_real_toNNReal.tendsto _).comp (tendsto_const_nhds.sub (hclock i a))
  | cons b bs ih =>
    apply gaussianStep_tendsto (fun n => tail_spatial R hm g (bs.map (r n)) (r n b))
      (tail_spatial R hm g bs b) (ih b) _ (hm' a) (hm a) (mass_right_limit _ (hlim a) (hr · a))
    intro i
    exact (continuous_real_toNNReal.tendsto _).comp ((hclock i b).sub (hclock i a))

private theorem extendedMean_from_right (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (hq₀ : 0 < q) {t : ℕ → Level} (ht : Tendsto t atTop (𝓝 q)) (hqt : ∀ n, q ≤ t n) :
    Tendsto (fun n => extendedMean D (t n)) atTop (𝓝 (extendedMean D q)) := by
  let A := clockAnchors D
  have hA : IsClosed A := anchors_closed D
  have htop : (1:ℝ) ∈ A := Or.inr (by simp)
  have hbot : (0:ℝ) ∈ A := Or.inr (by simp)
  have ht' := (continuous_subtype_val.tendsto q).comp ht
  rcases (show q ≤ 1 from q.property.2).eq_or_lt with hq | hq
  · have he n : t n = q := le_antisymm ((t n).property.2.trans hq.ge) (hqt n)
    simp only [he]
    exact tendsto_const_nhds
  have hanchor (v : Level) (hv : (v:ℝ) ∈ A) (hv₀ : 0 < v) (hv₁ : v < 1) :
      extendedMean D v = expectedSelfOverlap D v := by
    rw [extendedMean,ite_eq_left (show (v:ℝ) ∈ clockAnchors D from hv)]
    simp only [anchorMean,
      ite_eq_right (show (v:ℝ) ≠ 1 from (show (v:ℝ) < 1 from hv₁).ne),ite_eq_right (show (v:ℝ) ≠ 0 from (show 0 < (v:ℝ) from hv₀).ne'),
      projIcc_val]
  by_cases hacc : ∀ ε : ℝ, 0 < ε → ∃ y ∈ A, (q:ℝ) < y ∧ y < q+ε
  · have hqA : (q:ℝ) ∈ A := by
      rw [← hA.closure_eq,Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y,hy,hy₁,hy₂⟩ := hacc ε hε
      exact ⟨y,hy,by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy₁.le)]; linarith⟩
    have hqval := hanchor q hqA hq₀ hq
    have hmono := extendedMean_monotone D hρ
    have hc : Continuous (expectedSelfOverlap D) :=
      QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := q)) ε hε
    obtain ⟨y,hy,hy₁,hy₂⟩ := hacc (min δ (1-q)) (lt_min hδ (sub_pos.mpr hq))
    let v : Level := ⟨y,anchors_bounds D hy⟩
    have hv₁ : v < 1 := by change y < 1; linarith [min_le_right δ (1-(q:ℝ))]
    have hvq : q < v := hy₁
    have hvd : dist v q < δ := by
      change |y-(q:ℝ)| < δ
      rw [abs_of_pos (sub_pos.mpr hy₁)]
      linarith [min_le_left δ (1-(q:ℝ))]
    have hvval := hanchor v hy (hq₀.trans hvq) hv₁
    have hh := hclose hvd
    rw [Real.dist_eq] at hh
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 v hvq)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hmono (hqt n)))]
    have hu := hmono (hN n hn).le
    rw [hvval] at hu
    rw [hqval]
    linarith [(abs_lt.mp hh).2]
  · push Not at hacc
    obtain ⟨ε,hε,hgap⟩ := hacc
    let x : ℝ := q
    let l := sSup (A ∩ Iic x)
    let r := sInf (A ∩ Ioi x)
    have hnon : (A ∩ Ioi x).Nonempty := ⟨1,htop,hq⟩
    have hxr : x < r := by
      apply (lt_add_of_pos_right x hε).trans_le
      apply le_csInf hnon
      intro y hy
      exact hgap y hy.1 hy.2
    have hlsets {y : ℝ} (hxy : x ≤ y) (hyr : y < r) : A ∩ Iic y = A ∩ Iic x := by
      ext z
      constructor
      · rintro ⟨hz,hzy⟩
        refine ⟨hz, le_of_not_gt (fun hxz => hyr.not_ge ?_)⟩
        exact (csInf_le (show BddBelow (A ∩ Ioi x) from ⟨x,fun _ h => h.2.le⟩) ⟨hz,hxz⟩).trans hzy
      · exact fun h => ⟨h.1,h.2.trans hxy⟩
    have hrsets {y : ℝ} (hxy : x ≤ y) (hyr : y < r) (hy : y ∉ A) : A ∩ Ici y = A ∩ Ioi x := by
      ext z
      constructor
      · rintro ⟨hz,hyz⟩
        exact ⟨hz,hxy.trans_lt (hyz.lt_of_ne (fun h => hy (h ▸ hz)))⟩
      · rintro ⟨hz,hxz⟩
        exact ⟨hz,hyr.le.trans (csInf_le (show BddBelow (A ∩ Ioi x) from ⟨x,fun _ h => h.2.le⟩) ⟨hz,hxz⟩)⟩
    let affine := fun y : ℝ => anchorMean D l + (y-l)/(r-l)*(anchorMean D r-anchorMean D l)
    have he (v : Level) (hv : x ≤ v) (hvr : (v:ℝ) < r) : extendedMean D v = affine v := by
      by_cases h : (v:ℝ) ∈ A
      · have hvx : (v:ℝ) = x := le_antisymm (le_of_not_gt fun hxv =>
          hvr.not_ge (csInf_le (show BddBelow (A ∩ Ioi x) from ⟨x,fun _ hz => hz.2.le⟩) ⟨h,hxv⟩)) hv
        have hl : l = v := by
          apply le_antisymm
          · exact csSup_le ⟨0,hbot,q.property.1⟩ (fun _ hh => hh.2.trans hv)
          · exact le_csSup ⟨x,fun _ hh => hh.2⟩ ⟨h,hvx.le⟩
        rw [extendedMean,ite_eq_left (show (v:ℝ) ∈ clockAnchors D from h)]
        simp only [affine,hl,sub_self,zero_div,zero_mul,add_zero]
      · change (if (v:ℝ) ∈ A then _ else _) = _
        rw [ite_eq_right h]
        change anchorMean D (sSup (A ∩ Iic (v:ℝ))) + _ = _
        change anchorMean D (sSup (A ∩ Iic (v:ℝ))) + ((v:ℝ)-sSup (A ∩ Iic ↑v))/(sInf (A ∩ Ici ↑v)-sSup (A ∩ Iic ↑v))*(anchorMean D (sInf (A ∩ Ici ↑v))-anchorMean D (sSup (A ∩ Iic ↑v))) = _
        rw [hlsets hv hvr,hrsets hv hvr h]
    have hφ : Continuous affine := by unfold affine; fun_prop
    rw [he q le_rfl hxr]
    apply ((hφ.tendsto _).comp ht').congr'
    filter_upwards [(tendsto_order.mp ht').2 r hxr] with n hn
    exact (he _ (hqt n) hn).symm

private theorem rowClock_from_right (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ)
    (i : Fin ((D.N-1)+2)) {t : ℕ → Level} {q : Level} (hq : 0 < q)
    (ht : Tendsto t atTop (𝓝 q)) (hqt : ∀ n, q ≤ t n) :
    Tendsto (fun n => (twoProbeRow D ζ).clock i (t n)) atTop (𝓝 ((twoProbeRow D ζ).clock i q)) := by
  have h := ((continuous_subtype_val.tendsto q).comp ht).const_mul (fieldSpeed D.β D.ρ)
  unfold twoProbeRow
  dsimp only
  split
  · simpa only [add_zero,Function.comp_def] using h
  · exact h.add ((extendedMean_from_right D hρ q hq ht hqt).const_mul _)

private def roundFrom (a : Level) (n : ℕ) (t : Level) : Level :=
  if t ≤ a then t else upperNode a t (2^n)

private theorem roundFrom_eq {a t : Level} (ha : a < 1) (h : a ≤ t) (n : ℕ) :
    roundFrom a n t = upperNode a t (2^n) := by
  rcases h.eq_or_lt with rfl | h
  · simp [roundFrom,upperNode,upperIndex_self ha,rowGrid_end _ (by positivity : 0 < (2:ℕ)^n)]
  · exact ite_eq_right h.not_ge

private theorem roundFrom_ge {a : Level} (ha : a < 1) (n : ℕ) (t : Level) :
    t ≤ roundFrom a n t := by
  unfold roundFrom
  split
  · exact le_rfl
  · exact (upperNode_bounds ha (by order) (by positivity)).1

private theorem roundFrom_monotone {a : Level} (ha : a < 1) (n : ℕ) : Monotone (roundFrom a n) := by
  intro t u h
  by_cases ht : t ≤ a
  · simpa only [roundFrom,ite_eq_left ht] using h.trans (roundFrom_ge ha n u)
  rw [roundFrom_eq ha (le_of_not_ge ht) n,roundFrom_eq ha ((le_of_not_ge ht).trans h) n]
  exact rowGrid_antitone _ _ (upperIndex_anti ha _ h)

private theorem roundFrom_limit {a : Level} (ha : a < 1) (t : Level) :
    Tendsto (fun n => roundFrom a n t) atTop (𝓝 t) := by
  by_cases h : t ≤ a
  · simpa only [roundFrom,ite_eq_left h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t))
  simp only [roundFrom,ite_eq_right h]
  exact upperNode_tendsto ha (le_of_not_ge h)

private def RightClock {m} (R : CascadeRow m) : Prop :=
  ∀ (i : Fin m) {q : Level}, 0 < q → ∀ {t : ℕ → Level}, Tendsto t atTop (𝓝 q) →
    (∀ n, q ≤ t n) → Tendsto (fun n => R.clock i (t n)) atTop (𝓝 (R.clock i q))

private theorem clock_round_limit {m} {R : CascadeRow m} (hr : RightClock R)
    {a : Level} (ha : a < 1) (i : Fin m) (t : Level) :
    Tendsto (fun n => R.clock i (roundFrom a n t)) atTop (𝓝 (R.clock i t)) := by
  by_cases h : t ≤ a
  · simpa only [roundFrom,ite_eq_left h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => R.clock i t) atTop _)
  · exact hr i ((show (0:Level) ≤ a from a.property.1).trans_lt (lt_of_not_ge h))
      (roundFrom_limit ha t) (fun n => roundFrom_ge ha n t)

private theorem rounded_le_mesh {m} (R : CascadeRow m) (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a)
    (hR : ∀ i, Measurable (R.clock i)) (hRm : ∀ i, Monotone (R.clock i))
    (g : Couplings m) {a t : Level} (ha : a < 1) (hat : a ≤ t) (xs : List Level)
    (hs : (t::xs).Pairwise (· ≤ ·)) (n : ℕ) (x : RowState m) :
    finiteTail R g (xs.map (roundFrom a n)) (roundFrom a n t) x ≤
      gridPotential R g a (2^n) (upperIndex a t (2^n)) x := by
  rw [← meshTail_value R hR hm,roundFrom_eq ha hat]
  apply tail_refines R hRm hm
  · have he : (t::xs).map (roundFrom a n) = upperNode a t (2^n)::xs.map (roundFrom a n) := by
      rw [List.map_cons,roundFrom_eq ha hat]
    rw [← he]
    exact hs.map _ (fun _ _ h => roundFrom_monotone ha n h)
  · exact meshTail_sorted _ _ _
  · intro u hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    have htw := (List.pairwise_cons.mp hs).1 w hw
    have hj := upperIndex_anti ha (2^n) htw
    rw [roundFrom_eq ha (hat.trans htw),List.mem_cons,meshTail_mem]
    rcases hj.eq_or_lt with he | hlt
    · exact Or.inl (congrArg (rowGrid a (2^n)) he)
    · exact Or.inr ⟨_,hlt,rfl⟩

private theorem finiteTail_le_potential {m} (R : CascadeRow m) (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a)
    (hR : ∀ i, Measurable (R.clock i)) (hRm : ∀ i, Monotone (R.clock i)) (hr : RightClock R)
    (g : Couplings m) (a : Level) (xs : List Level) (hs : (a::xs).Pairwise (· ≤ ·)) (x : RowState m) :
    finiteTail R g xs a x ≤ rowPotential R g a x := by
  rcases (show a ≤ 1 from a.property.2).eq_or_lt with rfl | ha
  · rw [rowPotential_one]
    have hh := tail_refines R hRm hm g 1 xs [] hs (by simp) (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact le_antisymm u.property.2 ((List.pairwise_cons.mp hs).1 u hu)) x
    simpa only [finiteTail, variance_same,gaussianStep_zero _ (hm 1)] using hh
  · have hL := rounded_tail_limit R hm g xs (roundFrom a) (roundFrom_ge ha) (roundFrom_limit ha)
      (clock_round_limit hr ha) a x
    apply le_of_tendsto_of_tendsto' hL (grid_tendsto hR hRm hm g a x)
    intro n
    simpa only [upperIndex_self ha] using rounded_le_mesh R hm hR hRm g ha le_rfl xs hs n x

private theorem negOneNorm_spatial (m : ℕ) : SpatialPotential (fun x : RowState m => -oneNorm x) := by
  constructor
  · unfold oneNorm
    fun_prop
  · intro x y
    simp only [oneNorm,Pi.sub_apply,neg_sub_neg,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _ => (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm _ _)

private theorem step_lower {m} {f : RowState m → ℝ} (hf : SpatialPotential f)
    (v : Fin m → ℝ≥0) {s : ℝ} (hs : 0 < s) (x : RowState m) :
    f x + gaussianStep v s (fun y => -oneNorm y) 0 ≤ gaussianStep v s f x := by
  have hh := gaussianStep_compare (negOneNorm_spatial m) hf v hs 0 x (-f x) (fun y => by
    simp only [zero_add]
    have h := hf.difference (x+y) x
    rw [add_sub_cancel_left] at h
    linarith [(abs_le.mp h).1])
  linarith only [hh]

private theorem meshTail_tendsto {m} (R : CascadeRow m) (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a)
    (hR : ∀ i, Measurable (R.clock i)) (hRm : ∀ i, Monotone (R.clock i)) (hr : RightClock R)
    (g : Couplings m) {a t : Level} (ha : a < 1) (hat : a ≤ t) (x : RowState m) :
    Tendsto (fun n : ℕ => gridPotential R g a (2^n) (upperIndex a t (2^n)) x)
      atTop (𝓝 (rowPotential R g t x)) := by
  let j := fun n => upperIndex a t (2^n)
  let U := fun n => gridPotential R g a (2^n) (j n)
  let r := fun n => roundFrom a n t
  have hnode n : r n = rowGrid a (2^n) (j n) := roundFrom_eq ha hat n
  have hvar (i : Fin m) : Tendsto (fun n => elapsedVariance R t (r n) i) atTop (𝓝 0) := by
    simpa only [elapsedVariance,r,Function.comp_def,sub_self,Real.toNNReal_zero] using
      (continuous_real_toNNReal.tendsto _).comp ((clock_round_limit hr ha i t).sub_const (R.clock i t))
  let s := Paper.parisiCDF R.μ t
  let err := fun n => gaussianStep (elapsedVariance R t (r n)) s (fun y => -oneNorm y) 0
  have herr : Tendsto err atTop (𝓝 0) := by
    have hh := gaussianStep_tendsto (fun _ => negOneNorm_spatial m) (negOneNorm_spatial m)
      (fun _ => tendsto_const_nhds) (v₀ := 0) hvar (s := fun _ => s)
      (fun _ => ⟨hm t,Paper.parisiCDF_le_one _ _⟩) (hm t) tendsto_const_nhds 0
    change Tendsto err atTop (𝓝 (gaussianStep 0 s (fun y : RowState m => -oneNorm y) 0)) at hh
    rw [gaussianStep_zero s (hm t)] at hh
    simpa only [oneNorm, Pi.zero_apply,abs_zero,Finset.sum_const_zero,neg_zero] using hh
  have hu (n : ℕ) : U n x + err n ≤ rowPotential R g t x := by
    apply (step_lower (grid_spatial hR hm g a (2^n) (j n)) _ (hm t) x).trans
    have hsort := meshTail_sorted a (2^n) (j n)
    rw [← hnode n] at hsort
    have hts : (t::r n::meshTail a (2^n) (j n)).Pairwise (· ≤ ·) := by
      apply List.pairwise_cons.mpr
      refine ⟨?_,hsort⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact roundFrom_ge ha n t
      · exact (roundFrom_ge ha n t).trans ((List.pairwise_cons.mp hsort).1 u hu)
    have hh := finiteTail_le_potential R hm hR hRm hr g t _ hts x
    simpa only [finiteTail,hnode,meshTail_value R hR hm] using hh
  refine tendsto_order.mpr ⟨fun L hL => ?_,fun B hB => ?_⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp (grid_tendsto hR hRm hm g t x)).1 L hL)
    let xs := meshTail t (2^N) (2^N)
    have hgrid := meshTail_value R hR hm g t (2^N) (2^N)
    have hpos : 0 < (2 : ℕ)^N := by positivity
    rw [rowGrid_end t hpos] at hgrid
    have hLt : L < finiteTail R g xs t x := hgrid.symm ▸ hN N le_rfl
    have hconv := rounded_tail_limit R hm g xs (roundFrom a) (roundFrom_ge ha) (roundFrom_limit ha)
      (clock_round_limit hr ha) t x
    have hxs : (t::xs).Pairwise (· ≤ ·) := by
      simpa only [rowGrid_end t hpos,xs] using meshTail_sorted t (2^N) (2^N)
    filter_upwards [(tendsto_order.mp hconv).1 L hLt] with n hn
    exact hn.trans_le (rounded_le_mesh R hm hR hRm g ha hat xs hxs n x)
  · filter_upwards [(tendsto_order.mp herr).1 (rowPotential R g t x-B) (sub_neg.mpr hB)] with n hn
    change U n x < B
    linarith only [hn,hu n]

private theorem increments_law {m l : ℕ} (T : Fin m → Fin (l+1) → ℝ≥0)
    (hT : ∀ i, Monotone (T i)) :
    MeasurePreserving (fun w : VectorBrownianSample m => fun j : Fin l => fun i : Fin m =>
      Paper.canonicalBrownian (T i j.succ) (w i) - Paper.canonicalBrownian (T i j.castSucc) (w i))
      (vectorBrownianMeasure m) (Measure.pi fun j => gaussianIncrements fun i =>
        ((T i j.succ : ℝ) - T i j.castSucc).toNNReal) := by
  let f := fun i (w : Paper.BrownianSample) (j : Fin l) =>
    Paper.canonicalBrownian (T i j.succ) w - Paper.canonicalBrownian (T i j.castSucc) w
  let M := fun (i : Fin m) (j : Fin l) => gaussianReal 0 ((T i j.succ : ℝ)-T i j.castSucc).toNNReal
  have hf (i) : Measurable (f i) := Measurable.of_eval fun j =>
    (Paper.measurable_canonicalBrownian _).sub (Paper.measurable_canonicalBrownian _)
  have hf' (i) : MeasurePreserving (f i) Paper.canonicalBrownianMeasure (Measure.pi (M i)) := by
    refine ⟨hf i,?_⟩
    simpa only [one_pow,one_mul,M,f] using (hasLaw_scalarBrownian_increments l (T i) (hT i) 1).map_eq
  have htr : MeasurePreserving (fun z : Fin m → Fin l → ℝ => fun j i => z i j)
      (Measure.pi fun i => Measure.pi (M i)) (Measure.pi fun j => Measure.pi fun i => M i j) :=
    ⟨Measurable.of_eval fun j => Measurable.of_eval fun i =>
      (measurable_pi_apply j).comp (measurable_pi_apply i),finiteProductTranspose_map M⟩
  exact htr.comp (measurePreserving_pi _ _ hf')

private def discreteLog {m} (s : ℕ → ℝ) (U : ℕ → RowState m → ℝ) (h : ℕ) :
    (l : ℕ) → RowState m → (Fin l → RowState m) → ℝ
  | 0, _, _ => 0
  | l+1, x, z => s (h+l) * (U (h+l) (x+z 0) - U (h+l+1) x) +
      discreteLog s U h l (x+z 0) (fun i => z i.succ)

private theorem measurable_discreteLog {m} (s : ℕ → ℝ) {U : ℕ → RowState m → ℝ}
    (hU : ∀ j, Measurable (U j)) (h l : ℕ) :
    Measurable (fun p : RowState m × (Fin l → RowState m) => discreteLog s U h l p.1 p.2) := by
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    have ha := measurable_fst.add ((measurable_pi_apply (0 : Fin (l+1))).comp
      (measurable_snd : Measurable (Prod.snd : RowState m × _ → (Fin (l+1) → RowState m))))
    exact ((((hU _).comp ha).sub ((hU _).comp measurable_fst)).const_mul _).add
      (ih.comp (ha.prodMk (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd)))

private theorem step_normalized {m} {f : RowState m → ℝ} (hf : SpatialPotential f)
    (v : Fin m → ℝ≥0) {s : ℝ} (hs : 0 < s) (x : RowState m) :
    ∫⁻ y, expDensity (s * (f (x+y)-gaussianStep v s f x)) ∂gaussianIncrements v = 1 := by
  have h := hf.integrable_exp v s hs.le x
  have he y : Real.exp (s*(f (x+y)-gaussianStep v s f x)) =
      Real.exp (s*f (x+y)) / Real.exp (s*gaussianStep v s f x) := by rw [mul_sub,Real.exp_sub]
  simp only [expDensity,he]
  rw [← ofReal_integral_eq_lintegral_ofReal (h.div_const _) (.of_forall fun _ => by positivity),
    integral_div,← exp_gaussianStep hf v hs,div_self (Real.exp_pos _).ne',ENNReal.ofReal_one]

private def incIndex (h l : ℕ) (j : Fin l) := h+(l-(j.val+1))

private theorem discrete_normalized {m} (v : ℕ → Fin m → ℝ≥0) (s : ℕ → ℝ)
    (hs : ∀ j, 0 < s j) (U : ℕ → RowState m → ℝ) (hU : ∀ j, SpatialPotential (U j))
    (hstep : ∀ j, U (j+1) = gaussianStep (v j) (s j) (U j)) (h l : ℕ) (x : RowState m) :
    ∫⁻ z, expDensity (discreteLog s U h l x z) ∂Measure.pi
      (fun i => gaussianIncrements (v (incIndex h l i))) = 1 := by
  induction l generalizing x with
  | zero => simp [discreteLog,expDensity]
  | succ l ih =>
    let j := h+l
    let A := fun y : RowState m => expDensity (s j*(U j (x+y)-U (j+1) x))
    let F := fun p : RowState m × (Fin l → RowState m) =>
      A p.1 * expDensity (discreteLog s U h l (x+p.1) p.2)
    have hA : Measurable A := measurable_expDensity
      (((((hU j).measurable.comp (measurable_const.add measurable_id)).sub_const _).const_mul _))
    have hF : Measurable F := (hA.comp measurable_fst).mul (measurable_expDensity
      ((measurable_discreteLog s (fun i => (hU i).measurable) h l).comp
        ((measurable_const.add measurable_fst).prodMk measurable_snd)))
    let μ := fun i : Fin (l+1) => gaussianIncrements (v (incIndex h (l+1) i))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) => RowState m) 0
    have he (z : Fin (l+1) → RowState m) : e z = (z 0,fun i : Fin l => z i.succ) := by
      change (z 0, fun i => z ((0 : Fin (l+1)).succAbove i)) = _
      simp
    have hz (z : Fin (l+1) → RowState m) : expDensity (discreteLog s U h (l+1) x z) = F (e z) := by
      rw [he,discreteLog,expDensity_add]
    simp_rw [hz]
    rw [(measurePreserving_piFinSuccAbove μ 0).lintegral_comp hF,lintegral_prod _ hF.aemeasurable]
    have hm : μ 0 = gaussianIncrements (v j) := by simp [μ,incIndex,j]
    have hm' (i : Fin l) : μ ((0 : Fin (l+1)).succAbove i) = gaussianIncrements (v (incIndex h l i)) := by
      simp [μ,incIndex]
    simp only [F,hm,hm']
    have hin (y : RowState m) : (∫⁻ z, A y * expDensity (discreteLog s U h l (x+y) z)
        ∂Measure.pi (fun i => gaussianIncrements (v (incIndex h l i)))) = A y := by
      have hmz : Measurable (fun z => expDensity (discreteLog s U h l (x+y) z)) :=
        measurable_expDensity ((measurable_discreteLog s (fun i => (hU i).measurable) h l).comp
          (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hmz,ih,mul_one]
    simp_rw [hin]
    simpa only [A,hstep j] using step_normalized (hU j) (v j) (hs j) x

private def pathChanges {m} (Y : ℕ → RowState m) (h l : ℕ) (i : Fin l) : RowState m :=
  Y (incIndex h l i)-Y (incIndex h l i+1)

private theorem discrete_cocycle {m} (s : ℕ → ℝ) (U : ℕ → RowState m → ℝ) (Y : ℕ → RowState m)
    (Q : ℕ → ℝ) (h l : ℕ) (hQ : ∀ j, h ≤ j → j < h+l →
      Q j - Q (j+1) = s j * (U j (Y j)-U (j+1) (Y (j+1)))) :
    discreteLog s U h l (Y (h+l)) (pathChanges Y h l) = Q h-Q (h+l) := by
  induction l with
  | zero => simp [discreteLog]
  | succ l ih =>
    have hd : pathChanges Y h (l+1) 0 = Y (h+l)-Y (h+l+1) := by simp [pathChanges,incIndex]
    have ht (i : Fin l) : pathChanges Y h (l+1) i.succ = pathChanges Y h l i := by simp [pathChanges,incIndex]
    rw [discreteLog,hd,show h+(l+1) = h+l+1 by omega,add_sub_cancel,show
      (fun i => pathChanges Y h (l+1) i.succ) = pathChanges Y h l from funext ht,ih (fun j hj hj' =>
        hQ j hj (by omega)),← hQ (h+l) (by omega) (by omega)]
    ring

private theorem upperIndex_at_mesh {a : Level} (ha : a < 1) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    upperIndex a (rowGrid a n j) n = j := by
  have ha' : 0 < 1-(a:ℝ) := sub_pos.mpr ha
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  unfold upperIndex
  rw [rowGrid_val a hn hj,show (1-(1-(1-(a:ℝ))*j/n))/(1-(a:ℝ))*n = (j:ℝ) by field_simp; ring]
  exact Nat.floor_natCast _

private theorem upperIndex_cell {a t : Level} (ha : a < 1) {n j : ℕ} (hn : 0 < n) (hj : j < n)
    (ht₁ : rowGrid a n (j+1) < t) (ht₂ : t ≤ rowGrid a n j) : upperIndex a t n = j := by
  have hlo : upperIndex a (rowGrid a n j) n ≤ upperIndex a t n := upperIndex_anti ha n ht₂
  rw [upperIndex_at_mesh ha hn hj.le] at hlo
  have ht : (rowGrid a n (j+1):ℝ) < t := ht₁
  rw [rowGrid_val a hn hj, Nat.cast_add_one] at ht
  have ha' : 0 < 1-(a:ℝ) := sub_pos.mpr ha
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hlt : upperIndex a t n < j+1 := by
    apply (Nat.floor_lt (show 0 ≤ (1-(t:ℝ))/(1-(a:ℝ))*n from mul_nonneg (div_nonneg (sub_nonneg.mpr t.property.2) ha'.le) (Nat.cast_nonneg n))).mpr
    push_cast
    calc
      _ = ((1-(t:ℝ))*n)/(1-(a:ℝ)) := by ring
      _ < _ := by
        apply (div_lt_iff₀ ha').mpr
        have hh : (1-(t:ℝ))*n < (1-(a:ℝ))*((j:ℝ)+1) := (lt_div_iff₀ hn').mp (by linarith)
        linarith
  omega

private def sampledIndex (a : Level) (n : ℕ) (t : Level) := min (upperIndex a t n) n

private theorem sampledIndex_measurable (a : Level) (n : ℕ) : Measurable (sampledIndex a n) := by
  apply Measurable.min _ measurable_const
  exact (((measurable_const.sub measurable_subtype_coe).div_const _).mul_const _).nat_floor

private theorem sample_integrable (D : Trial) (a : Level) (n : ℕ) (V : ℕ → ℝ) :
    Integrable (fun t => V (sampledIndex a n t)) (freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  let B := ∑ i ∈ Finset.range (n+1), |V i|
  apply (integrable_const B).mono' ((measurable_of_countable V).comp (sampledIndex_measurable a n)).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  exact Finset.single_le_sum (f := fun i => |V i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))

private theorem action_flat (D : Trial) {f : Level → ℝ} (hf : Integrable f (freeMeasure D))
    {t u : Level} (htu : t ≤ u) (hflat : ∀ v ∈ Ioc t u, f v = f u) :
    actionPrimitive D f u - actionPrimitive D f t = cdf D t * (f u-f t) := by
  let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hdis : Disjoint (Iic t) (Ioc t u) := Set.disjoint_left.mpr fun _ ht hu => hu.1.not_ge ht
  have hcov := Iic_union_Ioc_eq_Iic htu
  have hc (v : Level) : (freeMeasure D).real (Iic v) = cdf D v - D.s :=
    QuantitativeFollowup.parisiFreeMeasure_real_cdf _ _ _ ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
      D.profile.property v.property
  have hmeas : (freeMeasure D).real (Ioc t u) = cdf D u - cdf D t := by
    have h := measureReal_union (μ := freeMeasure D) hdis measurableSet_Ioc
    rw [hcov,hc,hc] at h
    linarith
  have hi : (∫ v in Ioc t u, f v ∂freeMeasure D) = (freeMeasure D).real (Ioc t u) * f u := by
    rw [setIntegral_congr_fun measurableSet_Ioc hflat,setIntegral_const,smul_eq_mul]
  unfold actionPrimitive
  rw [← hcov,setIntegral_union hdis measurableSet_Ioc hf.integrableOn hf.integrableOn,hi,hmeas]
  ring

private theorem sampled_cell_action (D : Trial) (a : Level) (ha : a < 1) {n : ℕ} (hn : 0 < n)
    (V : ℕ → ℝ) (j : ℕ) (hj : j < n) :
    let p := rowGrid a n
    let f := fun t => V (sampledIndex a n t)
    actionPrimitive D f (p j) - actionPrimitive D f (p (j+1)) = cdf D (p (j+1)) * (V j-V (j+1)) := by
  dsimp only
  have he {k : ℕ} (hk : k ≤ n) : sampledIndex a n (rowGrid a n k) = k := by
    simp only [sampledIndex,upperIndex_at_mesh ha hn hk,min_eq_left hk]
  rw [action_flat D (sample_integrable D a n V) (rowGrid_antitone a n (Nat.le_succ j)) (fun t ht => by
    rw [he hj.le]
    simp only [sampledIndex,upperIndex_cell ha hn hj ht.1 ht.2,min_eq_left hj.le]),he hj.le,he hj]

private theorem sampled_last_action (D : Trial) {a b : Level} (ha : a < 1) (hab : a ≤ b) {n : ℕ}
    (hn : 0 < n) (V : ℕ → ℝ) :
    let f := fun t => V (sampledIndex a n t)
    actionPrimitive D f (upperNode a b n) = actionPrimitive D f b := by
  dsimp only
  let h := upperIndex a b n
  have hh : h ≤ n := upperIndex_le ha hab n
  have hu : upperIndex a (upperNode a b n) n = h := upperIndex_at_mesh ha hn hh
  have hb := (upperNode_bounds ha hab hn).1
  have he (t : Level) (hbt : b ≤ t) (htu : t ≤ upperNode a b n) : sampledIndex a n t = h := by
    have hl : upperIndex a (upperNode a b n) n ≤ upperIndex a t n := upperIndex_anti ha n htu
    rw [hu] at hl
    exact (congrArg (min · n) (le_antisymm (upperIndex_anti ha n hbt) hl)).trans (min_eq_left hh)
  have he₁ := he _ hb le_rfl
  have he₂ := he _ le_rfl hb
  have hfl := action_flat D (sample_integrable D a n V) hb
    (fun v hv => by rw [he v hv.1.le hv.2,he₁])
  rw [he₁,he₂,sub_self,mul_zero,sub_eq_zero] at hfl
  exact hfl

private theorem grid_changes_law {m} {R : CascadeRow m} (hRm : ∀ i, Monotone (R.clock i))
    (a : Level) {N h l : ℕ} (hN : 0 < N) (hl : h+l = N) (x : RowState m) :
    let p := rowGrid a N
    let v := fun j => elapsedVariance R (p (j+1)) (p j)
    let Y := fun w j => edgeField R a x w (p j)
    MeasurePreserving (fun w => pathChanges (Y w) h l) (vectorBrownianMeasure m)
      (Measure.pi fun i => gaussianIncrements (v (incIndex h l i))) := by
  let p := rowGrid a N
  let u := fun (j : Fin (l+1)) => p (h+(l-j.val))
  let T := fun i j => elapsedVariance R a (u j) i
  have hu : Monotone u := by
    intro i j hij
    apply rowGrid_antitone
    have hj : i.val ≤ j.val := hij
    omega
  have ha j : a ≤ u j := by
    rw [← rowGrid_end a hN]
    apply rowGrid_antitone
    omega
  have hT (i) : Monotone (T i) := fun j k hjk =>
    Real.toNNReal_le_toNNReal (sub_le_sub_right (hRm i (hu hjk)) _)
  have he (j : Fin l) : u j.succ = p (incIndex h l j) := rfl
  have he' (j : Fin l) : u j.castSucc = p (incIndex h l j+1) := by
    unfold u incIndex
    congr 1
    simp only [Fin.val_castSucc]
    have := j.isLt
    omega
  have hv (j : Fin l) (i) : ((T i j.succ : ℝ) - T i j.castSucc).toNNReal =
      elapsedVariance R (p (incIndex h l j+1)) (p (incIndex h l j)) i := by
    simp only [T,elapsedVariance,Real.coe_toNNReal _ (sub_nonneg.mpr (hRm i (ha _)))]
    rw [he,he']
    congr 1
    ring
  have hh := increments_law T hT
  simp only [hv] at hh
  convert hh using 1
  funext w j i
  simp only [pathChanges,Pi.sub_apply,edgeField,T,he,he',elapsedVariance,add_sub_add_left_eq_sub,p]

private def meshPath {m} (R : CascadeRow m) (g : Couplings m) (a : Level) (N : ℕ)
    (x : RowState m) (w : VectorBrownianSample m) (t : Level) : ℝ :=
  let j := sampledIndex a N t
  gridPotential R g a N j (edgeField R a x w (rowGrid a N j))

private theorem meshPath_normalized (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ)
    (g : Couplings ((D.N-1)+2)) {a b : Level} (hab : a < b) (x : RowState ((D.N-1)+2))
    {N : ℕ} (hN : 0 < N) :
    ∫⁻ w, expDensity (actionPrimitive D (meshPath (twoProbeRow D ζ) g a N x w) b -
      actionPrimitive D (meshPath (twoProbeRow D ζ) g a N x w) a) ∂vectorBrownianMeasure _ = 1 := by
  let R := twoProbeRow D ζ
  let p := rowGrid a N
  let h := upperIndex a b N
  let l := N-h
  let U := gridPotential R g a N
  let v := fun j => elapsedVariance R (p (j+1)) (p j)
  let s := fun j => cdf D (p (j+1))
  let Y := fun w j => edgeField R a x w (p j)
  have ha : a < 1 := hab.trans_le b.property.2
  have hl : h+l = N := Nat.add_sub_of_le (upperIndex_le ha hab.le N)
  have he (w : VectorBrownianSample ((D.N-1)+2)) : Y w (h+l) = x := by
    rw [hl]
    change edgeField R a x w (rowGrid a N N) = x
    rw [rowGrid_end _ hN]
    funext i
    simp [edgeField]
  have hlog (w) :
      actionPrimitive D (meshPath R g a N x w) b - actionPrimitive D (meshPath R g a N x w) a =
        discreteLog s U h l x (pathChanges (Y w) h l) := by
    let V := fun j => U j (Y w j)
    let Q := fun j => actionPrimitive D (meshPath R g a N x w) (p j)
    have hh := discrete_cocycle s U (Y w) Q h l (fun j _ hj =>
      sampled_cell_action D a ha hN V j (hl ▸ hj))
    rw [he w] at hh
    have he₁ : Q h = actionPrimitive D (meshPath R g a N x w) b := sampled_last_action D ha hab.le hN V
    have he₂ : Q (h+l) = actionPrimitive D (meshPath R g a N x w) a := by
      dsimp only [Q,p]
      rw [hl,rowGrid_end _ hN]
    rw [he₁,he₂] at hh
    exact hh.symm
  let f := fun z => expDensity (discreteLog s U h l x z)
  have hreg j : SpatialPotential (U j) := grid_spatial (measurable_twoProbeClock D ζ) (cdf_pos D) g a N j
  have hf : Measurable f := measurable_expDensity ((measurable_discreteLog _ (fun j => (hreg j).measurable) _ _).comp
    (measurable_const.prodMk measurable_id))
  change (∫⁻ w, expDensity (actionPrimitive D (meshPath R g a N x w) b -
    actionPrimitive D (meshPath R g a N x w) a) ∂_) = _
  simp_rw [hlog]
  exact ((grid_changes_law (twoProbeClock_monotone D ζ hρ) a hN hl x).lintegral_comp hf).trans
    (discrete_normalized v s (fun _ => cdf_pos _ _) U hreg
      (grid_step (measurable_twoProbeClock D ζ) (cdf_pos D) g a N) h l x)

private theorem meshPath_measurable {m} {R : CascadeRow m} (hR : ∀ i, Measurable (R.clock i))
    (hm : ∀ q : Level, 0 < Paper.parisiCDF R.μ q) (g : Couplings m) (a : Level) (N : ℕ)
    (x : RowState m) : Measurable (fun p : VectorBrownianSample m × Level => meshPath R g a N x p.1 p.2) := by
  let f := fun p : ℕ × VectorBrownianSample m =>
    gridPotential R g a N p.1 (edgeField R a x p.2 (rowGrid a N p.1))
  have hf : Measurable f := measurable_from_prod_countable_right fun j => by
    change Measurable (fun w => gridPotential R g a N j (edgeField R a x w (rowGrid a N j)))
    exact (grid_spatial hR hm g a N j).measurable.comp (measurable_edgeField hR
      (measurable_const (a := a)) (measurable_const (a := rowGrid a N j))
      (measurable_const (a := x)) measurable_id)
  exact hf.comp (((sampledIndex_measurable a N).comp measurable_snd).prodMk measurable_fst)

private theorem meshPath_limit {m} {R : CascadeRow m} (hR : ∀ i, Measurable (R.clock i))
    (hRm : ∀ i, Monotone (R.clock i)) (hr : RightClock R) (hm : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (g : Couplings m) {a t : Level} (ha : a < 1) (hat : a ≤ t) (x : RowState m)
    (w : VectorBrownianSample m) :
    Tendsto (fun n : ℕ => meshPath R g a (2^n) x w t) atTop
      (𝓝 (rowPotential R g t (edgeField R a x w t))) := by
  simp only [meshPath,sampledIndex,min_eq_left (upperIndex_le ha hat _)]
  apply statewise_tendsto (fun n => grid_spatial hR hm g a (2^n) (upperIndex a t (2^n)))
    (meshTail_tendsto R hm hR hRm hr g ha hat)
  apply tendsto_pi_nhds.mpr
  intro i
  have hc := clock_round_limit hr ha i t
  simp_rw [roundFrom_eq ha hat] at hc
  exact tendsto_const_nhds.add (((Paper.continuous_canonicalBrownian (w i)).tendsto _).comp
    ((continuous_real_toNNReal.tendsto _).comp (hc.sub_const (R.clock i a))))

private theorem grid_growth {m} {R : CascadeRow m} (hR : ∀ i, Measurable (R.clock i))
    (hRm : ∀ i, Monotone (R.clock i)) (hm : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (g : Couplings m) : ∃ C : ℝ, ∀ (a : Level) (n j : ℕ) (x : RowState m),
      |gridPotential R g a n j x| ≤ C + oneNorm x := by
  let B := Real.log (Real.exp (rowVarianceBound R) * rowPartition R g 0)
  let E := rowEnergy R g 0 (fun _ => true)
  refine ⟨max |B| |E|,fun a n j x => ?_⟩
  let U := gridPotential R g a n j
  have h := rowGrid_exp_bound R hRm hR hm g a n j 0
  have hE : E ≤ U 0 := h.1 _
  have hB : U 0 ≤ B := by
    apply (Real.le_log_iff_exp_le (mul_pos (Real.exp_pos _) (rowPartition_pos _ _ _))).mpr
    apply h.2.trans
    apply mul_le_mul_of_nonneg_right _ (rowPartition_pos _ _ _).le
    apply Real.exp_le_exp.mpr
    apply Finset.sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (hRm i ((rowGrid a n j).property.1 : (0 : Level) ≤ _)) _) (by norm_num)
  have h₀ : |U 0| ≤ max |B| |E| := abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans
    ((neg_abs_le E).trans hE),hB.trans ((le_abs_self B).trans (le_max_left _ _))⟩
  have hdiff := (grid_spatial hR hm g a n j).difference x 0
  rw [sub_zero] at hdiff
  change |U x-U 0| ≤ oneNorm x at hdiff
  change |U x| ≤ max |B| |E| + oneNorm x
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hdiff).1,(abs_le.mp h₀).1],
    by linarith only [(abs_le.mp hdiff).2,(abs_le.mp h₀).2]⟩

private def edgeAction (D : Trial) (a b : Level) (f : Level → ℝ) :=
  (D.profile.val : Measure Level).real (Iio b)*f b - cdf D a*f a -
    ∫ q in Ioo a b, f q ∂freeMeasure D

private theorem freshEdge_probability (D : Trial) (ζ : SourceParameters) (hρ : 0 < D.ρ)
    (g : Couplings ((D.N-1)+2)) {a b : Level} (hab : a < b) (x : RowState ((D.N-1)+2)) :
    IsProbabilityMeasure (freshEdge (twoProbeRow D ζ) g a b x) := by
  let m := (D.N-1)+2
  let R := twoProbeRow D ζ
  let P := vectorBrownianMeasure m
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hR := measurable_twoProbeClock D ζ
  have hRm := twoProbeClock_monotone D ζ hρ
  have hr : RightClock R := fun i _ hq _ ht hqt => rowClock_from_right D ζ hρ i hq ht hqt
  let F := fun (n : ℕ) (w : VectorBrownianSample m) => meshPath R g a (2^n) x w
  let f := fun (w : VectorBrownianSample m) (q : Level) => rowPotential R g q (edgeField R a x w q)
  let A := fun n w => edgeAction D a b (F n w)
  let A₀ := fun w => edgeAction D a b (f w)
  have hFn n : Measurable (fun p : VectorBrownianSample m × Level => F n p.1 p.2) :=
    meshPath_measurable hR (cdf_pos D) _ _ _ _
  have hprob (n : ℕ) : (∫⁻ w, expDensity (A n w) ∂P) = 1 := by
    have h := meshPath_normalized D ζ hρ g hab x (N := 2^n) (by positivity)
    have hi (w) : Integrable (F n w) ν := sample_integrable D a (2^n)
      (fun j => gridPotential R g a (2^n) j (edgeField R a x w (rowGrid a (2^n) j)))
    have he (w) : actionPrimitive D (F n w) b - actionPrimitive D (F n w) a = A n w :=
      actionPrimitive_sub D (hi w) hab
    change (∫⁻ w, expDensity (actionPrimitive D (F n w) b - actionPrimitive D (F n w) a) ∂P) = 1 at h
    simpa only [he] using h
  let L := (D.profile.val : Measure Level).real (Iio b)
  let S := cdf D a
  have hA (n : ℕ) : Measurable (A n) :=
    ((((hFn n).comp (measurable_id.prodMk (measurable_const (a := b)))).const_mul L).sub
      (((hFn n).comp (measurable_id.prodMk (measurable_const (a := a)))).const_mul S)).sub
      ((hFn n).stronglyMeasurable.integral_prod_right' (ν := ν.restrict (Ioo a b))).measurable
  obtain ⟨C,hC⟩ := grid_growth hR hRm (cdf_pos D) g
  let M := fun w : VectorBrownianSample m => (C + oneNorm x) + edgeOscillation (rowHorizon R) w
  have hM (n : ℕ) (w : VectorBrownianSample m) (q : Level) : |F n w q| ≤ M w := by
    apply (hC _ _ _ _).trans
    have hb : oneNorm (edgeField R a x w (rowGrid a (2^n) (sampledIndex a (2^n) q))) ≤
        oneNorm x + edgeOscillation (rowHorizon R) w :=
      edgeField_abs_bound hRm a (rowGrid a (2^n) (sampledIndex a (2^n) q)) x w
    change C+oneNorm _ ≤ (C+oneNorm x)+_
    rw [add_assoc]
    exact add_le_add_right hb C
  have hlim (w : VectorBrownianSample m) (t : Level) (ht : a ≤ t) :
      Tendsto (fun n => F n w t) atTop (𝓝 (f w t)) :=
    meshPath_limit hR hRm hr (cdf_pos D) g (hab.trans_le b.property.2) ht x w
  have hAct (w) : Tendsto (fun n => A n w) atTop (𝓝 (A₀ w)) := by
    refine (((hlim w b hab.le).const_mul L).sub ((hlim w a le_rfl).const_mul S)).sub ?_
    apply tendsto_integral_of_dominated_convergence (fun _ => M w)
    · intro n
      exact ((hFn n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall (fun t => hM n w t)
    · filter_upwards [ae_restrict_mem (μ := ν) (s := Ioo a b) measurableSet_Ioo] with t ht
      exact hlim w t ht.1.le
  let T := L+S+ν.real (Ioo a b)
  have hbound (n : ℕ) (w) : A n w ≤ T * M w := by
    have hi := norm_setIntegral_le_of_norm_le_const (μ := ν) (f := F n w)
      (measure_lt_top ν (Ioo a b)) (fun t _ => hM n w t)
    have hu := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM n w b)) (show 0 ≤ L from ENNReal.toReal_nonneg)
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp (hM n w a)).1 (show 0 ≤ S from (cdf_pos D a).le)
    rw [Real.norm_eq_abs] at hi
    change L * F n w b - S * F n w a - _ ≤ (L+S+ν.real (Ioo a b)) * M w
    simp only [add_mul]
    linarith [neg_abs_le (∫ q in Ioo a b, F n w q ∂ν)]
  have hiB : Integrable (fun w => Real.exp (T*M w)) P := by
    simpa only [M,mul_add,Real.exp_add] using
      (edgeOscillation_exp_integrable m (rowHorizon R) (rowHorizon_pos R) T).const_mul
        (Real.exp (T*(C+oneNorm x)))
  have hconv : Tendsto (fun n => ∫⁻ w, expDensity (A n w) ∂P) atTop
      (𝓝 (∫⁻ w, expDensity (A₀ w) ∂P)) := tendsto_lintegral_of_dominated_convergence (μ := P)
    (fun w => expDensity (T*M w)) (fun n => measurable_expDensity (hA n))
    (fun n => .of_forall fun w => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hbound n w)))
    (by rw [show (∫⁻ w, expDensity (T*M w) ∂P) = ENNReal.ofReal (∫ w, Real.exp (T*M w) ∂P) from
          (ofReal_integral_eq_lintegral_ofReal hiB (.of_forall fun _ => (Real.exp_pos _).le)).symm]
        exact ENNReal.ofReal_ne_top)
    (.of_forall fun w => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hAct w)))
  have htot : (∫⁻ w, expDensity (A₀ w) ∂P) = 1 := by
    apply tendsto_nhds_unique hconv
    simp only [hprob]
    exact tendsto_const_nhds
  constructor
  rw [freshEdge,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have he (w : VectorBrownianSample m) : edgeField R a x w a = x := by funext i; simp [edgeField]
  simp only [ite_eq_right hab.ne]
  change (∫⁻ w, expDensity (L * f w b - S * rowPotential R g a x -
    ∫ q in Ioo a b, f w q ∂ν) ∂P) = 1
  have he₀ (w : VectorBrownianSample m) : f w a = rowPotential R g a x := by
    unfold f
    rw [he]
  change (∫⁻ w, expDensity (L * f w b - S * f w a -
    ∫ q in Ioo a b, f w q ∂ν) ∂P) = 1 at htot
  simpa only [he₀] using htot

public theorem compensatedSourceLabelledRowLikelihood_of_deps : CompensatedSourceLabelledRowLikelihoodStatement :=
  likelihood_of_edge_normalization fun D _ _ h ζ g _ _ x hab =>
    freshEdge_probability D ζ (sourceTestDomain_pos h) g hab x

end SKUpper
