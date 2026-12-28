module
public import SX.Short.Statements.MovingKernel

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open SKSharp SKSharp.Scalar

private theorem moving_centeredSelf_joint (D : Trial) :
    Measurable (fun p : Level × Path.Point D => centeredSelf D p.1 p.2) := by
  have hbase : Measurable (fun p : Level × Sample D => centeredSelf D p.1 p.2) := by
    have h1 := QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap
      (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
    have hq : Measurable (fun p : Level × Sample D => ((p.1 : Level) : ℝ)) :=
      measurable_subtype_coe.comp measurable_fst
    have hE : Measurable (expectedSelfOverlap D) :=
      (QuantitativeFollowup.continuous_vectorMeanOverlap
        (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
    have h2 := (h1.add hq).sub (hE.comp measurable_fst)
    convert h2 using 1
    funext p
    simp [Function.uncurry, centeredSelf, selfOverlap,
      QuantitativeFollowup.vectorCenteredSelfOverlap]
  have hmap : Measurable (fun p : Level × Path.Point D =>
      (p.1, (show Sample D from p.2))) :=
    measurable_fst.prodMk ((Path.measurable_sample D).comp measurable_snd)
  exact hbase.comp hmap

private theorem moving_centeredSelf_abs_le_one (D : Trial) (q : Level)
    (z : Path.Point D) : |centeredSelf D q z| ≤ 1 := by
  have h1 := QuantitativeFollowup.vectorSelfOverlap_bounds (n := D.N) D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have h2 : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _
  change |selfOverlap D q z - expectedSelfOverlap D q| ≤ 1
  rw [abs_le]
  constructor <;> simp only [selfOverlap] <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem moving_pair_facts {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h) :
    Measurable d.pair ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |d.pair y| ≤ B := by
  let S := Heat.Placement.comb (jointPast d.v)
  obtain ⟨B, hB, hG⟩ := Heat.Sites.finite_bound d.G
  have hG' : ∀ w, ‖d.G w‖ ≤ B := fun w => by
    rw [Real.norm_eq_abs]
    exact hG w
  have hpath : Measurable (fun ω : Path.Point x.D => d.path ω) := by
    change Measurable (fun ω : Path.Point x.D => Heat.Sites.rawPrefixRead x.D S d.G ω)
    exact (Heat.Sites.rawPrefixRead_measurable x.D S d.G).comp
      (Path.measurable_sample x.D)
  have hJoint : Measurable (fun z : Level × Path.Point x.D =>
      d.path z.2 * centeredSelf x.D z.1 z.2) :=
    (hpath.comp measurable_snd).mul (moving_centeredSelf_joint x.D)
  have hprob : IsProbabilityMeasure (Path.law x.D) := by
    have hphys : IsProbabilityMeasure (physicalLaw x.D) :=
      QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := x.D.N)
        x.D.profile.val x.D.β (oldTime x.D) x.D.s (oldTimeBound x.D)
    unfold Path.law
    infer_instance
  let _ := hprob
  have hpm : Measurable d.pair := by
    have hm := hJoint.stronglyMeasurable.integral_prod_right'
      (ν := Path.law x.D)
    change StronglyMeasurable (fun y : Level =>
      ∫ ω, d.path ω * centeredSelf x.D y ω ∂Path.law x.D) at hm
    exact hm.measurable
  refine ⟨hpm, B, hB, ?_⟩
  intro y
  have hI := norm_integral_le_of_norm_le_const
    (μ := Path.law x.D)
    (f := fun ω : Path.Point x.D => d.path ω * centeredSelf x.D y ω)
    (C := B) (.of_forall fun ω => ?_)
  · simpa only [Real.norm_eq_abs, probReal_univ, mul_one, MovingProbe.pair] using hI
  · rw [norm_mul, Real.norm_eq_abs]
    have hp : ‖d.path ω‖ ≤ B := by
      change ‖Heat.Sites.rawPrefixRead x.D S d.G ω‖ ≤ B
      exact Heat.Sites.rawPrefixRead_bound x.D S d.G hG' ω
    calc ‖d.path ω‖ * |centeredSelf x.D y ω|
        ≤ B * 1 := mul_le_mul hp (moving_centeredSelf_abs_le_one x.D y ω)
          (abs_nonneg _) hB
      _ = B := by ring

private theorem moving_jump_tendsto {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h) (hρ : 0 < x.D.ρ) :
    Tendsto d.jump (𝓝[>] d.t) (𝓝 0) := by
  obtain ⟨hpair, B, hB, hpairB⟩ := moving_pair_facts d
  let β := Real.sqrt (scalarSpeed x.D)
  have hclock : WeakClock x.D := WeakClock.of_upper x.geometry.2.1
  have hβ : β ≠ 0 := (Real.sqrt_pos.mpr hclock.2.2.1).ne'
  have hvar : Continuous (varianceMap x.D) :=
    (Heat.CompactRow.trialVarianceClock_properties x.D hclock).1
  have hmass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hν (q : Level) : parisiFreeMeasure (imageProfile x.D) x.D.s {q} = 0 := by
    rw [← hmass.2.2.1]
    exact hmass.2.2.2.2.2.1 q
  have hstep : ∀ y : Level,
      |movingKernelStep β (imageProfile x.D) (varianceMap x.D y)| ≤ 2 * β^4 := by
    intro y
    rw [← Real.norm_eq_abs]
    exact movingKernelStep_bound_of_free_noAtom β hβ (imageProfile x.D) x.D.s
      ⟨x.D.floorRange.1.le, x.D.floorRange.2.trans (by norm_num)⟩
      hmass.2.1 hν (varianceMap x.D y).property
  have hblRange := blendRange x.D hρ
  have hbl : |blend x.D| ≤ 1 := by
    rw [abs_of_nonneg hblRange.1]
    exact hblRange.2.le
  have hWeightBound : ∀ y : Level,
      |trialKernelJumpWeight x.D (blend x.D) y| ≤ 2 * β^4 := by
    intro y
    rw [trialKernelJumpWeight, abs_mul]
    calc |blend x.D| *
          |movingKernelStep β (imageProfile x.D) (varianceMap x.D y)|
        ≤ 1 * (2 * β^4) := mul_le_mul hbl (hstep y) (abs_nonneg _) (by norm_num)
      _ = 2 * β^4 := one_mul _
  have hWeightMeas : Measurable (fun y : Level =>
      trialKernelJumpWeight x.D (blend x.D) y) := by
    have hφ : Measurable (fun y : Level => (varianceMap x.D y : ℝ)) :=
      measurable_subtype_coe.comp hclock.2.2.2.2.1.monotone.measurable
    unfold trialKernelJumpWeight
    exact measurable_const.mul
      ((continuous_movingKernelStep β hβ (imageProfile x.D)).measurable.comp hφ)
  let F : Level → ℝ := fun y =>
    trialKernelJumpWeight x.D (blend x.D) y * d.pair y
  let C : ℝ := (2 * β^4) * B
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hfreeFin : IsFiniteMeasure (freeMeasure x.D) := by
    unfold freeMeasure
    infer_instance
  let _ := hfreeFin
  have hFm : Measurable F := hWeightMeas.mul hpair
  have hFb : ∀ y, |F y| ≤ C := by
    intro y
    dsimp [F, C]
    rw [abs_mul]
    calc
      |trialKernelJumpWeight x.D (blend x.D) y| * |d.pair y|
          ≤ (2 * β^4) * |d.pair y| :=
            mul_le_mul_of_nonneg_right (hWeightBound y) (abs_nonneg _)
      _ ≤ (2 * β^4) * B :=
            mul_le_mul_of_nonneg_left (hpairB y) (by positivity)
  have hFi : Integrable F (freeMeasure x.D) :=
    Integrable.of_bound hFm.aestronglyMeasurable C
      (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hFb y)
  have hFInd : ∀ a : Level,
      AEStronglyMeasurable ((Ioo d.t a).indicator F) (freeMeasure x.D) := by
    intro a
    exact (hFm.indicator measurableSet_Ioo).aestronglyMeasurable
  have hFIndBound : ∀ a : Level, ∀ᵐ y ∂freeMeasure x.D,
      ‖(Ioo d.t a).indicator F y‖ ≤ C := by
    intro a
    filter_upwards [] with y
    by_cases hy : y ∈ Ioo d.t a
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
      exact hFb y
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact hC
  have hpoint : ∀ᵐ y ∂freeMeasure x.D,
      Tendsto (fun a : Level => (Ioo d.t a).indicator F y)
        (𝓝[>] d.t) (𝓝 0) := by
    filter_upwards [] with y
    by_cases hty : d.t < y
    · have hevent : ∀ᶠ a : Level in 𝓝[>] d.t, a ∈ Ioo d.t y := Ioo_mem_nhdsGT hty
      have hz : (fun a : Level => (Ioo d.t a).indicator F y) =ᶠ[nhdsWithin d.t (Ioi d.t)]
          (fun _ => 0) := by
        filter_upwards [hevent] with a ha
        have hnot : y ∉ Ioo d.t a := by
          intro hy
          exact (not_lt_of_ge ha.2.le) hy.2
        simp [Set.indicator_of_notMem hnot]
      exact (tendsto_const_nhds : Tendsto (fun _ : Level => (0:ℝ))
        (nhdsWithin d.t (Ioi d.t)) (𝓝 0)).congr' hz.symm
    · have hle : y ≤ d.t := le_of_not_gt hty
      have hz : (fun a : Level => (Ioo d.t a).indicator F y) =ᶠ[nhdsWithin d.t (Ioi d.t)]
          (fun _ => 0) := by
        filter_upwards [] with a
        have hnot : y ∉ Ioo d.t a := by
          intro hy
          exact (not_lt_of_ge hle) hy.1
        simp [Set.indicator_of_notMem hnot]
      exact (tendsto_const_nhds : Tendsto (fun _ : Level => (0:ℝ))
        (nhdsWithin d.t (Ioi d.t)) (𝓝 0)).congr' hz.symm
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Level => C) (.of_forall hFInd) (.of_forall hFIndBound) (integrable_const C) hpoint
  have hDCT0 : Tendsto (fun a : Level => ∫ y, (Ioo d.t a).indicator F y
        ∂freeMeasure x.D) (𝓝[>] d.t) (𝓝 0) := by
    simpa only [integral_zero] using hDCT
  have hjumpEq (a : Level) : d.jump a =
      ∫ y, (Ioo d.t a).indicator F y ∂freeMeasure x.D := by
    change ∫ y in Ioo d.t a,
      trialKernelJumpWeight x.D (blend x.D) y * d.pair y ∂freeMeasure x.D = _
    rw [← integral_indicator measurableSet_Ioo]
  exact hDCT0.congr' (Filter.Eventually.of_forall fun a => (hjumpEq a).symm)

private theorem moving_continuation_mem {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {f : ShortFrame x} {m : ℕ} (d : MovingProbe f (m+1)) (hs : d.strict)
    {a : Level} (hta : d.t ≤ a) (ha1 : a < 1) :
    (d.v, a) ∈ jointContinuation x.D m (· ≤ ·) := by
    have hchart : (List.ofFn d.v ++ [d.t]).Pairwise (· ≤ ·) ∧
        ∀ p ∈ List.ofFn d.v ++ [d.t], p ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := by
      simpa [jointDomain] using d.chart
    have hpw := List.pairwise_append.mp hchart.1
    have hle_t : ∀ i : Fin (m + 1), d.v i ≤ d.t := by
      intro i
      exact hpw.2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) d.t (by simp)
    have hlastle : d.v (Fin.last m) ≤ d.t := hle_t _
    obtain ⟨i, hi⟩ := d.last
    have hmax : i.val ≤ m := by omega
    have hiLt : i.val < (List.ofFn d.v).length := by simpa using i.isLt
    have hlastLt : m < (List.ofFn d.v).length := by simp
    have hvEq : d.v (Fin.last m) = d.t := by
      rcases eq_or_lt_of_le hmax with he | he
      · have hie : i = Fin.last m := Fin.ext he
        simpa [hie] using hi
      · have hstrict' := List.pairwise_iff_getElem.mp hs i.val m hiLt hlastLt he
        have h2 : d.v i < d.v (Fin.last m) := by
          rw [List.getElem_ofFn, List.getElem_ofFn] at hstrict'
          exact hstrict'
        have : d.t < d.v (Fin.last m) := by rw [← hi]; exact h2
        exact le_antisymm hlastle this.le
    have hSupp : ∀ p ∈ List.ofFn d.v, p ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := by
      intro p hp
      exact hchart.2 p (List.mem_append.mpr (Or.inl hp))
    change (List.ofFn d.v).Pairwise (· ≤ ·) ∧
      (∀ p ∈ List.ofFn d.v, p ∈ Ioo (0:Level) 1 ∩ freeSupport x.D) ∧
      d.v (Fin.last m) ≤ a ∧ a < 1
    refine ⟨hpw.1, hSupp, ?_, ha1⟩
    rw [hvEq]
    exact hta

private theorem moving_slope_tendsto {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h) (hs : d.strict)
    (hh : 0 < h) : Tendsto d.slope (𝓝[>] d.t) (𝓝 (d.slope d.t)) := by
  cases h with
  | zero => omega
  | succ m =>
    have hReady := f.ready m
    have htchart : d.t ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
      d.chart.2 d.t (by simp)
    have hSlopeCont : ContinuousOn (f.T.slope (m + 1))
        (jointContinuation x.D m (· ≤ ·) ×ˢ (univ : Set (JointTest (m + 1) x.D.N))) := by
      simpa using hReady.2.2.2.2.1
    have hTmem : (d.v, d.t) ∈ jointContinuation x.D m (· ≤ ·) :=
      moving_continuation_mem d hs le_rfl htchart.1.2
    have hcont := hSlopeCont.continuousWithinAt (x := ((d.v, d.t), d.G))
      ⟨hTmem, mem_univ _⟩
    have hmap : Tendsto (fun a : Level => ((d.v, a), d.G)) (𝓝[>] d.t)
        (𝓝[jointContinuation x.D m (· ≤ ·) ×ˢ
          (univ : Set (JointTest (m + 1) x.D.N))] ((d.v, d.t), d.G)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact Filter.Tendsto.mono_left
          (((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto d.t)
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT htchart.1.2] with a ha
        exact ⟨moving_continuation_mem d hs ha.1.le ha.2, mem_univ _⟩
    have hsl := hcont.tendsto.comp hmap
    exact hsl

private theorem sides_price_mono (h j k : ℕ) (hjk : j ≤ k) :
    Sides.price h j ≤ Sides.price h k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hjk)

private theorem sides_absorb_beta (β : ℝ) (h j k : ℕ)
    (hjk : j + (Nat.ceil (β^2) + 2) ≤ k) :
    (1 + β^2) * Sides.price h j ≤ Sides.price h k := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = Nat.ceil (β^2) + 2 := ⟨_, rfl⟩
  rw [← hcdef] at hjk
  have hceil : β^2 ≤ (Nat.ceil (β^2) : ℝ) := Nat.le_ceil _
  have hc : 1 + β^2 ≤ (c : ℝ) := by
    rw [hcdef]; push_cast; linarith
  have hcPow : (c : ℝ) ≤ (2 : ℝ)^c := by
    have h : c < 2^c := Nat.lt_two_pow_self
    exact_mod_cast h.le
  have hm : 1 ≤ (h + 1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos h)
  have hcmul : c ≤ c * (h + 1)^2 := by simpa using Nat.mul_le_mul_left c hm
  have hcPow' : (c : ℝ) ≤ (2 : ℝ)^(c * (h + 1)^2) := by
    calc (c : ℝ) ≤ (2 : ℝ)^c := hcPow
      _ ≤ (2 : ℝ)^(c * (h + 1)^2) :=
        pow_le_pow_right₀ (by norm_num) hcmul
  have hmin : (1 + β^2) * Sides.price h j ≤ Sides.price h (j + c) := by
    unfold Sides.price
    rw [Nat.add_mul, pow_add]
    calc
      (1 + β^2) * (2 : ℝ)^(j * (h + 1)^2)
          ≤ (2 : ℝ)^(c * (h + 1)^2) * (2 : ℝ)^(j * (h + 1)^2) :=
            mul_le_mul_of_nonneg_right (hc.trans hcPow') (by positivity)
      _ = (2 : ℝ)^(j * (h + 1)^2) * (2 : ℝ)^(c * (h + 1)^2) := by ring
  exact hmin.trans (sides_price_mono h (j + c) k hjk)

private theorem moving_incidentVariance_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 ≤ incidentVariance x.D ∧ incidentVariance x.D ≤ s.β^2 := by
  have hN : 1 ≤ (x.D.N : ℝ) := by exact_mod_cast x.D.positiveSize
  have htime : 0 ≤ oldTime x.D ∧ oldTime x.D ≤ 1 := by
    constructor
    · exact sub_nonneg.mpr x.D.timeRange.2
    · exact oldTimeBound x.D
  have hnum : 0 ≤ x.D.β^2 * oldTime x.D :=
    mul_nonneg (sq_nonneg _) htime.1
  have hfrac : ((x.D.N : ℝ) - 1) / (x.D.N : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hβeq : x.D.β = s.β := x.time.2.1
  constructor
  · unfold incidentVariance
    exact div_nonneg (mul_nonneg hnum (by linarith)) (by linarith)
  · rw [incidentVariance, mul_div_assoc]
    calc
      x.D.β^2 * oldTime x.D * (((x.D.N : ℝ) - 1) / (x.D.N : ℝ))
          ≤ x.D.β^2 * oldTime x.D * 1 := mul_le_mul_of_nonneg_left hfrac hnum
      _ ≤ x.D.β^2 := by nlinarith [mul_le_mul_of_nonneg_left htime.2 (sq_nonneg x.D.β)]
      _ = s.β^2 := by rw [hβeq]

private theorem moving_local_price {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h) (j k : ℕ)
    (hstage : (1 + s.β^2) * Sides.price h j ≤ Sides.price h k)
    (hparts : movingBoth (movingBoth movingSplit movingKernelPrice)
      (movingBoth movingTwigPrice movingExteriorPrice) d j)
    (hs : d.strict) {a b : Level} (hab : a ∈ Ioo d.t b)
    (hb : b ∈ Ioo d.t (1:Level)) :
    |d.slope b - d.slope a - (d.jump b - d.jump a)| ≤
      d.price k * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm := by
  dsimp [movingBoth] at hparts
  obtain ⟨⟨hsplit, hkernel⟩, ⟨htwig, hexterior⟩⟩ := hparts
  have ha : a ∈ Ico d.t (1:Level) := ⟨hab.1.le, hab.2.trans hb.2⟩
  have hb' : b ∈ Ico a (1:Level) := ⟨hab.2.le, hb.2⟩
  have hsplitB := hsplit hs b hb
  have hsplitA := hsplit hs a ⟨hab.1, hab.2.trans hb.2⟩
  have hK := hkernel a ha b hb'
  have hT := htwig hs a ha b hb'
  have hE := hexterior hs a ⟨hab.1, hab.2.trans hb.2⟩ b hb'
  have hmono : Monotone (varianceMap x.D) :=
    (WeakClock.of_upper x.geometry.2.1).2.2.2.2.1.monotone
  have hΔ : 0 ≤ (varianceMap x.D b : ℝ) - varianceMap x.D a :=
    sub_nonneg.mpr (hmono hab.2.le)
  have hprice : 0 ≤ d.price j := by
    dsimp [MovingProbe.price]
    exact mul_nonneg (Sides.price_pos h j).le (add_nonneg zero_le_one (Real.sqrt_nonneg _))
  have harm : 0 ≤ d.arm := by
    unfold MovingProbe.arm
    exact add_nonneg (Real.rpow_nonneg (SKSharp.radius_pos x.D.positiveSize).le _)
      (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have hrarm : x.r^(7/5:ℝ) ≤ d.arm := by
    unfold MovingProbe.arm
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  let P := d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a)
  have hP : 0 ≤ P := mul_nonneg hprice hΔ
  have hK' : |-(blend x.D) * (d.kernel b - d.kernel a) - (d.jump b - d.jump a)| ≤ P * d.arm := by
    calc
      _ ≤ d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * x.r^(7/5:ℝ) := hK
      _ ≤ P * d.arm := mul_le_mul_of_nonneg_left hrarm hP
  have hT' : |d.twig b - d.twig a| ≤ P * d.arm := by
    calc
      _ ≤ d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * x.r^(7/5:ℝ) := hT
      _ ≤ P * d.arm := mul_le_mul_of_nonneg_left hrarm hP
  have hE' : |d.exterior b - d.exterior a| ≤ P * d.arm := hE
  have hα : 0 ≤ incidentVariance x.D / 2 :=
    div_nonneg (moving_incidentVariance_bound x).1 (by norm_num)
  have hraw :
      |d.slope b - d.slope a - (d.jump b - d.jump a)| ≤
        d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm *
          (1 + incidentVariance x.D) := by
    rw [hsplitB, hsplitA]
    have heq :
        (-(blend x.D) * d.kernel b + incidentVariance x.D / 2 *
            (d.exterior b - d.twig b)) -
          (-(blend x.D) * d.kernel a + incidentVariance x.D / 2 *
            (d.exterior a - d.twig a)) - (d.jump b - d.jump a) =
        (-(blend x.D) * (d.kernel b - d.kernel a) - (d.jump b - d.jump a)) +
          incidentVariance x.D / 2 *
            ((d.exterior b - d.exterior a) - (d.twig b - d.twig a)) := by ring
    rw [heq]
    have hET : |(d.exterior b - d.exterior a) - (d.twig b - d.twig a)| ≤
        P * d.arm + P * d.arm := by
      calc
        _ ≤ |d.exterior b - d.exterior a| + |d.twig b - d.twig a| := by
            have h1 := abs_add_le (d.exterior b - d.exterior a) (-(d.twig b - d.twig a))
            rw [abs_neg, ← sub_eq_add_neg] at h1
            exact h1
        _ ≤ P * d.arm + P * d.arm := add_le_add hE' hT'
    calc
      _ ≤ |-(blend x.D) * (d.kernel b - d.kernel a) - (d.jump b - d.jump a)| +
          |incidentVariance x.D / 2 *
            ((d.exterior b - d.exterior a) - (d.twig b - d.twig a))| := abs_add_le _ _
      _ = |-(blend x.D) * (d.kernel b - d.kernel a) - (d.jump b - d.jump a)| +
          (incidentVariance x.D / 2) *
            |(d.exterior b - d.exterior a) - (d.twig b - d.twig a)| := by
              rw [abs_mul, abs_of_nonneg hα]
      _ ≤ P * d.arm + (incidentVariance x.D / 2) * (P * d.arm + P * d.arm) :=
          add_le_add hK' (mul_le_mul_of_nonneg_left hET hα)
      _ = d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm *
            (1 + incidentVariance x.D) := by dsimp [P]; ring
  have hinc : 1 + incidentVariance x.D ≤ 1 + s.β^2 := by
    nlinarith [ (moving_incidentVariance_bound x).2 ]
  have hraw' : |d.slope b - d.slope a - (d.jump b - d.jump a)| ≤
      d.price j * (1 + s.β^2) *
        ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm := by
    have hfac : 0 ≤ d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm :=
      mul_nonneg hP harm
    calc
      _ ≤ d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm *
            (1 + incidentVariance x.D) := hraw
      _ ≤ d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm *
            (1 + s.β^2) := mul_le_mul_of_nonneg_left hinc hfac
      _ = d.price j * (1 + s.β^2) *
            ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm := by ring
  have hprice' : d.price j * (1 + s.β^2) ≤ d.price k := by
    dsimp [MovingProbe.price]
    calc
      Sides.price h j * (1 + d.size) * (1 + s.β^2)
          = ((1 + s.β^2) * Sides.price h j) * (1 + d.size) := by ring
      _ ≤ Sides.price h k * (1 + d.size) :=
        mul_le_mul_of_nonneg_right hstage (add_nonneg zero_le_one (Real.sqrt_nonneg _))
  have hfinal :
      d.price j * (1 + s.β^2) *
          ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm ≤
        d.price k * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprice' hΔ) harm
  exact hraw'.trans hfinal

public theorem MovingStrictPrice : SKSharp.MovingStrictPriceStatement := by
  unfold SKSharp.MovingStrictPriceStatement SKSharp.MovingAfter
  intro s j
  let c : ℕ := Nat.ceil (s.β^2) + 2
  filter_upwards [Filter.eventually_ge_atTop (j + c)] with k hk
  refine Filter.Eventually.of_forall (fun n x f h d hparts => ?_)
  have hprice : (1 + s.β^2) * SKSharp.Sides.price h j ≤ SKSharp.Sides.price h k := by
    exact sides_absorb_beta s.β h j k (by simpa [c] using hk)
  dsimp only [SKSharp.movingStrictPrice]
  intro hs q hq
  rcases lt_or_eq_of_le hq.1 with hqt | hqt
  · have hρ : 0 < x.D.ρ := by
      have hO : x.D.ρ = x.ρ := x.time.2.2.1
      have hρ0 : 0 ≤ x.D.ρ := by
        rw [hO]
        exact le_trans (sq_nonneg _) x.hρ
      rcases hρ0.lt_or_eq with h | h
      · exact h
      · have hA : 16 ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
        rw [← h, zero_div] at hA
        norm_num at hA
    have hjump := moving_jump_tendsto d hρ
    have hslope := moving_slope_tendsto d hs (by
      obtain ⟨i, _⟩ := d.last
      exact Fin.pos i)
    let l := 𝓝[>] d.t
    have hL1 : Tendsto (fun a : Level => d.slope q - d.slope a) l
        (𝓝 (d.slope q - d.slope d.t)) := tendsto_const_nhds.sub hslope
    have hL2 : Tendsto (fun a : Level => d.jump q - d.jump a) l
        (𝓝 (d.jump q - 0)) := tendsto_const_nhds.sub hjump
    have hL : Tendsto (fun a : Level =>
        |d.slope q - d.slope a - (d.jump q - d.jump a)|) l
        (𝓝 |d.slope q - d.slope d.t - d.jump q|) := by
      have hinner : Tendsto (fun a : Level =>
          d.slope q - d.slope a - (d.jump q - d.jump a)) l
          (𝓝 (d.slope q - d.slope d.t - d.jump q)) := by
        simpa using hL1.sub hL2
      exact hinner.abs
    have hnear : ∀ᶠ a : Level in l, a ∈ Ioo d.t q := Ioo_mem_nhdsGT hqt
    have hbound : ∀ᶠ a : Level in l,
        |d.slope q - d.slope a - (d.jump q - d.jump a)| ≤
          d.price k * ((varianceMap x.D q : ℝ) - varianceMap x.D d.t) * d.arm := by
      filter_upwards [hnear] with a ha
      have hlocal := moving_local_price d j k hprice hparts hs ha ⟨hqt, hq.2⟩
      have hmono : Monotone (varianceMap x.D) :=
        (WeakClock.of_upper x.geometry.2.1).2.2.2.2.1.monotone
      have hΔa : (varianceMap x.D q : ℝ) - varianceMap x.D a ≤
          (varianceMap x.D q : ℝ) - varianceMap x.D d.t := by
        have hta : (varianceMap x.D d.t : ℝ) ≤ varianceMap x.D a :=
          hmono ha.1.le
        dsimp only [varianceMap] at *
        linarith
      have hpk : 0 ≤ d.price k := by
        dsimp [MovingProbe.price]
        exact mul_nonneg (Sides.price_pos h k).le (add_nonneg zero_le_one (Real.sqrt_nonneg _))
      have harm : 0 ≤ d.arm := by
        unfold MovingProbe.arm
        exact add_nonneg (Real.rpow_nonneg (SKSharp.radius_pos x.D.positiveSize).le _)
          (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
      exact hlocal.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΔa hpk) harm)
    have hne : l.NeBot := nhdsWithin_Ioi_neBot' ⟨q, hqt⟩ le_rfl
    let _ := hne
    exact le_of_tendsto hL hbound
  · subst q
    simp [MovingProbe.jump, MovingProbe.span]

end SKSharp.Short.Proofs
