module
public import SX.Long.Statements.SpineFresh

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper Filter Topology
open scoped Classical ENNReal

noncomputable section

private abbrev Lv := SKUpper.Level

private def gp (n k : ℕ) : Lv :=
  Set.projIcc (0:ℝ) 1 zero_le_one ((k:ℝ)/((n:ℝ)+1))

private lemma gp_val (n k : ℕ) (hk : k ≤ n+1) :
    ((gp n k : Lv) : ℝ) = (k:ℝ)/((n:ℝ)+1) := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h0 : (0:ℝ) ≤ (k:ℝ)/((n:ℝ)+1) := by positivity
  have h1 : (k:ℝ)/((n:ℝ)+1) ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast (by omega : k ≤ n+1)
  unfold gp
  rw [Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]

private lemma gp_zero (n : ℕ) : gp n 0 = 0 := by
  apply Subtype.ext
  rw [gp_val n 0 (by omega)]
  simp

private lemma gp_top (n : ℕ) : gp n (n+1) = 1 := by
  apply Subtype.ext
  rw [gp_val n (n+1) le_rfl]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  push_cast
  simp [hn]

private lemma gp_mono (n k j : ℕ) (hkj : k ≤ j) (hj : j ≤ n+1) : gp n k ≤ gp n j := by
  rw [← Subtype.coe_le_coe, gp_val n k (by omega), gp_val n j hj]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast hkj

private def ix (n : ℕ) (y : Lv) : ℕ := ⌊(y:ℝ)*((n:ℝ)+1)⌋₊

private lemma ix_le (n : ℕ) (y : Lv) : ix n y ≤ n+1 := by
  unfold ix
  have hy : (y:ℝ) ≤ 1 := y.property.2
  have hy0 : (0:ℝ) ≤ (y:ℝ) := y.property.1
  have hn : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
  have hle : (y:ℝ)*((n:ℝ)+1) ≤ ((n+1:ℕ):ℝ) := by
    push_cast
    nlinarith
  exact (Nat.floor_le_floor hle).trans_eq (Nat.floor_natCast _)

private lemma ix_floor_le (n : ℕ) (y : Lv) : ((ix n y : ℕ) : ℝ) ≤ (y:ℝ)*((n:ℝ)+1) :=
  Nat.floor_le (mul_nonneg y.property.1 (by positivity))

private lemma gp_ix_le (n : ℕ) (y : Lv) : gp n (ix n y) ≤ y := by
  rw [← Subtype.coe_le_coe, gp_val n (ix n y) (ix_le n y)]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [div_le_iff₀ hn]
  exact ix_floor_le n y

private lemma ind_iff (n k : ℕ) (hk : k+1 ≤ n+1) (y : Lv) :
    k+1 ≤ ix n y ↔ gp n (k+1) ≤ y := by
  rw [← Subtype.coe_le_coe, gp_val n (k+1) hk]
  unfold ix
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [Nat.le_floor_iff (mul_nonneg y.property.1 hn.le), div_le_iff₀ hn]

private lemma tele_sum (f : ℕ → ℝ) (n J : ℕ) (hJ : J ≤ n+1) :
    f J = f 0 + ∑ k ∈ Finset.range (n+1), (if k+1 ≤ J then f (k+1) - f k else 0) := by
  have hfilter : (Finset.range (n+1)).filter (fun k => k+1 ≤ J) = Finset.range J := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_range_sub f J]
  ring

private lemma decomp_pt (n : ℕ) (f : ℕ → ℝ) (l u : Lv) (h : Lv → ℝ) (y : Lv) :
    (Set.Icc l u).indicator (fun y => f (ix n y) * h y) y =
      f 0 * (Set.Icc l u).indicator h y +
        ∑ k ∈ Finset.range (n+1),
          (f (k+1) - f k) * (Set.Icc (max l (gp n (k+1))) u).indicator h y := by
  by_cases hy : y ∈ Set.Icc l u
  · have hterm : ∀ k ∈ Finset.range (n+1),
        (f (k+1) - f k) * (Set.Icc (max l (gp n (k+1))) u).indicator h y
          = (if k+1 ≤ ix n y then f (k+1) - f k else 0) * h y := by
      intro k hk
      have hk' : k+1 ≤ n+1 := by
        have := Finset.mem_range.mp hk
        omega
      by_cases hg : k+1 ≤ ix n y
      · have hmem : y ∈ Set.Icc (max l (gp n (k+1))) u :=
          ⟨max_le hy.1 ((ind_iff n k hk' y).1 hg), hy.2⟩
        rw [indicator_of_mem hmem]
        simp [hg]
      · have hnmem : y ∉ Set.Icc (max l (gp n (k+1))) u := by
          intro hm
          exact hg ((ind_iff n k hk' y).2 (le_trans (le_max_right _ _) hm.1))
        rw [indicator_of_notMem hnmem]
        simp [hg]
    rw [indicator_of_mem hy, indicator_of_mem hy, Finset.sum_congr rfl hterm,
      ← Finset.sum_mul, tele_sum f n (ix n y) (ix_le n y)]
    ring
  · have hz : ∀ k, (Set.Icc (max l (gp n (k+1))) u).indicator h y = 0 := fun k =>
      indicator_of_notMem (fun hm => hy ⟨le_trans (le_max_left _ _) hm.1, hm.2⟩) _
    rw [indicator_of_notMem hy]
    simp [hz, indicator_of_notMem hy]

private lemma ix_gt (n : ℕ) (y : Lv) : (y:ℝ)*((n:ℝ)+1) < (ix n y : ℝ) + 1 :=
  Nat.lt_floor_add_one _

private lemma gp_ix_tendsto (y : Lv) : Tendsto (fun n : ℕ => gp n (ix n y)) atTop (𝓝 y) := by
  apply tendsto_subtype_rng.2
  have hinv : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow : Tendsto (fun n : ℕ => (y:ℝ) - 1/((n:ℝ)+1)) atTop (𝓝 ((y:ℝ) - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  · have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have e : (y:ℝ) - 1/((n:ℝ)+1) = ((y:ℝ)*((n:ℝ)+1) - 1)/((n:ℝ)+1) := by
      rw [eq_div_iff hn.ne', sub_mul, one_div_mul_cancel hn.ne']
    rw [gp_val n (ix n y) (ix_le n y), e]
    apply div_le_div_of_nonneg_right _ hn.le
    have := ix_gt n y
    linarith
  · rw [gp_val n (ix n y) (ix_le n y)]
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    rw [div_le_iff₀ hn]
    exact ix_floor_le n y

private lemma approx_tendsto (C : Lv → ℝ) (hCc : Continuous C) (t : ℝ) (a : Lv → ℝ)
    (hlip : ∀ x y : Lv, x ≤ y → |a y - a x| ≤ t * (C y - C x)) (y : Lv) :
    Tendsto (fun n : ℕ => a (gp n (ix n y))) atTop (𝓝 (a y)) := by
  have hC : Tendsto (fun n : ℕ => C (gp n (ix n y))) atTop (𝓝 (C y)) :=
    (hCc.tendsto y).comp (gp_ix_tendsto y)
  have hbig : Tendsto (fun n : ℕ => t * (C y - C (gp n (ix n y)))) atTop
      (𝓝 (t * (C y - C y))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hC)
  rw [sub_self, mul_zero] at hbig
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbig
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hlip _ _ (gp_ix_le n y)

private lemma mesh_sum (C : Lv → ℝ) (hCm : Monotone C) (hC2 : C 1 - C 0 ≤ 2) (n : ℕ) :
    (∀ k ∈ Finset.range (n+1), 0 ≤ C (gp n (k+1)) - C (gp n k)) ∧
    ∑ k ∈ Finset.range (n+1), (C (gp n (k+1)) - C (gp n k)) ≤ 2 := by
  constructor
  · intro k hk
    have hk' : k+1 ≤ n+1 := by
      have := Finset.mem_range.mp hk
      omega
    exact sub_nonneg.mpr (hCm (gp_mono n k (k+1) (by omega) hk'))
  · have h := Finset.sum_range_sub (fun k => C (gp n k)) (n+1)
    rw [h, gp_top, gp_zero]
    exact hC2

private def stepInt {α : Type*} (ν : Measure Lv) (H : α → Lv → ℝ) (L U : α → Lv) (z : α) : ℝ :=
  ∫ y in Set.Icc (L z) (U z), H z y ∂ν

private def gStep {α : Type*} (ν : Measure Lv) (a : α → Lv → ℝ) (H : α → Lv → ℝ)
    (l u : α → Lv) (n : ℕ) (z : α) : ℝ :=
  a z (gp n 0) * stepInt ν H l u z +
    ∑ k ∈ Finset.range (n+1), (a z (gp n (k+1)) - a z (gp n k)) *
      stepInt ν H (fun w => max (l w) (gp n (k+1))) u z

private def Rbd {α : Type*} (ν : Measure Lv) (C : Lv → ℝ) (t : ℝ) (H : α → Lv → ℝ)
    (l u : α → Lv) (n : ℕ) (z : α) : ℝ :=
  t * |stepInt ν H l u z| +
    ∑ k ∈ Finset.range (n+1), (t * (C (gp n (k+1)) - C (gp n k))) *
      |stepInt ν H (fun w => max (l w) (gp n (k+1))) u z|

private theorem core {α : Type*} [MeasurableSpace α] {μ : Measure α} {ν : Measure Lv}
    [SFinite ν] [SFinite μ]
    (t K : ℝ) (ht : 0 ≤ t) (C : Lv → ℝ) (hCc : Continuous C) (hCm : Monotone C)
    (hC2 : C 1 - C 0 ≤ 2)
    (l u : α → Lv) (hl : Measurable l) (hu : Measurable u)
    (a : α → Lv → ℝ) (ha : Measurable (Function.uncurry a)) (hat : ∀ z y, |a z y| ≤ t)
    (hlip : ∀ z x y, x ≤ y → |a z y - a z x| ≤ t * (C y - C x))
    (c : α → Lv → ℝ) (hc : Measurable (Function.uncurry c))
    (hca : ∀ᵐ z ∂μ, ∀ᵐ y ∂ν, c z y = (Set.Icc (l z) (u z)).indicator (a z) y)
    (H : α → Lv → ℝ) (hH : Integrable (Function.uncurry H) (μ.prod ν))
    (hP : ∀ l' u' : α → Lv, Measurable l' → Measurable u' →
      Integrable (stepInt ν H l' u') μ ∧ ∫ z, |stepInt ν H l' u' z| ∂μ ≤ K) :
    Integrable (fun p : α × Lv => c p.1 p.2 * H p.1 p.2) (μ.prod ν) ∧
      Integrable (fun z => ∫ y, c z y * H z y ∂ν) μ ∧
      ∫ z, |∫ y, c z y * H z y ∂ν| ∂μ ≤ 3 * t * K := by
  have hK : 0 ≤ K := le_trans (integral_nonneg fun z => abs_nonneg _) (hP l u hl hu).2
  have hacon : ∀ w : Lv, Measurable (fun z => a z w) :=
    fun w => ha.comp (measurable_id.prodMk measurable_const)

  have hcb' : ∀ᵐ z ∂μ, ∀ᵐ y ∂ν, ‖c z y‖ ≤ t := by
    filter_upwards [hca] with z hz
    filter_upwards [hz] with y hy
    rw [hy]
    by_cases hyS : y ∈ Set.Icc (l z) (u z)
    · rw [indicator_of_mem hyS, Real.norm_eq_abs]
      exact hat z y
    · rw [indicator_of_notMem hyS, norm_zero]
      exact ht
  have hset : MeasurableSet {p : α × Lv | ‖c p.1 p.2‖ ≤ t} :=
    measurableSet_le hc.norm measurable_const
  have hcb : ∀ᵐ p ∂(μ.prod ν), ‖c p.1 p.2‖ ≤ t :=
    (Measure.ae_prod_iff_ae_ae hset).2 hcb'
  have hprodI : Integrable (fun p : α × Lv => c p.1 p.2 * H p.1 p.2) (μ.prod ν) := by
    refine Integrable.mono' (hH.norm.const_mul t) (hc.aestronglyMeasurable.mul
      hH.aestronglyMeasurable) ?_
    filter_upwards [hcb] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

  have hI0 : Integrable (stepInt ν H l u) μ := (hP l u hl hu).1
  have hI : ∀ n k, Integrable (stepInt ν H (fun w => max (l w) (gp n (k+1))) u) μ :=
    fun n k => (hP _ _ (hl.max measurable_const) hu).1
  have hI0bd : ∫ z, |stepInt ν H l u z| ∂μ ≤ K := (hP l u hl hu).2
  have hIbd : ∀ n k, ∫ z, |stepInt ν H (fun w => max (l w) (gp n (k+1))) u z| ∂μ ≤ K :=
    fun n k => (hP _ _ (hl.max measurable_const) hu).2

  have hGmeas : ∀ n, AEStronglyMeasurable (gStep ν a H l u n) μ := by
    intro n
    unfold gStep
    refine AEStronglyMeasurable.add ?_ ?_
    · exact AEStronglyMeasurable.mul (hacon _).aestronglyMeasurable hI0.aestronglyMeasurable
    · refine Finset.aestronglyMeasurable_fun_sum _ (fun k _ => ?_)
      exact AEStronglyMeasurable.mul ((hacon _).sub (hacon _)).aestronglyMeasurable
        (hI n k).aestronglyMeasurable
  have hRint : ∀ n, Integrable (Rbd ν C t H l u n) μ := by
    intro n
    have h1 : Integrable (fun z => t * |stepInt ν H l u z|) μ := hI0.abs.const_mul t
    have h2 : Integrable (fun z => ∑ k ∈ Finset.range (n+1),
        (t * (C (gp n (k+1)) - C (gp n k))) *
          |stepInt ν H (fun w => max (l w) (gp n (k+1))) u z|) μ :=
      integrable_finsetSum _ (fun k _ => (hI n k).abs.const_mul _)
    exact h1.add h2
  have hGR : ∀ n z, |gStep ν a H l u n z| ≤ Rbd ν C t H l u n z := by
    intro n z
    unfold gStep Rbd
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hat z (gp n 0)) (abs_nonneg _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk' : k+1 ≤ n+1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact hlip z (gp n k) (gp n (k+1)) (gp_mono n k (k+1) (by omega) hk')
  have hGint : ∀ n, Integrable (gStep ν a H l u n) μ := fun n =>
    Integrable.mono' (hRint n) (hGmeas n) (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hGR n z)

  have hRbound : ∀ n, ∫ z, Rbd ν C t H l u n z ∂μ ≤ 3 * t * K := by
    intro n
    obtain ⟨hnn, hsum⟩ := mesh_sum C hCm hC2 n
    unfold Rbd
    rw [integral_add (hI0.abs.const_mul t)
      (integrable_finsetSum _ (fun k _ => (hI n k).abs.const_mul _)),
      integral_const_mul, integral_finsetSum _ (fun k _ => (hI n k).abs.const_mul _)]
    simp only [integral_const_mul]
    have h1 : t * ∫ z, |stepInt ν H l u z| ∂μ ≤ t * K :=
      mul_le_mul_of_nonneg_left hI0bd ht
    have h2 : ∑ k ∈ Finset.range (n+1), (t * (C (gp n (k+1)) - C (gp n k))) *
        ∫ z, |stepInt ν H (fun w => max (l w) (gp n (k+1))) u z| ∂μ ≤
        ∑ k ∈ Finset.range (n+1), (t * (C (gp n (k+1)) - C (gp n k))) * K :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hIbd n k)
        (mul_nonneg ht (hnn k hk))
    rw [← Finset.sum_mul, ← Finset.mul_sum] at h2
    have h3 : t * (∑ k ∈ Finset.range (n+1), (C (gp n (k+1)) - C (gp n k))) * K ≤ (t * 2) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ht) hK
    nlinarith

  have hdec : ∀ (n : ℕ) (z : α) (y : Lv),
      (Set.Icc (l z) (u z)).indicator (fun y => a z (gp n (ix n y)) * H z y) y =
        a z (gp n 0) * (Set.Icc (l z) (u z)).indicator (H z) y +
          ∑ k ∈ Finset.range (n+1), (a z (gp n (k+1)) - a z (gp n k)) *
            (Set.Icc (max (l z) (gp n (k+1))) (u z)).indicator (H z) y :=
    fun n z y => decomp_pt n (fun k => a z (gp n k)) (l z) (u z) (H z) y
  have hslice : ∀ n, ∀ᵐ z ∂μ, ∫ y in Set.Icc (l z) (u z), a z (gp n (ix n y)) * H z y ∂ν
      = gStep ν a H l u n z := by
    intro n
    filter_upwards [hH.prod_right_ae] with z hz
    have hz2 : Integrable (H z) ν := hz
    have hint1 : Integrable ((Set.Icc (l z) (u z)).indicator (H z)) ν :=
      hz2.indicator measurableSet_Icc
    have hintk : Integrable (fun y => ∑ k ∈ Finset.range (n+1),
        (a z (gp n (k+1)) - a z (gp n k)) *
          (Set.Icc (max (l z) (gp n (k+1))) (u z)).indicator (H z) y) ν :=
      integrable_finsetSum _ (fun k _ => (hz2.indicator measurableSet_Icc).const_mul _)
    have e1 : ∫ y, a z (gp n 0) * (Set.Icc (l z) (u z)).indicator (H z) y ∂ν
        = a z (gp n 0) * stepInt ν H l u z := by
      rw [integral_const_mul]
      unfold stepInt
      rw [integral_indicator measurableSet_Icc]
    have e2 : ∀ k ∈ Finset.range (n+1),
        ∫ y, (a z (gp n (k+1)) - a z (gp n k)) *
          (Set.Icc (max (l z) (gp n (k+1))) (u z)).indicator (H z) y ∂ν
        = (a z (gp n (k+1)) - a z (gp n k)) *
          stepInt ν H (fun w => max (l w) (gp n (k+1))) u z := by
      intro k _
      rw [integral_const_mul]
      unfold stepInt
      rw [integral_indicator measurableSet_Icc]
    rw [← integral_indicator measurableSet_Icc]
    simp only [hdec n z]
    rw [integral_add (hint1.const_mul _) hintk, e1,
      integral_finsetSum _ (fun k _ => (hz2.indicator measurableSet_Icc).const_mul _),
      Finset.sum_congr rfl e2]
    unfold gStep
    rfl

  have hlimz : ∀ᵐ z ∂μ, Tendsto (fun n => ∫ y in Set.Icc (l z) (u z),
      a z (gp n (ix n y)) * H z y ∂ν) atTop (𝓝 (∫ y, c z y * H z y ∂ν)) := by
    filter_upwards [hH.prod_right_ae, hca] with z hz hcz
    have hz2 : Integrable (H z) ν := hz
    have hFF : ∫ y, c z y * H z y ∂ν
        = ∫ y, (Set.Icc (l z) (u z)).indicator (fun y => a z y * H z y) y ∂ν := by
      apply integral_congr_ae
      filter_upwards [hcz] with y hy
      rw [hy]
      by_cases hyS : y ∈ Set.Icc (l z) (u z)
      · simp only [indicator_of_mem hyS]
      · simp only [indicator_of_notMem hyS, zero_mul]
    rw [hFF]
    have hfun : (fun n => ∫ y in Set.Icc (l z) (u z), a z (gp n (ix n y)) * H z y ∂ν)
        = fun n => ∫ y, (Set.Icc (l z) (u z)).indicator
            (fun y => a z (gp n (ix n y)) * H z y) y ∂ν := by
      funext n
      rw [integral_indicator measurableSet_Icc]
    rw [hfun]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => t * ‖H z y‖) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      have hR : AEStronglyMeasurable (fun y => a z (gp n 0) *
          (Set.Icc (l z) (u z)).indicator (H z) y + ∑ k ∈ Finset.range (n+1),
            (a z (gp n (k+1)) - a z (gp n k)) *
              (Set.Icc (max (l z) (gp n (k+1))) (u z)).indicator (H z) y) ν :=
        ((hz2.aestronglyMeasurable.indicator measurableSet_Icc).const_mul _).add
          (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
            (hz2.aestronglyMeasurable.indicator measurableSet_Icc).const_mul _)
      exact hR.congr (Filter.Eventually.of_forall fun y => (hdec n z y).symm)
    · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun y => ?_
      by_cases hyS : y ∈ Set.Icc (l z) (u z)
      · simp only [indicator_of_mem hyS]
        rw [norm_mul, Real.norm_eq_abs (a z (gp n (ix n y)))]
        exact mul_le_mul_of_nonneg_right (hat z _) (norm_nonneg _)
      · simp only [indicator_of_notMem hyS, norm_zero]
        exact mul_nonneg ht (norm_nonneg _)
    · exact hz2.norm.const_mul t
    · refine Filter.Eventually.of_forall fun y => ?_
      by_cases hyS : y ∈ Set.Icc (l z) (u z)
      · simp only [indicator_of_mem hyS]
        exact (approx_tendsto C hCc t (a z) (fun x y hxy => hlip z x y hxy) y).mul_const
          (H z y)
      · simp only [indicator_of_notMem hyS]
        exact tendsto_const_nhds

  have hGlim : ∀ᵐ z ∂μ, Tendsto (fun n => gStep ν a H l u n z) atTop
      (𝓝 (∫ y, c z y * H z y ∂ν)) := by
    filter_upwards [hlimz, ae_all_iff.2 hslice] with z hz hs
    have e : (fun n => gStep ν a H l u n z)
        = fun n => ∫ y in Set.Icc (l z) (u z), a z (gp n (ix n y)) * H z y ∂ν :=
      funext fun n => (hs n).symm
    rw [e]
    exact hz

  have hFatou : ∫⁻ z, ENNReal.ofReal ‖∫ y, c z y * H z y ∂ν‖ ∂μ
      ≤ ENNReal.ofReal (3 * t * K) := by
    have h1 : ∫⁻ z, ENNReal.ofReal ‖∫ y, c z y * H z y ∂ν‖ ∂μ =
        ∫⁻ z, liminf (fun n => ENNReal.ofReal ‖gStep ν a H l u n z‖) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hGlim] with z hz
      exact ((ENNReal.tendsto_ofReal ((continuous_norm.tendsto _).comp hz)).liminf_eq).symm
    have h2 : ∫⁻ z, liminf (fun n => ENNReal.ofReal ‖gStep ν a H l u n z‖) atTop ∂μ ≤
        liminf (fun n => ∫⁻ z, ENNReal.ofReal ‖gStep ν a H l u n z‖ ∂μ) atTop :=
      lintegral_liminf_le' fun n =>
        ENNReal.measurable_ofReal.comp_aemeasurable (hGmeas n).norm.aemeasurable
    have h3 : ∀ n, ∫⁻ z, ENNReal.ofReal ‖gStep ν a H l u n z‖ ∂μ
        ≤ ENNReal.ofReal (3 * t * K) := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hGint n).norm
        (Filter.Eventually.of_forall fun z => norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc ∫ z, ‖gStep ν a H l u n z‖ ∂μ ≤ ∫ z, Rbd ν C t H l u n z ∂μ := by
            apply integral_mono (hGint n).norm (hRint n)
            intro z
            simp only [Real.norm_eq_abs]
            exact hGR n z
        _ ≤ 3 * t * K := hRbound n
    rw [h1]
    exact le_trans h2
      (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
        (Filter.Eventually.of_forall h3)))

  have hFaesm : AEStronglyMeasurable (fun z => ∫ y, c z y * H z y ∂ν) μ :=
    hprodI.aestronglyMeasurable.integral_prod_right'
  have hFfin : ∫⁻ z, ‖∫ y, c z y * H z y ∂ν‖ₑ ∂μ ≤ ENNReal.ofReal (3 * t * K) := by
    have e : ∫⁻ z, ‖∫ y, c z y * H z y ∂ν‖ₑ ∂μ
        = ∫⁻ z, ENNReal.ofReal ‖∫ y, c z y * H z y ∂ν‖ ∂μ := by
      apply lintegral_congr
      intro z
      rw [ofReal_norm]
    rw [e]
    exact hFatou
  have hFint : Integrable (fun z => ∫ y, c z y * H z y ∂ν) μ :=
    ⟨hFaesm, lt_of_le_of_lt hFfin ENNReal.ofReal_lt_top⟩
  refine ⟨hprodI, hFint, ?_⟩
  have habs : ∫ z, |∫ y, c z y * H z y ∂ν| ∂μ = ∫ z, ‖∫ y, c z y * H z y ∂ν‖ ∂μ := by
    simp only [Real.norm_eq_abs]
  rw [habs, integral_norm_eq_lintegral_enorm hFaesm]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (by norm_num) ht) hK) hFfin

end

open SKSharp.Long.Spine in

private lemma clock_facts (d : SKSharp.Long.Row) :
    Continuous (clockSum d) ∧ Monotone (clockSum d) ∧ clockSum d 1 - clockSum d 0 ≤ 2 := by
  obtain ⟨e, he⟩ := d.geo.clock.2.2.2.1
  have hvm : Continuous (varianceMap d.D) := by
    have heq : (varianceMap d.D) = (⇑e) := funext fun q => (he q).symm
    rw [heq]
    exact e.continuous
  have hvmc : Continuous (fun q : Lv => (varianceMap d.D q : ℝ)) :=
    continuous_subtype_val.comp hvm
  have hcdfc : Continuous (fun q : Lv => cdf d.D (q : ℝ)) := d.geo.mass.2.2.2.1
  have hmono : StrictMono (varianceMap d.D) := d.geo.clock.2.2.2.2.1
  have hcont : Continuous (clockSum d) := by
    unfold clockSum
    exact hvmc.add hcdfc
  have hmon : Monotone (clockSum d) := by
    intro p q hpq
    unfold clockSum
    apply add_le_add
    · exact Subtype.coe_le_coe.2 (hmono.monotone hpq)
    · exact Paper.parisiCDF_monotone d.D.profile.val (Subtype.coe_le_coe.2 hpq)
  have hv1 : (varianceMap d.D 1 : ℝ) = 1 := by
    rw [d.geo.clock.2.2.2.2.2.2.1]
    simp
  have hv0 : (varianceMap d.D 0 : ℝ) = 0 := by
    rw [d.geo.clock.2.2.2.2.2.1]
    simp
  have c1 : cdf d.D ((1:Lv):ℝ) ≤ 1 := Paper.parisiCDF_le_one d.D.profile.val _
  have c1' : 0 ≤ cdf d.D ((1:Lv):ℝ) := Paper.parisiCDF_nonneg d.D.profile.val _
  have c0 : cdf d.D ((0:Lv):ℝ) ≤ 1 := Paper.parisiCDF_le_one d.D.profile.val _
  have c0' : 0 ≤ cdf d.D ((0:Lv):ℝ) := Paper.parisiCDF_nonneg d.D.profile.val _
  have hbound : clockSum d 1 - clockSum d 0 ≤ 2 := by
    unfold clockSum
    linarith
  exact ⟨hcont, hmon, hbound⟩

open SKSharp.Long.Spine in

public theorem SpineWeighted : SKSharp.Long.Spine.WeightedStatement := by
  intro d t hd _hb hT s b w hw
  obtain ⟨P, hPv, hPj⟩ := hT s b w hw
  refine ⟨P, hPv, fun j c hc => ?_⟩
  obtain ⟨hcm, l, u, a, hl, hu, ha, hat, hlip, hcae⟩ := hc
  obtain ⟨hHint, hHpaid⟩ := hPj j
  have ht : 0 ≤ t := le_trans (abs_nonneg _) (hat ((0:Lv), (0:Lv)) 0)
  obtain ⟨hcont, hmon, hC2⟩ := clock_facts d
  have hca : ∀ᵐ z ∂(law d s), ∀ᵐ y ∂(freeMeasure d.D),
      c z y = (Set.Icc (l z) (u z)).indicator (a z) y := by
    filter_upwards [(hd.bounds s).2.2.2.2.2] with z hz
    exact hcae z hz
  have hlawfin : IsFiniteMeasure (law d s) := (hd.bounds s).1
  have hfreefin : IsFiniteMeasure (freeMeasure d.D) := by
    unfold freeMeasure
    infer_instance
  have hP : ∀ l' u' : LongList → Lv, Measurable l' → Measurable u' →
      Integrable (stepInt (freeMeasure d.D) (response d P j) l' u') (law d s) ∧
        ∫ z, |stepInt (freeMeasure d.D) (response d P j) l' u' z| ∂(law d s)
          ≤ t * amplitude d b / d.M :=
    fun l' u' hl' hu' => hHpaid l' u' hl' hu'
  obtain ⟨h1, h2, h3⟩ := core (μ := law d s) (ν := freeMeasure d.D) t (t * amplitude d b / d.M)
    ht (clockSum d) hcont hmon hC2 l u hl hu a ha hat hlip c hcm hca
    (response d P j) hHint hP
  exact ⟨h1, h2, h3.trans (le_of_eq (by ring))⟩

end SKSharp.Long.Proofs
