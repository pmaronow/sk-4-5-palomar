module
public import SX.EarlyLong.Statements.Pairing

namespace SKSharp.EarlyLong.Proofs

open Filter Set MeasureTheory SKUpper Topology

noncomputable section

private lemma pv_level_one_val : ((1 : Level) : ℝ) = 1 := rfl

private lemma pv_le_one (z : Level) : z ≤ 1 := by
  rw [← Subtype.coe_le_coe, pv_level_one_val]
  exact z.2.2

private def pvMesh (M j : ℕ) : ℝ := min ((j : ℝ) / (M : ℝ)) 1

private lemma pvMesh_mem (M j : ℕ) : pvMesh M j ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one, min_le_right _ _⟩

private def pvPt (M j : ℕ) : Level := ⟨pvMesh M j, pvMesh_mem M j⟩

private lemma pvPt_val (M j : ℕ) : ((pvPt M j : Level) : ℝ) = pvMesh M j := rfl

private lemma pvPt_mono (M : ℕ) : Monotone (pvPt M) := by
  intro i j hij
  rw [← Subtype.coe_le_coe, pvPt_val, pvPt_val]
  unfold pvMesh
  exact min_le_min (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)) le_rfl

private lemma pv_Icc_zero (M : ℕ) : Icc (pvPt M 0) 1 = univ := by
  have h0 : pvMesh M 0 = 0 := by
    simp only [pvMesh, Nat.cast_zero, zero_div]
    exact min_eq_left zero_le_one
  ext z
  simp only [mem_Icc, mem_univ, iff_true]
  refine ⟨?_, pv_le_one z⟩
  rw [← Subtype.coe_le_coe, pvPt_val, h0]
  exact z.2.1

private lemma pv_pt_le_iff (M j : ℕ) (hM : 0 < M) (hj : j ≤ M) (z : Level) :
    pvPt M j ≤ z ↔ j ≤ ⌊(M : ℝ) * (z : ℝ)⌋₊ := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmesh : pvMesh M j = (j : ℝ) / (M : ℝ) := by
    unfold pvMesh
    apply min_eq_left
    rw [div_le_one hMr]
    exact_mod_cast hj
  have hz0 : (0 : ℝ) ≤ (M : ℝ) * (z : ℝ) := mul_nonneg hMr.le z.2.1
  rw [Nat.le_floor_iff hz0, ← Subtype.coe_le_coe, pvPt_val, hmesh, div_le_iff₀ hMr, mul_comm]

private lemma pv_sum_ite (f : ℕ → ℝ) (K : ℕ) :
    ∀ M, K ≤ M → ∑ j ∈ Finset.range M, f j * (if j < K then 1 else 0)
      = ∑ j ∈ Finset.range K, f j := by
  intro M hKM
  induction M, hKM using Nat.le_induction with
  | base =>
    exact Finset.sum_congr rfl fun j hj => by
      simp [Finset.mem_range.mp hj]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    simp [show ¬ (m < K) by omega]

private lemma pv_indicator_one_mul (s : Set Level) (g : Level → ℝ) (z : Level) :
    s.indicator (fun _ => (1 : ℝ)) z * g z = s.indicator g z := by
  by_cases h : z ∈ s <;> simp [h]

private def pvStep (a : Level → ℝ) (M : ℕ) (z : Level) : ℝ :=
  a (pvPt M 0) + ∑ j ∈ Finset.range M,
    (a (pvPt M (j + 1)) - a (pvPt M j)) * (Icc (pvPt M (j + 1)) 1).indicator (fun _ => (1 : ℝ)) z

private lemma pv_step_eq (a : Level → ℝ) (M : ℕ) (hM : 0 < M) (z : Level) :
    pvStep a M z = a (pvPt M ⌊(M : ℝ) * (z : ℝ)⌋₊) := by
  have hKM : ⌊(M : ℝ) * (z : ℝ)⌋₊ ≤ M :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg M) z.2.2)
  have hind : ∀ j ∈ Finset.range M,
      (Icc (pvPt M (j + 1)) 1).indicator (fun _ => (1 : ℝ)) z
        = if j < ⌊(M : ℝ) * (z : ℝ)⌋₊ then 1 else 0 := by
    intro j hj
    have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
    have hmem : z ∈ Icc (pvPt M (j + 1)) 1 ↔ j < ⌊(M : ℝ) * (z : ℝ)⌋₊ := by
      rw [mem_Icc, and_iff_left (pv_le_one z), pv_pt_le_iff M (j + 1) hM hjM z]
      omega
    by_cases h : j < ⌊(M : ℝ) * (z : ℝ)⌋₊
    · simp [h, indicator_of_mem (hmem.2 h)]
    · simp [h, indicator_of_notMem (fun hz => h (hmem.1 hz))]
  have hsum : ∑ j ∈ Finset.range M,
      (a (pvPt M (j + 1)) - a (pvPt M j)) * (Icc (pvPt M (j + 1)) 1).indicator (fun _ => (1 : ℝ)) z
      = ∑ j ∈ Finset.range M,
        (a (pvPt M (j + 1)) - a (pvPt M j)) * (if j < ⌊(M : ℝ) * (z : ℝ)⌋₊ then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [hind j hj]
  have hA : ∑ j ∈ Finset.range M, (a (pvPt M (j + 1)) - a (pvPt M j)) *
        (if j < ⌊(M : ℝ) * (z : ℝ)⌋₊ then 1 else 0)
      = ∑ j ∈ Finset.range ⌊(M : ℝ) * (z : ℝ)⌋₊, (a (pvPt M (j + 1)) - a (pvPt M j)) :=
    pv_sum_ite (fun j => a (pvPt M (j + 1)) - a (pvPt M j)) _ M hKM
  have hT : ∑ j ∈ Finset.range ⌊(M : ℝ) * (z : ℝ)⌋₊, (a (pvPt M (j + 1)) - a (pvPt M j))
      = a (pvPt M ⌊(M : ℝ) * (z : ℝ)⌋₊) - a (pvPt M 0) :=
    Finset.sum_range_sub (fun j => a (pvPt M j)) _
  unfold pvStep
  rw [hsum, hA, hT]
  ring

private lemma pv_step_measurable (a : Level → ℝ) (M : ℕ) : Measurable (pvStep a M) := by
  unfold pvStep
  refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
  exact measurable_const.mul (measurable_const.indicator measurableSet_Icc)

private lemma pv_integral (ν : Measure Level) (a g : Level → ℝ) (M : ℕ) (hg : Integrable g ν) :
    ∫ z, pvStep a M z * g z ∂ν = a (pvPt M 0) * ∫ z, g z ∂ν +
      ∑ j ∈ Finset.range M,
        (a (pvPt M (j + 1)) - a (pvPt M j)) * ∫ z in Icc (pvPt M (j + 1)) 1, g z ∂ν := by
  have hpt : (fun z => pvStep a M z * g z) = fun z => a (pvPt M 0) * g z +
      ∑ j ∈ Finset.range M,
        (a (pvPt M (j + 1)) - a (pvPt M j)) * (Icc (pvPt M (j + 1)) 1).indicator g z := by
    funext z
    unfold pvStep
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, pv_indicator_one_mul]
  have h1 : Integrable (fun z => a (pvPt M 0) * g z) ν := hg.const_mul _
  have h2 : ∀ j ∈ Finset.range M, Integrable (fun z =>
      (a (pvPt M (j + 1)) - a (pvPt M j)) * (Icc (pvPt M (j + 1)) 1).indicator g z) ν :=
    fun j _ => (hg.indicator measurableSet_Icc).const_mul _
  rw [hpt, integral_add h1 (integrable_finsetSum _ h2), integral_const_mul,
    integral_finsetSum _ h2]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_indicator measurableSet_Icc]

private lemma pv_sum_abs (a : Level → ℝ) (M : ℕ)
    (hvar : eVariationOn a univ ≤ ENNReal.ofReal 1) :
    ∑ j ∈ Finset.range M, |a (pvPt M (j + 1)) - a (pvPt M j)| ≤ 1 := by
  have h1 : ∑ j ∈ Finset.range M, edist (a (pvPt M (j + 1))) (a (pvPt M j))
      ≤ eVariationOn a univ :=
    eVariationOn.sum_le (pvPt_mono M) (fun _ => mem_univ _)
  have h2 : ENNReal.ofReal (∑ j ∈ Finset.range M, |a (pvPt M (j + 1)) - a (pvPt M j)|)
      ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
    calc ∑ j ∈ Finset.range M, ENNReal.ofReal |a (pvPt M (j + 1)) - a (pvPt M j)|
        = ∑ j ∈ Finset.range M, edist (a (pvPt M (j + 1))) (a (pvPt M j)) :=
          Finset.sum_congr rfl fun j _ => by rw [edist_dist, Real.dist_eq]
      _ ≤ eVariationOn a univ := h1
      _ ≤ ENNReal.ofReal 1 := hvar
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h2

private lemma pv_bound (ν : Measure Level) (a g : Level → ℝ) (S : ℝ) (M : ℕ)
    (hg : Integrable g ν) (ha : ∀ z, |a z| ≤ 1)
    (hvar : ∑ j ∈ Finset.range M, |a (pvPt M (j + 1)) - a (pvPt M j)| ≤ 1)
    (hS : ∀ y, |∫ z in Icc y 1, g z ∂ν| ≤ S) (hS0 : 0 ≤ S) :
    |∫ z, pvStep a M z * g z ∂ν| ≤ 2 * S := by
  rw [pv_integral ν a g M hg]
  have hI0 : |∫ z, g z ∂ν| ≤ S := by
    have h := hS (pvPt M 0)
    rwa [pv_Icc_zero M, setIntegral_univ] at h
  have h1 : |a (pvPt M 0) * ∫ z, g z ∂ν| ≤ S := by
    rw [abs_mul]
    calc |a (pvPt M 0)| * |∫ z, g z ∂ν| ≤ 1 * S :=
          mul_le_mul (ha _) hI0 (abs_nonneg _) zero_le_one
      _ = S := one_mul S
  have h2 : |∑ j ∈ Finset.range M,
      (a (pvPt M (j + 1)) - a (pvPt M j)) * ∫ z in Icc (pvPt M (j + 1)) 1, g z ∂ν| ≤ S := by
    calc |∑ j ∈ Finset.range M,
          (a (pvPt M (j + 1)) - a (pvPt M j)) * ∫ z in Icc (pvPt M (j + 1)) 1, g z ∂ν|
        ≤ ∑ j ∈ Finset.range M,
          |(a (pvPt M (j + 1)) - a (pvPt M j)) * ∫ z in Icc (pvPt M (j + 1)) 1, g z ∂ν| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range M, |a (pvPt M (j + 1)) - a (pvPt M j)| * S :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hS _) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range M, |a (pvPt M (j + 1)) - a (pvPt M j)|) * S :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * S := mul_le_mul_of_nonneg_right hvar hS0
      _ = S := one_mul S
  calc |a (pvPt M 0) * ∫ z, g z ∂ν + ∑ j ∈ Finset.range M,
          (a (pvPt M (j + 1)) - a (pvPt M j)) * ∫ z in Icc (pvPt M (j + 1)) 1, g z ∂ν|
      ≤ |a (pvPt M 0) * ∫ z, g z ∂ν| + |∑ j ∈ Finset.range M,
          (a (pvPt M (j + 1)) - a (pvPt M j)) * ∫ z in Icc (pvPt M (j + 1)) 1, g z ∂ν| :=
        abs_add_le _ _
    _ ≤ S + S := add_le_add h1 h2
    _ = 2 * S := by ring

private lemma pv_floor_tendsto (z : Level) :
    Tendsto (fun n : ℕ => pvMesh (n + 1) ⌊((n + 1 : ℕ) : ℝ) * (z : ℝ)⌋₊) atTop (𝓝 (z : ℝ)) := by
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := z.2.1
  have hz1 : (z : ℝ) ≤ 1 := z.2.2
  have hlow : Tendsto (fun n : ℕ => (z : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (z : ℝ)) := by
    have h := (tendsto_const_nhds (x := (z : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · refine fun n => ?_
    dsimp only
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hk2 : ((n + 1 : ℕ) : ℝ) * (z : ℝ) < (⌊((n + 1 : ℕ) : ℝ) * (z : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : (z : ℝ) - 1 / ((n : ℝ) + 1) = (z : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_succ]
    rw [hcast]
    unfold pvMesh
    refine le_min ?_ ?_
    · rw [le_div_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne']
      linarith
    · have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
  · refine fun n => ?_
    dsimp only
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hk1 : (⌊((n + 1 : ℕ) : ℝ) * (z : ℝ)⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (z : ℝ) :=
      Nat.floor_le (mul_nonneg hN.le hz0)
    unfold pvMesh
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ hN]
    linarith

private lemma pv_pt_tendsto (z : Level) :
    Tendsto (fun n : ℕ => pvPt (n + 1) ⌊((n + 1 : ℕ) : ℝ) * (z : ℝ)⌋₊) atTop (𝓝 z) :=
  tendsto_subtype_rng.2 (pv_floor_tendsto z)

private lemma pv_core (ν : Measure Level) (hatom : ∀ z, ν {z} = 0) (g a : Level → ℝ) (S : ℝ)
    (hg : Integrable g ν) (ha : SKSharp.EL.weightBV a 1)
    (hS : ∀ y, |∫ z in Icc y 1, g z ∂ν| ≤ S) :
    |∫ z, a z * g z ∂ν| ≤ 2 * S := by
  unfold SKSharp.EL.weightBV at ha
  obtain ⟨hmeas, hbd, hvar⟩ := ha
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 1)
  have : NullSingletonClass ν := ⟨hatom⟩
  have hBV : BoundedVariationOn a univ := by
    show eVariationOn a univ ≠ ⊤
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar
  have hcount : Set.Countable {z : Level | ¬ ContinuousAt a z} :=
    BoundedVariationOn.countable_not_continuousAt hBV
  have hae : ∀ᵐ z ∂ν, ContinuousAt a z := ae_iff.2 (hcount.measure_zero ν)
  have hF : ∀ n : ℕ, AEStronglyMeasurable (fun z => pvStep a (n + 1) z * g z) ν := fun n =>
    (pv_step_measurable a (n + 1)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ z ∂ν, ‖pvStep a (n + 1) z * g z‖ ≤ (fun z => |g z|) z :=
    fun n => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, pv_step_eq a (n + 1) (Nat.succ_pos n) z]
      exact mul_le_of_le_one_left (abs_nonneg _) (hbd _)
  have hlim : ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => pvStep a (n + 1) z * g z) atTop
      (𝓝 ((fun z => a z * g z) z)) := by
    filter_upwards [hae] with z hz
    have h2 : Tendsto (fun n : ℕ => a (pvPt (n + 1) ⌊((n + 1 : ℕ) : ℝ) * (z : ℝ)⌋₊))
        atTop (𝓝 (a z)) :=
      hz.tendsto.comp (pv_pt_tendsto z)
    have h1 : Tendsto (fun n : ℕ => pvStep a (n + 1) z) atTop (𝓝 (a z)) :=
      Tendsto.congr (fun n => (pv_step_eq a (n + 1) (Nat.succ_pos n) z).symm) h2
    exact h1.mul_const (g z)
  have hDCT := tendsto_integral_of_dominated_convergence (fun z => |g z|) hF hg.abs hbound hlim
  have hle : ∀ n : ℕ, |∫ z, pvStep a (n + 1) z * g z ∂ν| ≤ 2 * S := fun n =>
    pv_bound ν a g S (n + 1) hg hbd (pv_sum_abs a (n + 1) hvar) hS hS0
  have habs := (continuous_abs.tendsto _).comp hDCT
  exact le_of_tendsto' habs hle

public theorem PairingVariation : SKSharp.EL.PairingVariationStatement := by
  unfold SKSharp.EL.PairingVariationStatement
  intro ν _ hatom g a S hg ha hS
  exact pv_core ν hatom g a S hg ha hS

end

end SKSharp.EarlyLong.Proofs
