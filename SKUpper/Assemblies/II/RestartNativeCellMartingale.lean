module
public import SKUpper.Assemblies.II.FiniteSchemeRestartEventCross
public import SKUpper.Assemblies.II.RestartRawCellCover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped ENNReal NNReal Topology

namespace SKUpper

def nativeGridSpinPrediction {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ)
    (β t : ℝ) (ht : t ≤ 1) (a : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (v : Configuration n → ℝ)
    (q : Paper.Overlap) (w : VectorDisorderBrownianSample n) : ℝ :=
  ∫ σ, v σ ∂cavityVectorEndpointSpinKernel
    (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht q
    (p, vectorRestartState (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht a p x
      ((q : ℝ) - (a : ℝ)).toNNReal w)

theorem nativeGridSpinPrediction_pair_of_cell {n : ℕ}
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (a : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n) (v : Configuration n → ℝ)
    (i : ℕ) (hi : i ≤ vectorDyadicIndex j + 2) {q r : Paper.Overlap}
    (haq : a ≤ q) (hqr : q ≤ r)
    (hq : (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q i ≤ (q : ℝ))
    (hr : (r : ℝ) ≤ (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q (i + 1))
    (Z : VectorDisorderBrownianSample n → ℝ)
    (hZ : Measurable[vectorBrownianFiltration n ((q : ℝ) - (a : ℝ)).toNNReal] Z)
    (K : ℝ≥0) (hK : ∀ w, ‖Z w‖ ≤ K) :
    (∫ w, Z w * nativeGridSpinPrediction μ j β t ht.le a p x v q w
      ∂vectorDisorderBrownianMeasure n) =
    ∫ w, Z w * nativeGridSpinPrediction μ j β t ht.le a p x v r w
      ∂vectorDisorderBrownianMeasure n := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let G := vectorBackwardMean s β t v (i + 1)
  let X := vectorRestartState (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le a p x
  let P := vectorDisorderBrownianMeasure n
  let N (w : VectorDisorderBrownianSample n) := G (p, X ((s.q (i + 1)) - (a : ℝ)).toNNReal w)
  obtain ⟨hG⟩ := boundedC3_vectorBackwardMean s β t v (i+1)
  obtain ⟨B, hB, hB0⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ σ, ‖v σ‖ ≤ B := by
    classical
    let B := ∑ σ : Configuration n, ‖v σ‖
    refine ⟨B, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun σ => ?_⟩
    exact Finset.single_le_sum (fun u _ => norm_nonneg (v u)) (Finset.mem_univ σ)
  have haux (u : Paper.Overlap) (hau : a ≤ u) (hu : (u : ℝ) ∈ Icc (s.q i) (s.q (i+1)))
      (hZu : Measurable[vectorBrownianFiltration n ((u : ℝ) - (a : ℝ)).toNNReal] Z) :
      (∫ w, Z w * N w ∂P) =
        ∫ w, Z w * nativeGridSpinPrediction μ j β t ht.le a p x v u w ∂P := by
    let M := nativeGridSpinPrediction μ j β t ht.le a p x v u
    have hZero := vectorRestart_grid_cell_backward_identity μ j β t hβ ht a p x i hi
      (u : ℝ) hu (show (a : ℝ) ≤ (u : ℝ) from hau) hG Z hZu K hK
    have hZmeas := hZu.mono ((vectorBrownianFiltration n).le _) le_rfl
    have hMmeas : Measurable M := by
      have hmV : Measurable v := measurable_of_finite v
      have he := hmV.stronglyMeasurable.integral_kernel
        (κ := cavityVectorEndpointSpinKernel (Paper.parisiGridMeasure μ (vectorDyadicIndex j))
          β t ht.le u)
      exact he.measurable.comp (measurable_const.prodMk
        (((stronglyAdapted_vectorRestartState _ β t ht.le a p x) _).mono
          ((vectorBrownianFiltration n).le _)).measurable)
    have hM_bound (w : VectorDisorderBrownianSample n) : ‖M w‖ ≤ B := by
      unfold M nativeGridSpinPrediction
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ :=
          cavityVectorEndpointSpinKernel
            (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le u
              (p, X ((u : ℝ) - (a : ℝ)).toNNReal w)) (.of_forall hB0)
    have hZM : Integrable (fun w => Z w * M w) P :=
      (integrable_const ((K : ℝ) * B)).mono' (hZmeas.mul hMmeas).aestronglyMeasurable
        (.of_forall fun w => by rw [norm_mul]; exact mul_le_mul (hK w) (hM_bound w) (norm_nonneg _) K.coe_nonneg)
    have hZN_sub : Integrable (fun w => Z w * (N w - M w)) P := by
      refine hZero.1.congr (.of_forall fun w => ?_)
      simp only [N, G, X]
      rw [show M w = _ from grid_endpointMean_eq_openCellResponse μ j β t hβ ht u p
        (X ((u : ℝ) - (a : ℝ)).toNNReal w) v i hi hu]
    have hZN : Integrable (fun w => Z w * N w) P := by
      simpa only [Pi.add_def, mul_sub, sub_add_cancel] using hZN_sub.add hZM
    have hEq : (∫ w, Z w * (N w - M w) ∂P) = 0 := by
      refine (integral_congr_ae (.of_forall fun w => ?_)).trans hZero.2
      simp only [N, G, X]
      rw [show M w = _ from grid_endpointMean_eq_openCellResponse μ j β t hβ ht u p
        (X ((u : ℝ) - (a : ℝ)).toNNReal w) v i hi hu]
    simp_rw [mul_sub] at hEq
    exact sub_eq_zero.mp ((integral_sub hZN hZM).symm.trans hEq)
  have hq' : (q : ℝ) ∈ Icc (s.q i) (s.q (i + 1)) :=
    ⟨hq, (show (q : ℝ) ≤ (r : ℝ) from hqr).trans hr⟩
  have hr' : (r : ℝ) ∈ Icc (s.q i) (s.q (i + 1)) :=
    ⟨hq.trans (show (q : ℝ) ≤ (r : ℝ) from hqr), hr⟩
  exact (haux q haq hq' hZ).symm.trans (haux r (haq.trans hqr) hr'
    (hZ.mono ((vectorBrownianFiltration n).mono
      (Real.toNNReal_le_toNNReal (sub_le_sub_right (show (q : ℝ) ≤ (r : ℝ) from hqr) _))) le_rfl))

def nativeGridLevel (μ : Paper.ParisiMeasure) (j k : ℕ) : Paper.Overlap :=
  projIcc 0 1 zero_le_one
    ((Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q (min k (vectorDyadicIndex j + 3)))

private theorem nativeGridReal_mono (μ : Paper.ParisiMeasure) (j : ℕ) :
    Monotone (fun k => (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q
      (min k (vectorDyadicIndex j + 3))) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : k < vectorDyadicIndex j + 3
  · simp only [min_eq_left h.le, min_eq_left (Nat.succ_le_iff.mpr h)]
    exact (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q_mono k (by omega)
  · rw [min_eq_right (Nat.le_of_not_gt h), min_eq_right (by omega : vectorDyadicIndex j+3 ≤ k+1)]

theorem coe_nativeGridLevel (μ : Paper.ParisiMeasure) (j k : ℕ) :
    ((nativeGridLevel μ j k : Paper.Overlap) : ℝ) =
      (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q (min k (vectorDyadicIndex j + 3)) := by
  let N := vectorDyadicIndex j + 3
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  have hm := nativeGridReal_mono μ j
  have h₀ := hm (Nat.zero_le k)
  change s.q (min 0 N) ≤ s.q (min k N) at h₀
  rw [Nat.zero_min, s.q_zero] at h₀
  have hi := hm (show min k N ≤ N from min_le_right _ _)
  change s.q (min (min k N) N) ≤ s.q (min N N) at hi
  rw [min_eq_left (min_le_right k N), min_self, show s.q N = 1 from s.q_top] at hi
  exact congrArg Subtype.val (projIcc_of_mem _ ⟨h₀, hi⟩)

theorem nativeGridLevel_mono (μ : Paper.ParisiMeasure) (j : ℕ) :
    Monotone (nativeGridLevel μ j) := by
  intro k l hkl
  change (nativeGridLevel μ j k : ℝ) ≤ (nativeGridLevel μ j l : ℝ)
  simp only [coe_nativeGridLevel]
  exact nativeGridReal_mono μ j hkl

theorem nativeGridLevel_zero (μ : Paper.ParisiMeasure) (j : ℕ) :
    nativeGridLevel μ j 0 = 0 := by
  apply Subtype.ext
  rw [coe_nativeGridLevel, Nat.zero_min, (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q_zero]
  rfl

theorem nativeGridLevel_last (μ : Paper.ParisiMeasure) (j : ℕ) :
    nativeGridLevel μ j (vectorDyadicIndex j + 3) = 1 := by
  apply Subtype.ext
  rw [coe_nativeGridLevel, min_self, (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q_top]
  rfl

theorem nativeGridSpinPrediction_pair {n : ℕ}
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (a : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n) (v : Configuration n → ℝ)
    {q r : Paper.Overlap} (haq : a ≤ q) (hqr : q ≤ r)
    (Z : VectorDisorderBrownianSample n → ℝ)
    (hZ : Measurable[vectorBrownianFiltration n ((q : ℝ) - (a : ℝ)).toNNReal] Z)
    (K : ℝ≥0) (hK : ∀ w, ‖Z w‖ ≤ K) :
    (∫ w, Z w * nativeGridSpinPrediction μ j β t ht.le a p x v q w
      ∂vectorDisorderBrownianMeasure n) =
    ∫ w, Z w * nativeGridSpinPrediction μ j β t ht.le a p x v r w
      ∂vectorDisorderBrownianMeasure n := by
  let N := vectorDyadicIndex j + 3
  obtain ⟨cut, hcut, hcut₀, hcutN, hinside⟩ :=
    exists_cropped_interval_cuts (nativeGridLevel μ j) (nativeGridLevel_mono μ j) N hqr
      (nativeGridLevel_zero μ j ▸ q.property.1)
      (nativeGridLevel_last μ j ▸ r.property.2)
  let I (u : Paper.Overlap) : ℝ :=
    ∫ w, Z w * nativeGridSpinPrediction μ j β t ht.le a p x v u w
      ∂vectorDisorderBrownianMeasure n
  have hstep (k : ℕ) (hk : k < N) : I (cut k) = I (cut (k+1)) := by
    have hqk : q ≤ cut k := hcut₀ ▸ hcut (Nat.zero_le k)
    rcases (hcut (Nat.le_succ k)).lt_or_eq with hlt | he
    · obtain ⟨hl, hr⟩ := hinside k hk hlt
      have hgl : (nativeGridLevel μ j k : ℝ) ≤ (cut k : ℝ) := hl
      have hgr : (cut (k+1) : ℝ) ≤ (nativeGridLevel μ j (k+1) : ℝ) := hr
      rw [coe_nativeGridLevel, min_eq_left hk.le] at hgl
      rw [coe_nativeGridLevel, min_eq_left (Nat.succ_le_iff.mpr hk)] at hgr
      exact nativeGridSpinPrediction_pair_of_cell μ j β t hβ ht a p x v k
        (by dsimp only [N] at hk; omega) (haq.trans hqk) hlt.le hgl hgr Z
        (hZ.mono ((vectorBrownianFiltration n).mono
          (Real.toNNReal_le_toNNReal (sub_le_sub_right (show (q : ℝ) ≤ (cut k : ℝ) from hqk) _)))
          le_rfl) K hK
    · rw [he]
  have hind (k : ℕ) (hk : k ≤ N) : I (cut 0) = I (cut k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hstep k (Nat.lt_of_succ_le hk))
  simpa only [hcut₀, hcutN, I] using hind N le_rfl

end SKUpper
