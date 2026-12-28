module

public import SX.Short.Statements.GrowthCut

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter

private lemma clip_abs_le_abs {b t : ℝ} (hb : 0 ≤ b) : |SKUpper.clip b t| ≤ |t| := by
  unfold SKUpper.clip
  rw [abs_le]
  rcases le_total t b with h | h
  · rw [min_eq_right h]
    constructor
    · exact le_max_of_le_right (by linarith [neg_abs_le t])
    · exact max_le (by linarith [abs_nonneg t]) (le_abs_self t)
  · rw [min_eq_left h, max_eq_right (show -b ≤ b by linarith)]
    constructor
    · linarith [neg_abs_le t, abs_nonneg t]
    · linarith [le_abs_self t]

private lemma clip_eq_of_abs_le {b t : ℝ} (h : |t| ≤ b) : SKUpper.clip b t = t := by
  unfold SKUpper.clip
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [min_eq_right h2, max_eq_right h1]

private lemma abs_sub_le_add' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, neg_abs_le b, le_abs_self a, le_abs_self b]

private lemma range_card_le {p : SKSharp.GrowthSetup} {N : ℕ} {R : SKSharp.GrowthRow p N}
    (w : SKSharp.GrowthInput R) (i l : ℕ) : (w.range i l).card ≤ w.h := by
  unfold SKSharp.GrowthInput.range
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma poly_abs_le {p : SKSharp.GrowthSetup} {N : ℕ} {R : SKSharp.GrowthRow p N}
    (w : SKSharp.GrowthInput R) (z : p.T) (v : Fin w.h → ℝ) (A P : ℝ)
    (hA : 1 ≤ A) (hv : ∀ i, |v i| ≤ A) (hP : ∑ i : Fin (w.h+1), |w.coeff z i| ≤ P) :
    |w.poly z v| ≤ P * A ^ w.h := by
  have hA0 : 0 ≤ A := by linarith
  have hterm : ∀ i : Fin (w.h+1),
      |w.coeff z i * ∏ j ∈ w.range i.val w.h, v j| ≤ |w.coeff z i| * A ^ w.h := by
    intro i
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ∏ j ∈ w.range i.val w.h, |v j| ≤ ∏ j ∈ w.range i.val w.h, A := by
          gcongr with j hj
          exact hv j
      _ = A ^ (w.range i.val w.h).card := Finset.prod_const A
      _ ≤ A ^ w.h := pow_le_pow_right₀ hA (range_card_le w _ _)
  unfold SKSharp.GrowthInput.poly
  calc |∑ i : Fin (w.h+1), w.coeff z i * ∏ j ∈ w.range i.val w.h, v j|
      ≤ ∑ i : Fin (w.h+1), |w.coeff z i * ∏ j ∈ w.range i.val w.h, v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (w.h+1), |w.coeff z i| * A ^ w.h :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i : Fin (w.h+1), |w.coeff z i|) * A ^ w.h := (Finset.sum_mul _ _ _).symm
    _ ≤ P * A ^ w.h := mul_le_mul_of_nonneg_right hP (pow_nonneg hA0 _)

private lemma poly_measurable {X : Type} [MeasurableSpace X] {p : SKSharp.GrowthSetup}
    {N : ℕ} {R : SKSharp.GrowthRow p N} (w : SKSharp.GrowthInput R) (z : p.T)
    (g : Fin w.h → X → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => w.poly z (fun i => g i x)) := by
  unfold SKSharp.GrowthInput.poly
  refine Finset.measurable_sum _ (fun i _ => ?_)
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_prod _ (fun j _ => hg j)

private lemma core_integral {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (h a : ℕ) (f : X → ℝ) (u v : Fin h → X → ℝ)
    (L δ B F num : ℝ)
    (hu : ∀ i, Measurable (u i)) (hf : Measurable f)
    (hLpos : 0 < L) (hδ : δ ≤ L / 2)
    (hB : ∀ i x, |u i x| ≤ B) (hdiff : ∀ i x, |u i x - v i x| ≤ δ)
    (hfbd : ∀ x, |f x| ≤ F)
    (hzero : ∀ x, (∀ i, |v i x| ≤ L) → f x = 0)
    (hint : ∀ i, ∫ x, |u i x| ^ a ∂μ ≤ num ^ a) :
    Integrable (fun x => (f x) ^ 2) μ ∧
      ∫ x, (f x) ^ 2 ∂μ ≤ (h : ℝ) * ((F ^ 2 / (L / 2) ^ a) * num ^ a) := by
  have hc0 : 0 < (L / 2) ^ a := pow_pos (by linarith) a
  have hcne : (L / 2) ^ a ≠ 0 := hc0.ne'
  have hcnn : 0 ≤ F ^ 2 / (L / 2) ^ a := div_nonneg (sq_nonneg F) hc0.le
  have hint_int : ∀ i, Integrable (fun x => |u i x| ^ a) μ := by
    intro i
    refine Integrable.mono' (integrable_const (B ^ a)) ?_ (ae_of_all _ fun x => ?_)
    · exact ((continuous_abs.measurable.comp (hu i)).pow_const a).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) a)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB i x) a
  have hf2_int : Integrable (fun x => (f x) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (F ^ 2)) ((hf.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hfbd x)).1 (abs_le.mp (hfbd x)).2
  have hpt : ∀ x, (f x) ^ 2 ≤ ∑ i, (F ^ 2 / (L / 2) ^ a) * |u i x| ^ a := by
    intro x
    have hf2 : (f x) ^ 2 ≤ F ^ 2 := sq_le_sq' (abs_le.mp (hfbd x)).1 (abs_le.mp (hfbd x)).2
    by_cases hx : ∀ i, |v i x| ≤ L
    · rw [hzero x hx, zero_pow two_ne_zero]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg hcnn (pow_nonneg (abs_nonneg _) a))
    · obtain ⟨i, hi0⟩ := not_forall.mp hx
      have hi : L < |v i x| := not_le.mp hi0
      have hv_le : |v i x| ≤ |u i x| + δ := by
        have h3 := abs_sub_abs_le_abs_sub (v i x) (u i x)
        rw [abs_sub_comm] at h3
        linarith [hdiff i x]
      have hu_ge : L / 2 ≤ |u i x| := by linarith [hδ]
      have hpow : (L / 2) ^ a ≤ |u i x| ^ a := pow_le_pow_left₀ (by linarith) hu_ge a
      have hterm : F ^ 2 ≤ (F ^ 2 / (L / 2) ^ a) * |u i x| ^ a := by
        calc F ^ 2 = (F ^ 2 / (L / 2) ^ a) * (L / 2) ^ a := (div_mul_cancel₀ _ hcne).symm
          _ ≤ (F ^ 2 / (L / 2) ^ a) * |u i x| ^ a := mul_le_mul_of_nonneg_left hpow hcnn
      have hsingle : (F ^ 2 / (L / 2) ^ a) * |u i x| ^ a
          ≤ ∑ k, (F ^ 2 / (L / 2) ^ a) * |u k x| ^ a :=
        Finset.single_le_sum (f := fun k => (F ^ 2 / (L / 2) ^ a) * |u k x| ^ a)
          (fun k _ => mul_nonneg hcnn (pow_nonneg (abs_nonneg _) a)) (Finset.mem_univ i)
      linarith
  have hsum_int : Integrable (fun x => ∑ i, (F ^ 2 / (L / 2) ^ a) * |u i x| ^ a) μ :=
    integrable_finsetSum _ (fun i _ => (hint_int i).const_mul _)
  have step1 : ∫ x, (f x) ^ 2 ∂μ ≤ ∫ x, ∑ i, (F ^ 2 / (L / 2) ^ a) * |u i x| ^ a ∂μ :=
    integral_mono hf2_int hsum_int (fun x => hpt x)
  have step2 : ∫ x, ∑ i, (F ^ 2 / (L / 2) ^ a) * |u i x| ^ a ∂μ
      = ∑ i, (F ^ 2 / (L / 2) ^ a) * ∫ x, |u i x| ^ a ∂μ := by
    rw [integral_finsetSum Finset.univ (fun i _ => (hint_int i).const_mul _)]
    exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
  have step3 : ∑ i, (F ^ 2 / (L / 2) ^ a) * ∫ x, |u i x| ^ a ∂μ
      ≤ ∑ _i : Fin h, (F ^ 2 / (L / 2) ^ a) * num ^ a :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hint i) hcnn)
  have step4 : ∑ _i : Fin h, (F ^ 2 / (L / 2) ^ a) * num ^ a
      = (h : ℝ) * ((F ^ 2 / (L / 2) ^ a) * num ^ a) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨hf2_int, by linarith [step1, step2, step3, step4]⟩

private lemma numeric_final (j m h a : ℕ) (s r M P L A num : ℝ)
    (hM : 0 < M) (hs : 200 * ((j : ℝ) + 1) + 1024 * M + 20 ≤ s)
    (hr : 0 < r) (hr1 : r ≤ 1) (hlogr : Real.log r = 1 - s)
    (hm : (m : ℝ) + 1 ≤ 6 * s ^ (1/3 : ℝ))
    (hh1 : 1 ≤ h) (hh2 : h ≤ m + 2)
    (ha1 : s ^ 3 ≤ (a : ℝ)) (ha2 : (a : ℝ) ≤ s ^ 3 + 1)
    (hP : P = (2 : ℝ) ^ (j * (m + 1) ^ 2)) (hL : L = s ^ 32) (hA : A = 8 / r + 2 * r ^ 4)
    (hnum : num = 4 + 2 * M * (a : ℝ) ^ 7) :
    (h : ℝ) * ((2 * P * A ^ h) ^ 2 / (L / 2) ^ a * num ^ a) ≤ r ^ 20 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hs20 : (20 : ℝ) ≤ s := by linarith
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hs200 : 200 * ((j : ℝ) + 1) ≤ s := by linarith
  have hcbrt : s ^ (1/3 : ℝ) ≤ s := by
    calc s ^ (1/3 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      _ = s := Real.rpow_one s
  have hm' : (m : ℝ) + 1 ≤ 6 * s := by linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hmsq : ((m : ℝ) + 1) ^ 2 ≤ 36 * s ^ 2 := by
    calc ((m : ℝ) + 1) ^ 2 ≤ (6 * s) ^ 2 := pow_le_pow_left₀ hm0 hm' 2
      _ = 36 * s ^ 2 := by ring
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hhle : (h : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hh2
  have hh7 : (h : ℝ) ≤ 7 * s := by linarith
  have hr4 : r ^ 4 ≤ 1 := pow_le_one₀ hr.le hr1
  have hr4pos : 0 < r ^ 4 := pow_pos hr 4
  have hA0 : 0 < A := by
    rw [hA]
    have := div_pos (show (0 : ℝ) < 8 by norm_num) hr
    linarith
  have hAle : A ≤ 10 / r := by
    rw [hA]
    have h2 : (2 : ℝ) ≤ 2 / r := by rw [le_div_iff₀ hr]; linarith
    have h10 : 10 / r = 8 / r + 2 / r := by ring
    rw [h10]
    linarith
  have hlogA : Real.log A ≤ s + 8 := by
    have h1 : Real.log A ≤ Real.log (10 / r) := Real.log_le_log hA0 hAle
    have h2 : Real.log (10 / r) = Real.log 10 - Real.log r :=
      Real.log_div (by norm_num) hr.ne'
    have h3 : Real.log 10 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
      linarith
    linarith
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hs21 : 1 ≤ s ^ 21 := one_le_pow₀ hs1
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
  have ha2' : (a : ℝ) ≤ 2 * s ^ 3 := by linarith
  have ha7 : (a : ℝ) ^ 7 ≤ 128 * s ^ 21 := by
    calc (a : ℝ) ^ 7 ≤ (2 * s ^ 3) ^ 7 := pow_le_pow_left₀ ha0 ha2' 7
      _ = 128 * s ^ 21 := by ring
  have hM0 : 0 ≤ M := hM.le
  have hnum_pos : 0 < num := by
    rw [hnum]
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hM0) (pow_nonneg ha0 7)
    linarith
  have hnum_le : num ≤ 4 + 256 * M * s ^ 21 := by
    rw [hnum]
    have := mul_le_mul_of_nonneg_left ha7 (show (0 : ℝ) ≤ 2 * M by linarith)
    linarith
  have hL_pos : 0 < L := by rw [hL]; exact pow_pos hs0 32
  have hpow : (1024 * M + 20) * s ^ 21 ≤ s ^ 32 := by
    have h11 : 1024 * M + 20 ≤ s ^ 11 :=
      le_trans (by linarith) (le_self_pow₀ hs1 (by norm_num : (11 : ℕ) ≠ 0))
    calc (1024 * M + 20) * s ^ 21 ≤ s ^ 11 * s ^ 21 :=
          mul_le_mul_of_nonneg_right h11 (pow_nonneg hs0.le 21)
      _ = s ^ 32 := by ring
  have hq_le : 2 * num / L ≤ 1 / 2 := by
    rw [div_le_iff₀ hL_pos, hL]
    linarith [hnum_le, hpow, hs21]
  have hq_pos : 0 < 2 * num / L := div_pos (by linarith) hL_pos
  have hnumL : num ^ a / (L / 2) ^ a = (2 * num / L) ^ a := by
    rw [← div_pow]
    congr 1
    rw [div_div_eq_mul_div]
    ring
  have hexpr : (2 * P * A ^ h) ^ 2 / (L / 2) ^ a * num ^ a = (2 * P * A ^ h) ^ 2 * (2 * num / L) ^ a := by
    rw [← hnumL]
    ring
  rw [hexpr]
  have hP0 : 0 < P := by rw [hP]; positivity
  have hT0 : 0 < 2 * P * A ^ h := mul_pos (mul_pos two_pos hP0) (pow_pos hA0 h)
  have hlogP : Real.log P = (j : ℝ) * ((m : ℝ) + 1) ^ 2 * Real.log 2 := by
    rw [hP, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have hlogT : Real.log (2 * P * A ^ h) = Real.log 2 + Real.log P + (h : ℝ) * Real.log A := by
    rw [Real.log_mul (mul_pos two_pos hP0).ne' (pow_pos hA0 h).ne',
      Real.log_mul two_pos.ne' hP0.ne', Real.log_pow]
  have hlogPb : Real.log P ≤ 36 * (j : ℝ) * s ^ 2 := by
    have hnn : 0 ≤ (j : ℝ) * ((m : ℝ) + 1) ^ 2 := by positivity
    have h1 : (j : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ 36 * (j : ℝ) * s ^ 2 := by
      calc (j : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ (j : ℝ) * (36 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hmsq hj
        _ = 36 * (j : ℝ) * s ^ 2 := by ring
    rw [hlogP]
    calc (j : ℝ) * ((m : ℝ) + 1) ^ 2 * Real.log 2 ≤ (j : ℝ) * ((m : ℝ) + 1) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hlog2le hnn
      _ ≤ 36 * (j : ℝ) * s ^ 2 := by rw [mul_one]; exact h1
  have hlogAT : (h : ℝ) * Real.log A ≤ 7 * s * (s + 8) := by
    have h1 : (h : ℝ) * Real.log A ≤ (h : ℝ) * (s + 8) :=
      mul_le_mul_of_nonneg_left hlogA hh0.le
    have h2 : (h : ℝ) * (s + 8) ≤ 7 * s * (s + 8) :=
      mul_le_mul_of_nonneg_right hh7 (by linarith)
    linarith
  have hlogT_le : Real.log (2 * P * A ^ h) ≤ 1 + 36 * (j : ℝ) * s ^ 2 + 7 * s * (s + 8) := by
    rw [hlogT]
    linarith [hlogPb, hlogAT, hlog2le]
  have hlogq : Real.log (2 * num / L) ≤ -(69 / 100) := by
    have h1 := Real.log_le_log hq_pos hq_le
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith
  have haq : (a : ℝ) * Real.log (2 * num / L) ≤ -(69 / 100) * s ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hlogq ha0
    linarith
  have hX2 : 0 < (2 * P * A ^ h) ^ 2 := pow_pos hT0 2
  have hQ : 0 < (2 * num / L) ^ a := pow_pos hq_pos a
  have hXpos : 0 < (h : ℝ) * ((2 * P * A ^ h) ^ 2 * (2 * num / L) ^ a) :=
    mul_pos hh0 (mul_pos hX2 hQ)
  have hlogX : Real.log ((h : ℝ) * ((2 * P * A ^ h) ^ 2 * (2 * num / L) ^ a))
      = Real.log (h : ℝ) + (2 * Real.log (2 * P * A ^ h) + (a : ℝ) * Real.log (2 * num / L)) := by
    rw [Real.log_mul hh0.ne' (mul_pos hX2 hQ).ne', Real.log_mul hX2.ne' hQ.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogR : Real.log (r ^ 20) = 20 * (1 - s) := by
    rw [Real.log_pow, hlogr]
    norm_num
  have hlogh : Real.log (h : ℝ) ≤ 7 * s := by
    have := Real.log_le_sub_one_of_pos hh0
    linarith
  have hcub : 200 * ((j : ℝ) + 1) * s ^ 2 ≤ s ^ 3 := by
    have := mul_le_mul_of_nonneg_right hs200 (sq_nonneg s)
    calc 200 * ((j : ℝ) + 1) * s ^ 2 ≤ s * s ^ 2 := this
      _ = s ^ 3 := by ring
  have hjs : 0 ≤ (j : ℝ) * s ^ 2 := by positivity
  have hs2 : 20 * s ≤ s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hs20 hs0.le
    calc 20 * s ≤ s * s := by linarith
      _ = s ^ 2 := by ring
  rw [← Real.log_le_log_iff hXpos (pow_pos hr 20), hlogX, hlogR]
  linarith [hlogh, hlogT_le, haq, hcub, hjs, hs2, hs0]

private lemma ell_eventually (S0 : ℝ) :
    ∀ᶠ N : ℕ in atTop, S0 ≤ SKSharp.BudgetScale.ell N := by
  have h1 : ∀ᶠ N : ℕ in atTop, 5 * S0 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (5 * S0)
  filter_upwards [h1, eventually_gt_atTop 0] with N hN hN0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  unfold SKSharp.BudgetScale.ell SKSharp.radius
  rw [Real.log_rpow hNpos]
  linarith

private lemma row_screen (p : SKSharp.GrowthSetup) (j N : ℕ)
    (hS : 200 * ((j : ℝ) + 1) + 1024 * SKSharp.UpperFlank.momentConstant p.top p.C + 20
      ≤ SKSharp.BudgetScale.ell N)
    (R : SKSharp.GrowthRow p N) (hR : SKSharp.growthData R j) (k : ℕ) :
    SKSharp.growthScreen R k := by
  unfold SKSharp.growthScreen
  obtain ⟨hBase, hBlocks⟩ := hR
  obtain ⟨⟨hsc, -⟩, ⟨hord, -⟩⟩ := hBase
  obtain ⟨-, ⟨-, ⟨-, hcoef⟩⟩⟩ := hBlocks
  obtain ⟨-, hND, -, -, -, hr0, hr1, -⟩ := hsc
  obtain ⟨-, -, -, hm6, -⟩ := hord
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hM := SKSharp.UpperFlank.momentConstant_pos p.top p.C
  have hsR : SKSharp.BudgetScale.ell R.D.N = SKSharp.BudgetScale.ell N := by rw [hND]
  have hlogr : Real.log R.r = 1 - SKSharp.BudgetScale.ell R.D.N := by
    show Real.log (SKSharp.radius R.D.N) = 1 - SKSharp.BudgetScale.ell R.D.N
    unfold SKSharp.BudgetScale.ell
    ring
  have hs : 200 * ((j : ℝ) + 1) + 1024 * SKSharp.UpperFlank.momentConstant p.top p.C + 20
      ≤ SKSharp.BudgetScale.ell R.D.N := by
    rw [hsR]; exact hS
  have hm : (R.m : ℝ) + 1 ≤ 6 * (SKSharp.BudgetScale.ell R.D.N) ^ (1/3 : ℝ) := by
    rw [hsR]; exact hm6
  have hsge : (20 : ℝ) ≤ SKSharp.BudgetScale.ell R.D.N := by linarith
  have hLs : (0 : ℝ) < R.L := by
    show (0 : ℝ) < (SKSharp.BudgetScale.ell R.D.N) ^ 32
    exact pow_pos (by linarith) 32
  have hL4 : (4 : ℝ) ≤ R.L := by
    show (4 : ℝ) ≤ (SKSharp.BudgetScale.ell R.D.N) ^ 32
    calc (4 : ℝ) ≤ 20 ^ 32 := by norm_num
      _ ≤ (SKSharp.BudgetScale.ell R.D.N) ^ 32 := pow_le_pow_left₀ (by norm_num) hsge 32
  have hr4 : R.r ^ 4 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hr4' : 0 ≤ R.r ^ 4 := by positivity
  have hA1 : 1 ≤ 8 / R.r + 2 * R.r ^ 4 := by
    have h8 : (8 : ℝ) ≤ 8 / R.r := by rw [le_div_iff₀ hr0]; linarith
    linarith
  have hbound_A : 0 ≤ 8 / R.r + 2 * R.r ^ 4 := by linarith
  have ha1 : (SKSharp.BudgetScale.ell R.D.N) ^ 3 ≤ (R.tailOrder : ℝ) := Nat.le_ceil _
  have ha2 : (R.tailOrder : ℝ) ≤ (SKSharp.BudgetScale.ell R.D.N) ^ 3 + 1 :=
    (Nat.ceil_lt_add_one (pow_nonneg (by linarith) 3)).le
  have hPpos : 0 < R.price j := SKSharp.Sides.price_pos R.m j
  intro w
  filter_upwards [hcoef w] with z hz
  intro X _ μ _ u v hm' hb hint
  dsimp only
  have hsum : ∑ i : Fin (w.h + 1), |w.coeff z i| ≤ R.price j := hz.1
  have hseed1 : 1 ≤ w.seed := by rcases w.kind with h | ⟨h, -⟩ <;> omega
  have hseed2 : w.seed ≤ 2 := by rcases w.kind with h | ⟨h, -⟩ <;> omega
  have hh1 : 1 ≤ w.h := by show 1 ≤ R.m + w.seed; omega
  have hh2 : w.h ≤ R.m + 2 := by show R.m + w.seed ≤ R.m + 2; omega
  have hvm : ∀ i, Measurable (v i) := fun i => (hm' i).2
  have hum : ∀ i, Measurable (u i) := fun i => (hm' i).1
  have hclip : Measurable (SKUpper.clip R.L) := by
    unfold SKUpper.clip
    exact measurable_const.max (measurable_const.min measurable_id)
  have hbound : ∀ i x, |v i x| ≤ 8 / R.r + 2 * R.r ^ 4 := by
    intro i x
    have h1 := (hb i x).1
    have h2 := (hb i x).2
    have h3 := abs_sub_abs_le_abs_sub (v i x) (u i x)
    rw [abs_sub_comm] at h3
    linarith
  have hclipA : ∀ i x, |SKUpper.clip R.L (v i x)| ≤ 8 / R.r + 2 * R.r ^ 4 :=
    fun i x => (clip_abs_le_abs hLs.le).trans (hbound i x)
  have hPoly1 : ∀ x, |w.poly z (fun i => v i x)| ≤ R.price j * (8 / R.r + 2 * R.r ^ 4) ^ w.h :=
    fun x => poly_abs_le w z (fun i => v i x) _ _ hA1 (fun i => hbound i x) hsum
  have hPoly2 : ∀ x, |w.poly z (fun i => SKUpper.clip R.L (v i x))|
      ≤ R.price j * (8 / R.r + 2 * R.r ^ 4) ^ w.h :=
    fun x => poly_abs_le w z (fun i => SKUpper.clip R.L (v i x)) _ _ hA1
      (fun i => hclipA i x) hsum
  have hfbd : ∀ x, |w.poly z (fun i => v i x) - w.screened z (fun i => v i x)|
      ≤ 2 * R.price j * (8 / R.r + 2 * R.r ^ 4) ^ w.h := by
    intro x
    have h1 := abs_sub_le_add' (w.poly z (fun i => v i x))
      (w.poly z (fun i => SKUpper.clip R.L (v i x)))
    have h2 := hPoly1 x
    have h3 := hPoly2 x
    show |w.poly z (fun i => v i x) - w.poly z (fun i => SKUpper.clip R.L (v i x))| ≤ _
    linarith
  have hzero : ∀ x, (∀ i, |v i x| ≤ R.L) →
      w.poly z (fun i => v i x) - w.screened z (fun i => v i x) = 0 := by
    intro x hx
    have hfun : (fun i => SKUpper.clip R.L (v i x)) = (fun i => v i x) :=
      funext fun i => clip_eq_of_abs_le (hx i)
    show w.poly z (fun i => v i x) - w.poly z (fun i => SKUpper.clip R.L (v i x)) = 0
    rw [hfun, sub_self]
  have hfm : Measurable (fun x => w.poly z (fun i => v i x) - w.screened z (fun i => v i x)) := by
    refine Measurable.sub (poly_measurable w z v hvm) ?_
    exact poly_measurable w z (fun i x => SKUpper.clip R.L (v i x))
      (fun i => hclip.comp (hvm i))
  have hcore := core_integral μ w.h R.tailOrder
    (fun x => w.poly z (fun i => v i x) - w.screened z (fun i => v i x)) u v R.L
    (2 * R.r ^ 4) (8 / R.r) (2 * R.price j * (8 / R.r + 2 * R.r ^ 4) ^ w.h)
    (GrowthInput.num (p := p) R.tailOrder) hum hfm hLs (by linarith)
    (fun i x => (hb i x).1) (fun i x => (hb i x).2) hfbd hzero hint
  refine ⟨hcore.1, hcore.2.trans ?_⟩
  exact numeric_final j R.m w.h R.tailOrder (SKSharp.BudgetScale.ell R.D.N) R.r
    (SKSharp.UpperFlank.momentConstant p.top p.C) (R.price j) R.L
    (8 / R.r + 2 * R.r ^ 4) (GrowthInput.num (p := p) R.tailOrder) hM hs hr0 hr1 hlogr hm
    hh1 hh2 ha1 ha2 rfl rfl rfl rfl

public theorem GrowthScreen : SKSharp.GrowthScreenStatement := by
  unfold SKSharp.GrowthScreenStatement SKSharp.GrowthNext
  intro p j
  refine Filter.Eventually.of_forall (fun k => ?_)
  filter_upwards [ell_eventually
    (200 * ((j : ℝ) + 1) + 1024 * SKSharp.UpperFlank.momentConstant p.top p.C + 20)] with N hN
  intro R hR
  exact row_screen p j N hN R hR k

end SKSharp.Short.Proofs
