module
public import SKUpper.Statements.I.ScalarReferenceComparison

@[expose] public section
noncomputable section
open MeasureTheory Set
set_option maxHeartbeats 600000
namespace SKUpper

private theorem sr_small_point
    (β : ℝ) (μ : Paper.ParisiMeasure) (E : ℝ)
    (hE : ∫ x in (0 : ℝ)..1, scalarReferencePrimitive β μ x ^ 2 ≤ E)
    {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ x ∈ Ioo a b, scalarReferencePrimitive β μ x ^ 2 ≤ E / (b - a) := by
  let T := scalarReferencePrimitive β μ
  have hI : IntervalIntegrable
      (fun z => Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) volume 0 1 :=
    (Paper.parisiCDF_intervalIntegrable μ 0 1).sub
      (Paper.parisiCDF_intervalIntegrable (scalarReference β) 0 1)
  have hIcc : IntegrableOn
      (fun z => Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)
      (Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) zero_le_one).mp hI
  have hIccU : IntegrableOn
      (fun z => Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)
      (uIcc (0 : ℝ) 1) volume := by
    simpa only [uIcc_of_le zero_le_one] using hIcc
  have hTcont : ContinuousOn T (Icc (0 : ℝ) 1) := by
    change ContinuousOn
      (fun x => ∫ z in x..1,
        Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) (Icc (0 : ℝ) 1)
    simpa only [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval_left hIccU)
  have hT2 : ContinuousOn (fun x => T x ^ 2) (Icc (0 : ℝ) 1) := hTcont.pow 2
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hT2ab : ContinuousOn (fun x => T x ^ 2) (Icc a b) := hT2.mono hsub
  have hT2ab' : ContinuousOn (fun x => T x ^ 2) (uIcc a b) := by
    simpa only [uIcc_of_le hab.le] using hT2ab
  obtain ⟨x, hx, hxavg⟩ := exists_eq_interval_average (a := a) (b := b)
    (f := fun x => T x ^ 2) (ne_of_lt hab) hT2ab'
  have hI0a : IntervalIntegrable (fun x => T x ^ 2) volume 0 a :=
    ContinuousOn.intervalIntegrable_of_Icc ha (hT2.mono (by
      intro x hx
      exact ⟨hx.1, hx.2.trans (hab.le.trans hb)⟩))
  have hIab : IntervalIntegrable (fun x => T x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le hT2ab
  have hIb1 : IntervalIntegrable (fun x => T x ^ 2) volume b 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hb (hT2.mono (by
      intro x hx
      exact ⟨(ha.trans hab.le).trans hx.1, hx.2⟩))
  have hI0b : IntervalIntegrable (fun x => T x ^ 2) volume 0 b :=
    ContinuousOn.intervalIntegrable_of_Icc (ha.trans hab.le) (hT2.mono (by
      intro x hx
      exact ⟨hx.1, hx.2.trans hb⟩))
  have hdecomp :
      (∫ x in (0 : ℝ)..a, T x ^ 2) + (∫ x in a..b, T x ^ 2) +
          (∫ x in b..1, T x ^ 2) = ∫ x in (0 : ℝ)..1, T x ^ 2 := by
    calc
      _ = (∫ x in (0 : ℝ)..b, T x ^ 2) + ∫ x in b..1, T x ^ 2 := by
        rw [intervalIntegral.integral_add_adjacent_intervals hI0a hIab]
      _ = ∫ x in (0 : ℝ)..1, T x ^ 2 :=
        intervalIntegral.integral_add_adjacent_intervals hI0b hIb1
  have h0a : 0 ≤ ∫ x in (0 : ℝ)..a, T x ^ 2 :=
    intervalIntegral.integral_nonneg ha (by intro x hx; positivity)
  have hb1 : 0 ≤ ∫ x in b..1, T x ^ 2 :=
    intervalIntegral.integral_nonneg hb
      (by intro x hx; positivity)
  have hseg : ∫ x in a..b, T x ^ 2 ≤ E := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, T x ^ 2 := by linarith [hdecomp, h0a, hb1]
      _ ≤ E := hE
  have havg : (⨍ x in a..b, T x ^ 2) = (∫ x in a..b, T x ^ 2) / (b - a) := by
    exact interval_average_eq_div (fun x => T x ^ 2) a b
  have hx' : x ∈ Ioo a b := by simpa only [uIoo_of_le hab.le] using hx
  refine ⟨x, hx', ?_⟩
  calc
    T x ^ 2 = ⨍ x in a..b, T x ^ 2 := hxavg
    _ = (∫ x in a..b, T x ^ 2) / (b - a) := havg
    _ ≤ E / (b - a) := div_le_div_of_nonneg_right hseg (sub_nonneg.mpr hab.le)

private theorem sr_tail_sub
    (β : ℝ) (μ : Paper.ParisiMeasure) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1) :
    scalarReferencePrimitive β μ s - scalarReferencePrimitive β μ t =
      ∫ z in s..t, Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z := by
  let d := fun z => Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z
  have hstI : IntervalIntegrable d volume s t :=
    (Paper.parisiCDF_intervalIntegrable μ s t).sub
      (Paper.parisiCDF_intervalIntegrable (scalarReference β) s t)
  have htI : IntervalIntegrable d volume t 1 :=
    (Paper.parisiCDF_intervalIntegrable μ t 1).sub
      (Paper.parisiCDF_intervalIntegrable (scalarReference β) t 1)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hstI htI
  calc
    scalarReferencePrimitive β μ s - scalarReferencePrimitive β μ t =
        (∫ z in s..1, d z) - ∫ z in t..1, d z := rfl
    _ = ∫ z in s..t, d z := by linarith [hadd]

private theorem sr_small_point_len
    (β : ℝ) (μ : Paper.ParisiMeasure) (E h : ℝ)
    (hE : ∫ x in (0 : ℝ)..1, scalarReferencePrimitive β μ x ^ 2 ≤ E)
    (a b : ℝ) (hab : a < b) (hlen : b - a = h) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ x ∈ Ioo a b, scalarReferencePrimitive β μ x ^ 2 ≤ E / h := by
  obtain ⟨x, hx, hxE⟩ := sr_small_point β μ E hE hab ha hb
  refine ⟨x, hx, ?_⟩
  rw [hlen] at hxE
  exact hxE

private theorem sr_diff_bound
    (β : ℝ) (μ : Paper.ParisiMeasure) {M s t : ℝ}
    (hs : scalarReferencePrimitive β μ s ^ 2 ≤ M)
    (ht : scalarReferencePrimitive β μ t ^ 2 ≤ M) :
    scalarReferencePrimitive β μ s - scalarReferencePrimitive β μ t ≤ 2 * Real.sqrt M ∧
      scalarReferencePrimitive β μ t - scalarReferencePrimitive β μ s ≤ 2 * Real.sqrt M := by
  have hs' := abs_le.mp (Real.abs_le_sqrt hs)
  have ht' := abs_le.mp (Real.abs_le_sqrt ht)
  constructor <;> linarith [hs'.1, hs'.2, ht'.1, ht'.2]

private theorem sr_window_upper
    (β : ℝ) (μ : Paper.ParisiMeasure) (C₀ q p s t : ℝ)
    (hps : p ≤ s) (hst : s < t) (ht1 : t ≤ 1)
    (hG : ∀ z ∈ Icc s t, Paper.parisiCDF (scalarReference β) z ≤ C₀ * q) :
    (t - s) * Paper.parisiCDF μ p ≤
      (t - s) * (C₀ * q) + (scalarReferencePrimitive β μ s - scalarReferencePrimitive β μ t) := by
  have hFi : IntervalIntegrable (Paper.parisiCDF μ) volume s t :=
    Paper.parisiCDF_intervalIntegrable μ s t
  have hGi : IntervalIntegrable (Paper.parisiCDF (scalarReference β)) volume s t :=
    Paper.parisiCDF_intervalIntegrable (scalarReference β) s t
  have hlow : (∫ z in s..t, Paper.parisiCDF μ p) ≤ ∫ z in s..t, Paper.parisiCDF μ z :=
    intervalIntegral.integral_mono_on hst.le intervalIntegrable_const hFi
      (fun z hz => Paper.parisiCDF_monotone μ (hps.trans hz.1))
  have hup : (∫ z in s..t, Paper.parisiCDF (scalarReference β) z) ≤ ∫ z in s..t, C₀ * q :=
    intervalIntegral.integral_mono_on hst.le hGi intervalIntegrable_const hG
  have hc1 : (∫ z in s..t, Paper.parisiCDF μ p) = (t - s) * Paper.parisiCDF μ p := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hc2 : (∫ z in s..t, C₀ * q) = (t - s) * (C₀ * q) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsplit : (∫ z in s..t, Paper.parisiCDF μ z) -
      (∫ z in s..t, Paper.parisiCDF (scalarReference β) z) =
      scalarReferencePrimitive β μ s - scalarReferencePrimitive β μ t := by
    rw [← intervalIntegral.integral_sub hFi hGi]
    exact (sr_tail_sub β μ hst.le ht1).symm
  linarith

private theorem sr_window_lower
    (β : ℝ) (μ : Paper.ParisiMeasure) (c q p s t : ℝ)
    (htp : t ≤ p) (hst : s < t) (ht1 : t ≤ 1)
    (hG : ∀ z ∈ Icc s t, c * q ≤ Paper.parisiCDF (scalarReference β) z) :
    (t - s) * (c * q) ≤
      (t - s) * Paper.parisiCDF μ p + (scalarReferencePrimitive β μ t - scalarReferencePrimitive β μ s) := by
  have hFi : IntervalIntegrable (Paper.parisiCDF μ) volume s t :=
    Paper.parisiCDF_intervalIntegrable μ s t
  have hGi : IntervalIntegrable (Paper.parisiCDF (scalarReference β)) volume s t :=
    Paper.parisiCDF_intervalIntegrable (scalarReference β) s t
  have hup : (∫ z in s..t, Paper.parisiCDF μ z) ≤ ∫ z in s..t, Paper.parisiCDF μ p :=
    intervalIntegral.integral_mono_on hst.le hFi intervalIntegrable_const
      (fun z hz => Paper.parisiCDF_monotone μ (hz.2.trans htp))
  have hlow : (∫ z in s..t, c * q) ≤ ∫ z in s..t, Paper.parisiCDF (scalarReference β) z :=
    intervalIntegral.integral_mono_on hst.le intervalIntegrable_const hGi hG
  have hc1 : (∫ z in s..t, Paper.parisiCDF μ p) = (t - s) * Paper.parisiCDF μ p := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hc2 : (∫ z in s..t, c * q) = (t - s) * (c * q) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsplit : (∫ z in s..t, Paper.parisiCDF μ z) -
      (∫ z in s..t, Paper.parisiCDF (scalarReference β) z) =
      scalarReferencePrimitive β μ s - scalarReferencePrimitive β μ t := by
    rw [← intervalIntegral.integral_sub hFi hGi]
    exact (sr_tail_sub β μ hst.le ht1).symm
  linarith

private theorem sr_root_pow_eq (x : ℝ) (hx : 0 ≤ x)
    (hlt : min 1 (x ^ (1 / 5 : ℝ)) < 1) :
    (min 1 (x ^ (1 / 5 : ℝ))) ^ 5 = x := by
  have hr : x ^ (1 / 5 : ℝ) < 1 := by
    rcases min_lt_iff.mp hlt with h | h
    · exact absurd h (lt_irrefl 1)
    · exact h
  rw [min_eq_right hr.le]
  simpa [one_div] using Real.rpow_inv_natCast_pow hx (by norm_num : (5 : ℕ) ≠ 0)

private theorem sr_root_bound (K x δ h : ℝ) (hK : 0 < K) (hx : δ ^ 5 = x)
    (hδ0 : 0 ≤ δ) (hh : 0 < h) (hδh : δ ≤ 4 * h) :
    2 * Real.sqrt (K * x / h) ≤ 16 * Real.sqrt K * δ * h := by
  subst hx
  have hs2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  have hs0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hδ3 : δ ^ 3 ≤ (4 * h) ^ 3 := pow_le_pow_left₀ hδ0 hδh 3
  have hK2 : 0 ≤ K * δ ^ 2 := mul_nonneg hK.le (sq_nonneg δ)
  have h3 : K * δ ^ 2 * δ ^ 3 ≤ K * δ ^ 2 * (4 * h) ^ 3 := mul_le_mul_of_nonneg_left hδ3 hK2
  have hsqsq : (2 * Real.sqrt K * δ * (4 * h)) ^ 2 * h = K * δ ^ 2 * (4 * h) ^ 3 := by
    calc (2 * Real.sqrt K * δ * (4 * h)) ^ 2 * h
        = 4 * (Real.sqrt K ^ 2) * δ ^ 2 * (4 * h) ^ 2 * h := by ring
      _ = K * δ ^ 2 * (4 * h) ^ 3 := by rw [hs2]; ring
  have hM : K * δ ^ 5 / h ≤ (2 * Real.sqrt K * δ * (4 * h)) ^ 2 := by
    rw [div_le_iff₀ hh, hsqsq]
    linarith [h3]
  have hnn : 0 ≤ 2 * Real.sqrt K * δ * (4 * h) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) hδ0) (by linarith)
  have hsq := Real.sqrt_le_sqrt hM
  rw [Real.sqrt_sq hnn] at hsq
  linarith

private theorem sr_upper_point
    (β : ℝ) (μ : Paper.ParisiMeasure) (C₀ C K x δ p ε : ℝ)
    (hC₀ : 1 ≤ C₀) (hCC₀ : C₀ ≤ C) (hCs : C₀ + 16 * Real.sqrt K ≤ C) (hC1 : 1 ≤ C)
    (hK : 0 < K) (hδ0 : 0 ≤ δ) (hδx : δ ^ 5 = x)
    (hEn : ∫ y in (0 : ℝ)..1, scalarReferencePrimitive β μ y ^ 2 ≤ K * x)
    (hG : ∀ z ∈ Icc (0 : ℝ) 1, Paper.parisiCDF (scalarReference β) z ≤ C₀ * z)
    (hp : p ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    Paper.parisiCDF μ p ≤ C * (p + δ) + ε := by
  have hC0 : 0 ≤ C₀ := by linarith
  have hCpos : 0 < C := by linarith
  have hCne : C ≠ 0 := hCpos.ne'
  have hεC : 0 < ε / C := div_pos hε hCpos
  have hCε : C * (ε / C) = ε := by field_simp [hCne]
  have hC₀ε : C₀ * (ε / C) ≤ ε := by
    have := mul_le_mul_of_nonneg_right hCC₀ hεC.le
    linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (δ + ε / C) / 4 := ⟨_, rfl⟩
  have he : 4 * h = δ + ε / C := by rw [hh]; ring
  have hhpos : 0 < h := by linarith
  have hδ4 : δ ≤ 4 * h := by linarith
  have hQ0 : 0 ≤ 16 * Real.sqrt K * δ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg K)) hδ0
  by_cases hfit : p + 3 * h ≤ 1
  · obtain ⟨s, hs, hTs⟩ := sr_small_point_len β μ (K * x) h hEn p (p + h)
      (by linarith) (by ring) hp.1 (by linarith)
    obtain ⟨t, ht, hTt⟩ := sr_small_point_len β μ (K * x) h hEn (p + 2 * h) (p + 3 * h)
      (by linarith) (by ring) (by linarith [hp.1]) hfit
    have hsle : p ≤ s := hs.1.le
    have hst : s < t := by linarith [hs.2, ht.1]
    have ht1 : t ≤ 1 := by linarith [ht.2]
    have hL : h ≤ t - s := by linarith [hs.2, ht.1]
    obtain ⟨hd1, _⟩ := sr_diff_bound β μ (M := K * x / h) hTs hTt
    have hroot := sr_root_bound K x δ h hK hδx hδ0 hhpos hδ4
    have hG' : ∀ z ∈ Icc s t, Paper.parisiCDF (scalarReference β) z ≤ C₀ * (p + 3 * h) := by
      intro z hz
      have hz1 : z ≤ 1 := hz.2.trans ht1
      have hz0 : 0 ≤ z := by linarith [hz.1, hs.1, hp.1]
      exact (hG z ⟨hz0, hz1⟩).trans
        (mul_le_mul_of_nonneg_left (by linarith [hz.2, ht.2]) hC0)
    have hwin := sr_window_upper β μ C₀ (p + 3 * h) p s t hsle hst ht1 hG'
    have hQle : 16 * Real.sqrt K * δ * h ≤ 16 * Real.sqrt K * δ * (t - s) :=
      mul_le_mul_of_nonneg_left hL hQ0
    have hmain : (t - s) * Paper.parisiCDF μ p ≤
        (t - s) * (C₀ * (p + 3 * h) + 16 * Real.sqrt K * δ) := by
      linarith [hwin, hd1, hroot, hQle]
    have hmain2 : Paper.parisiCDF μ p ≤ C₀ * (p + 3 * h) + 16 * Real.sqrt K * δ :=
      le_of_mul_le_mul_left hmain (by linarith)
    have h3 : C₀ * (3 * h) ≤ C₀ * (δ + ε / C) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    have a1 : C₀ * p ≤ C * p := mul_le_mul_of_nonneg_right hCC₀ hp.1
    have a2 : (C₀ + 16 * Real.sqrt K) * δ ≤ C * δ := mul_le_mul_of_nonneg_right hCs hδ0
    linarith [hmain2, h3, hC₀ε, a1, a2]
  · have hlt : 1 < p + 3 * h := not_le.mp hfit
    have hF1 := Paper.parisiCDF_le_one μ p
    have hpos4 : 0 ≤ p + 4 * h := by linarith [hp.1]
    have hprod : 0 ≤ (C - 1) * (p + 4 * h) := mul_nonneg (by linarith) hpos4
    have hCe : C * (4 * h) = C * (δ + ε / C) := by rw [he]
    linarith [hF1, hlt, hprod, hCε, hCe]

private theorem sr_lower_point
    (β : ℝ) (μ : Paper.ParisiMeasure) (c C K x δ p ε : ℝ)
    (hc : 0 < c) (hcC : c⁻¹ ≤ C) (hCl : 1 + 16 * Real.sqrt K * c⁻¹ ≤ C) (hC1 : 1 ≤ C)
    (hK : 0 < K) (hδ0 : 0 ≤ δ) (hδx : δ ^ 5 = x)
    (hEn : ∫ y in (0 : ℝ)..1, scalarReferencePrimitive β μ y ^ 2 ≤ K * x)
    (hG : ∀ z ∈ Icc (0 : ℝ) 1, c * z ≤ Paper.parisiCDF (scalarReference β) z)
    (hp : p ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    p ≤ C * (Paper.parisiCDF μ p + δ) + ε := by
  have hCpos : 0 < C := by linarith
  have hCne : C ≠ 0 := hCpos.ne'
  have hεC : 0 < ε / C := div_pos hε hCpos
  have hεle : ε / C ≤ ε := div_le_self hε.le hC1
  have hCε : C * (ε / C) = ε := by field_simp [hCne]
  have hF0 := Paper.parisiCDF_nonneg μ p
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (δ + ε / C) / 4 := ⟨_, rfl⟩
  have he : 4 * h = δ + ε / C := by rw [hh]; ring
  have hhpos : 0 < h := by linarith
  have hδ4 : δ ≤ 4 * h := by linarith
  have hQ0 : 0 ≤ 16 * Real.sqrt K * δ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg K)) hδ0
  have hv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  by_cases hfit : 3 * h ≤ p
  · obtain ⟨s, hs, hTs⟩ := sr_small_point_len β μ (K * x) h hEn (p - 3 * h) (p - 2 * h)
      (by linarith) (by ring) (by linarith) (by linarith [hp.2])
    obtain ⟨t, ht, hTt⟩ := sr_small_point_len β μ (K * x) h hEn (p - h) p
      (by linarith) (by ring) (by linarith) hp.2
    have hst : s < t := by linarith [hs.2, ht.1]
    have htp : t ≤ p := ht.2.le
    have ht1 : t ≤ 1 := by linarith [hp.2]
    have hL : h ≤ t - s := by linarith [hs.2, ht.1]
    obtain ⟨_, hd2⟩ := sr_diff_bound β μ (M := K * x / h) hTs hTt
    have hroot := sr_root_bound K x δ h hK hδx hδ0 hhpos hδ4
    have hG' : ∀ z ∈ Icc s t, c * (p - 3 * h) ≤ Paper.parisiCDF (scalarReference β) z := by
      intro z hz
      have hz1 : z ≤ 1 := hz.2.trans ht1
      have hz0 : 0 ≤ z := by linarith [hz.1, hs.1]
      have hzge : p - 3 * h ≤ z := by linarith [hz.1, hs.1]
      exact (mul_le_mul_of_nonneg_left hzge hc.le).trans (hG z ⟨hz0, hz1⟩)
    have hwin := sr_window_lower β μ c (p - 3 * h) p s t htp hst ht1 hG'
    have hQle : 16 * Real.sqrt K * δ * h ≤ 16 * Real.sqrt K * δ * (t - s) :=
      mul_le_mul_of_nonneg_left hL hQ0
    have hmain : (t - s) * (c * (p - 3 * h)) ≤
        (t - s) * (Paper.parisiCDF μ p + 16 * Real.sqrt K * δ) := by
      linarith [hwin, hd2, hroot, hQle]
    have hmain2 : c * (p - 3 * h) ≤ Paper.parisiCDF μ p + 16 * Real.sqrt K * δ :=
      le_of_mul_le_mul_left hmain (by linarith)
    have hcp : c * p ≤ Paper.parisiCDF μ p + 16 * Real.sqrt K * δ + c * (3 * h) := by
      linarith [hmain2]
    have hinv := mul_le_mul_of_nonneg_left hcp (inv_nonneg.mpr hc.le)
    have e1 : c⁻¹ * (c * p) = p := inv_mul_cancel_left₀ hc.ne' p
    have e2 : c⁻¹ * (c * (3 * h)) = 3 * h := inv_mul_cancel_left₀ hc.ne' (3 * h)
    have hcF : c⁻¹ * Paper.parisiCDF μ p ≤ C * Paper.parisiCDF μ p :=
      mul_le_mul_of_nonneg_right hcC hF0
    have hbd : (1 + 16 * Real.sqrt K * c⁻¹) * δ ≤ C * δ :=
      mul_le_mul_of_nonneg_right hCl hδ0
    have h3 : 3 * h ≤ δ + ε := by linarith
    linarith [hinv, e1, e2, hcF, hbd, h3]
  · have hlt : p < 3 * h := not_le.mp hfit
    have hCF : 0 ≤ C * Paper.parisiCDF μ p := mul_nonneg (by linarith) hF0
    have hCd : 0 ≤ (C - 1) * δ := mul_nonneg (by linarith) hδ0
    linarith [hlt, he, hεle, hCF, hCd, hCε]

public theorem scalarReferenceComparisonRootInterpolation_of_deps :
    SKUpper.ScalarReferenceGrowthStatement →
      SKUpper.ScalarReferenceComparisonPrimitiveCoercivityStatement →
      SKUpper.ScalarReferenceComparisonRootInterpolationStatement := by
  intro hGrowth hCoerc β hβ
  obtain ⟨c, C₀, hc, hC₀, hGrowthCDF⟩ := hGrowth β hβ
  obtain ⟨K, hK, hEnergy⟩ := hCoerc β hβ
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = C₀ + c⁻¹ + 20 * (1 + Real.sqrt K) * (1 + c⁻¹) :=
    ⟨_, rfl⟩
  have hu : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have huv : 0 ≤ Real.sqrt K * c⁻¹ := mul_nonneg hu hv
  have hC1 : 1 ≤ C := by rw [hCdef]; nlinarith
  have hCC₀ : C₀ ≤ C := by rw [hCdef]; nlinarith
  have hCs : C₀ + 16 * Real.sqrt K ≤ C := by rw [hCdef]; nlinarith
  have hcC : c⁻¹ ≤ C := by rw [hCdef]; nlinarith
  have hCl : 1 + 16 * Real.sqrt K * c⁻¹ ≤ C := by rw [hCdef]; nlinarith
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, ?_⟩
  intro μ
  have hx0 : 0 ≤ scalarExcess β μ := by
    rw [scalarExcess, ← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 μ)
  have hEn : ∫ y in (0 : ℝ)..1, scalarReferencePrimitive β μ y ^ 2 ≤ K * scalarExcess β μ :=
    hEnergy μ
  have hδ0 : 0 ≤ rootWidthTerm β μ := by
    unfold rootWidthTerm
    exact le_min zero_le_one (Real.rpow_nonneg hx0 _)
  have hδ1 : rootWidthTerm β μ ≤ 1 := by
    unfold rootWidthTerm
    exact min_le_left _ _
  rcases lt_or_eq_of_le hδ1 with hlt | heq
  · have hδx : rootWidthTerm β μ ^ 5 = scalarExcess β μ :=
      sr_root_pow_eq (scalarExcess β μ) hx0 hlt
    intro p hp
    refine ⟨?_, ?_⟩
    · apply le_of_forall_pos_le_add
      intro ε hε
      exact sr_upper_point β μ C₀ C K (scalarExcess β μ) (rootWidthTerm β μ) p ε hC₀ hCC₀
        hCs hC1 hK hδ0 hδx hEn (fun z hz => (hGrowthCDF z hz).2) hp hε
    · apply le_of_forall_pos_le_add
      intro ε hε
      exact sr_lower_point β μ c C K (scalarExcess β μ) (rootWidthTerm β μ) p ε hc hcC hCl
        hC1 hK hδ0 hδx hEn (fun z hz => (hGrowthCDF z hz).1) hp hε
  · intro p hp
    have h1 := Paper.parisiCDF_le_one μ p
    have h0 := Paper.parisiCDF_nonneg μ p
    refine ⟨?_, ?_⟩
    · rw [heq]
      have h2 : 0 ≤ (C - 1) * (p + 1) := mul_nonneg (by linarith) (by linarith [hp.1])
      linarith [hp.1, h1, h2]
    · rw [heq]
      have h2 : 0 ≤ (C - 1) * (Paper.parisiCDF μ p + 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [hp.2, h1, h2]

end SKUpper

end

end
