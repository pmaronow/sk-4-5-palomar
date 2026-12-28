module
public import UStripCoverage

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def stripDepth (h R : ℝ) : ℕ := ⌊Real.log (R/h)/Real.log 2⌋₊+1

theorem strip_group {h R δ : ℝ} (hh : 0 < h) (hδ : h ≤ δ) (hR : δ ≤ R) :
    ∃ k : Fin (stripDepth h R), h*(2:ℝ)^k.val ≤ δ ∧ δ < 2*(h*(2:ℝ)^k.val) := by
  let z := Real.log (δ/h)/Real.log 2
  let k := ⌊z⌋₊
  have hδ₀ := hh.trans_le hδ
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg ((one_le_div hh).mpr hδ)) (Real.log_nonneg (by norm_num))
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzR : z ≤ Real.log (R/h)/Real.log 2 := div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hδ₀ hh) (div_le_div_of_nonneg_right hR hh.le)) hLog.le
  have hk : k < stripDepth h R := Nat.lt_succ_of_le (Nat.floor_mono hzR)
  refine ⟨⟨k,hk⟩,?_⟩
  have hlo : (k:ℝ)*Real.log 2 ≤ Real.log (δ/h) := by
    exact (le_div_iff₀ hLog).mp (Nat.floor_le hz)
  have hhi : Real.log (δ/h) < ((k:ℝ)+1)*Real.log 2 :=
    (div_lt_iff₀ hLog).mp (Nat.lt_floor_add_one z)
  rw [← Real.log_pow] at hlo
  have hhi' : Real.log (δ/h) < Real.log ((2:ℝ)^(k+1)) := by
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using hhi
  have hleft := (Real.log_le_log_iff (pow_pos (by norm_num) k) (div_pos hδ₀ hh)).mp hlo
  have hright := (Real.log_lt_log_iff (div_pos hδ₀ hh) (pow_pos (by norm_num) (k+1))).mp hhi'
  refine ⟨?_,?_⟩
  · exact (mul_comm h _).le.trans ((le_div_iff₀ hh).mp hleft)
  · calc
      δ < (2:ℝ)^(k+1)*h := (div_lt_iff₀ hh).mp hright
      _ = _ := by rw [pow_succ]; ring

theorem upper_strip_group_count {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (j i : ℕ) :
    let h := upperShift r A i
    let R := 16*upperGrowth A j*(2:ℝ)^i*upperRankShift r A i
    (stripDepth h R:ℝ) ≤ 5+(i:ℝ)+102*Real.log A+12*Real.log ((j:ℝ)+1) := by
  let h := upperShift r A i
  let R := 16*upperGrowth A j*(2:ℝ)^i*upperRankShift r A i
  have hA₀ := zero_lt_one.trans_le hA
  have hh := upperShift_pos hr hA₀ i
  have hR : R/h = 16*A^51*((j:ℝ)+1)^6*(2:ℝ)^i := by
    unfold R upperGrowth upperRankShift h
    rw [show (51:ℕ)=50+1 by decide,pow_succ]
    field_simp
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 ≤ Real.log (R/h)/Real.log 2 := by
    rw [hR]
    apply div_nonneg _ hLog.le
    apply Real.log_nonneg
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by norm_num))
    apply one_le_mul_of_one_le_of_one_le _
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) j)))
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hA)
  have hHalf : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have hLogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hLogj : 0 ≤ Real.log ((j:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hLogR : Real.log (R/h) = (4+(i:ℝ))*Real.log 2+51*Real.log A+6*Real.log ((j:ℝ)+1) := by
    rw [hR,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),show (16:ℝ)=2^4 by norm_num]
    simp only [Real.log_pow,Nat.cast_ofNat]
    ring
  have hEq : Real.log (R/h)/Real.log 2 =
      4+(i:ℝ)+(51*Real.log A+6*Real.log ((j:ℝ)+1))/Real.log 2 := by
    rw [hLogR]
    field_simp
    ring
  have hBound : (51*Real.log A+6*Real.log ((j:ℝ)+1))/Real.log 2 ≤
      102*Real.log A+12*Real.log ((j:ℝ)+1) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hHalf).trans_eq ?_
    ring
  calc
    _ ≤ Real.log (R/h)/Real.log 2+1 := by
      unfold stripDepth
      push_cast
      exact add_le_add_left (Nat.floor_le hz) 1
    _ ≤ _ := by rw [hEq]; linarith only [hBound]

def stripAt {T : Type*} (p δ : T → ℝ) (y : ℝ) : Set T :=
  {z | p z ≤ y ∧ y ≤ p z+δ z}

def stripGroup {T : Type*} (p δ : T → ℝ) (h y : ℝ) (k : ℕ) : Set T :=
  stripAt p δ y ∩ {z | δ z ∈ Ico (h*(2:ℝ)^k) (2*(h*(2:ℝ)^k))}

set_option maxHeartbeats 1400000 in
theorem strip_reciprocal_bound {T : Type*} [MeasurableSpace T]
    {χ : Measure T} [IsFiniteMeasure χ] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p δ : T → ℝ} {G : Set ℝ} {K H h R y : ℝ}
    (hp : Measurable p) (hδ : Measurable δ) (hDom : χ.map p ≤ μ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hh : 0 < h) (hHh : H ≤ h)
    (hCoarse : ∀ x ∈ G, ∀ l u : ℝ, x ∈ Icc l u → μ.real (Icc l u) ≤ K*(u-l+H))
    (hRange : ∀ᵐ z ∂χ, p z ∈ G ∧ h ≤ δ z ∧ δ z ≤ R) :
    (∫ z in stripAt p δ y, (δ z)⁻¹ ∂χ) ≤ 3*K*(stripDepth h R:ℝ) := by
  let N := stripDepth h R
  let J := stripAt p δ y
  let E (k : Fin N) := stripGroup p δ h y k.val
  let a (k : Fin N) := h*(2:ℝ)^k.val
  have ha (k : Fin N) : 0 < a k := by unfold a; positivity
  have hJ : MeasurableSet J := measurableSet_le hp measurable_const |>.inter
    (measurableSet_le measurable_const (hp.add hδ))
  have hE (k : Fin N) : MeasurableSet (E k) := hJ.inter (hδ measurableSet_Ico)
  have hMass (k : Fin N) : χ.real (E k) ≤ K*(2*a k+H) := by
    apply strip_marginal_mass hp hDom hK hH (ha k).le hCoarse
    filter_upwards [hRange.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem (hE k)] with z hz hze
    exact ⟨hz.1,hze.1.1,hze.1.2,hze.2.2.le⟩
  have hGroup (k : Fin N) : (a k)⁻¹*χ.real (E k) ≤ 3*K := by
    have hak : H ≤ a k := hHh.trans (le_mul_of_one_le_right hh.le (one_le_pow₀ (by norm_num)))
    calc
      _ ≤ (a k)⁻¹*(K*(2*a k+H)) := mul_le_mul_of_nonneg_left (hMass k) (by positivity)
      _ ≤ (a k)⁻¹*(K*(3*a k)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hak]) hK) (by positivity)
      _ = _ := by rw [show K*(3*a k) = (a k)*(3*K) by ring,← mul_assoc,inv_mul_cancel₀ (ha k).ne',one_mul]
  let F (k : Fin N) := Set.indicator (E k) (fun _ => (a k)⁻¹)
  have hF (k : Fin N) : Integrable (F k) χ := (integrable_const _).indicator (hE k)
  have hRecip : Integrable (fun z => (δ z)⁻¹) χ := by
    refine Integrable.of_bound hδ.inv.aestronglyMeasurable h⁻¹ ?_
    filter_upwards [hRange] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hh.le.trans hz.2.1))]
    exact inv_anti₀ hh hz.2.1
  rw [← integral_indicator hJ]
  calc
    _ ≤ ∫ z, ∑ k, F k z ∂χ := by
      apply integral_mono_ae (hRecip.indicator hJ) (integrable_finsetSum Finset.univ (fun k _ => hF k))
      filter_upwards [hRange] with z hz
      have hN₀ (k : Fin N) : 0 ≤ F k z :=
        (indicator_nonneg (s:=E k) (f:=fun _ => (a k)⁻¹) fun _ _ => inv_nonneg.mpr (ha k).le) z
      by_cases hS : z ∈ J
      · obtain ⟨k,hlo,hhi⟩ := strip_group hh hz.2.1 hz.2.2
        have hEk : z ∈ E k := ⟨hS,hlo,hhi⟩
        rw [indicator_of_mem hS]
        exact (inv_anti₀ (ha k) hlo).trans ((by unfold F; rw [indicator_of_mem hEk] : (a k)⁻¹ ≤ F k z).trans
          (Finset.single_le_sum (f:=fun k => F k z) (fun i _ => hN₀ i) (Finset.mem_univ k)))
      · rw [indicator_of_notMem hS]
        exact Finset.sum_nonneg fun k _ => hN₀ k
    _ = ∑ k, (a k)⁻¹*χ.real (E k) := by
      rw [integral_finsetSum Finset.univ (fun k _ => hF k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [show F k = (E k).indicator (fun _ => (a k)⁻¹) from rfl,integral_indicator (hE k),setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ _k : Fin N, 3*K := Finset.sum_le_sum fun k _ => hGroup k
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end
end SKSharp.UpperFlank
