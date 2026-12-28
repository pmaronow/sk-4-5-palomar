module
public import UFarActual
public import SKUpper.Geometry.Cuts
import all SKUpper.Geometry.Cuts
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter Set MeasureTheory SKUpper
open scoped BigOperators ENNReal

namespace SKSharp
noncomputable section

open private Geometry.exists_far_dyad from SKUpper.Geometry.Cuts

private theorem farLog_ge_one (n : ℕ) : 1 ≤ logSize n :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

def farLevels (D : Trial) (k : ℝ) : Set Level :=
  ⋃ i ∈ cutBandIndices D.s, (cdfBand D i ∩ physicalInterior) \ hardNear D i k

private def farIndices (D : Trial) : Finset ℕ :=
  Finset.range (⌊Real.logb 2 (2 * D.N)⌋₊ + 1)

private theorem farLevelCover (D : Trial) {k : ℝ} (hk : 1 ≤ k)
    (hS : (D.N:ℝ)⁻¹ ≤ D.s) (hMap : StrictMono (varianceMap D)) :
    farLevels D k ⊆ ⋃ i ∈ cutBandIndices D.s, ⋃ m ∈ farIndices D, farShell D i m k := by
  intro q hq
  obtain ⟨i,hi,⟨hBand,hQ⟩,ho⟩ := Set.mem_iUnion₂.mp hq
  have hk' : 0 < k := zero_lt_one.trans_le hk
  let v := bandValue D.s i
  have hv := Geometry.bandValue_pos D i
  have hp : k*v < (varianceMap D q : ℝ) := lt_of_not_ge fun h => ho ⟨hBand,h⟩
  have hq1 : (varianceMap D q : ℝ) < 1 := by
    have hh : (varianceMap D q : ℝ) < (varianceMap D 1 : ℝ) :=
      hMap (show q < (1:Level) from hQ.2)
    exact hh.trans_le (varianceMap D 1).property.2
  obtain ⟨m,hm,hml,hmu⟩ := Geometry.exists_far_dyad ((mul_pos hk' hv).trans hp) hq1
  have hN : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hBandS : D.s ≤ v := le_mul_of_one_le_left D.floorRange.1.le (one_le_pow₀ (by norm_num))
  have hInv : (D.N:ℝ)⁻¹ < 2 * ((2:ℝ)^m)⁻¹ :=
    ((hS.trans hBandS).trans (le_mul_of_one_le_left hv.le hk)).trans_lt (hp.trans hmu)
  have hPow : (2:ℝ)^m ≤ 2*D.N := by
    rw [← div_eq_mul_inv] at hInv
    have he := (lt_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) m)).mp hInv
    rw [← div_eq_inv_mul, div_lt_iff₀ hN] at he
    exact he.le
  have hLog : 0 ≤ Real.logb 2 (2*D.N) := Real.logb_nonneg (by norm_num) (by
    have hN1 : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
    linarith)
  have hIndex : m ∈ farIndices D := Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_floor_iff hLog).2 (by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact hPow)))
  exact Set.mem_iUnion₂.mpr ⟨i,hi,Set.mem_iUnion₂.mpr
    ⟨m,hIndex,hBand,hm,hQ.1,hQ.2,hp,hml,hmu⟩⟩

private theorem cutLog_count (D : Trial) (hS : (D.N : ℝ)⁻¹ ≤ D.s) :
    ((cutBandIndices D.s).card : ℝ) ≤ (2 + (Real.log 2)⁻¹) * logSize D.N ∧
    ((Finset.range (⌊Real.logb 2 (2 * D.N)⌋₊ + 1)).card : ℝ) ≤
      (2 + (Real.log 2)⁻¹) * logSize D.N := by
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN1 : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hs := D.floorRange.1
  have hsinv : D.s⁻¹ ≤ (D.N : ℝ) := by rwa [inv_le_comm₀ hs hN]
  have hL := farLog_ge_one D.N
  have hlog : Real.log D.N ≤ logSize D.N := by
    have h := Real.log_le_log hN (by linarith : (D.N : ℝ) ≤ 2 + D.N)
    unfold logSize
    linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor {x : ℝ} (hx : 1 ≤ x) :
      (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 :=
    Nat.floor_le (Real.logb_nonneg (by norm_num) hx)
  constructor
  · rw [cutBandIndices, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have h₁ := hfloor ((one_le_inv₀ hs).2 (D.floorRange.2.trans (by norm_num)))
    have h₂ := div_le_div_of_nonneg_right
      ((Real.log_le_log (inv_pos.mpr hs) hsinv).trans hlog) hL2.le
    calc
      _ ≤ logSize D.N / Real.log 2 + 1 := by linarith
      _ ≤ (2 + (Real.log 2)⁻¹) * logSize D.N := by
        rw [div_eq_mul_inv]; nlinarith only [hL]
  · rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have h₁ := hfloor (show 1 ≤ 2 * (D.N : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hN.ne', add_div, div_self hL2.ne'] at h₁
    have h₂ := div_le_div_of_nonneg_right hlog hL2.le
    calc
      _ ≤ logSize D.N / Real.log 2 + 2 := by linarith
      _ ≤ (2 + (Real.log 2)⁻¹) * logSize D.N := by
        rw [div_eq_mul_inv]; nlinarith only [hL]

private theorem farVariance_union_finset {ι : Type} (D : Trial) (hρ : 0 < D.ρ)
    (S : Finset ι) (A : ι → Set Level) :
    integratedVariance D ((freeMeasure D).restrict (⋃ i ∈ S, A i)) ≤
      ∑ i ∈ S, integratedVariance D ((freeMeasure D).restrict (A i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [integratedVariance]
  | @insert i S hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    have hInt := (physicalTraceDecompositionV3 D hρ).varianceIntegrable
    change (∫ q, varianceIntegrand D q ∂_) ≤
      (∫ q, varianceIntegrand D q ∂_) + (∫ q, varianceIntegrand D q ∂_)
    rw [← integral_add_measure hInt.restrict hInt.restrict]
    exact integral_mono_measure (Measure.restrict_union_le _ _)
      (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (hInt.restrict.add_measure hInt.restrict)

theorem farVariance_sum (D : Trial) {k : ℝ} (hk : 1 ≤ k) (hρ : 0 < D.ρ)
    (hS : (D.N:ℝ)⁻¹ ≤ D.s) (hMap : StrictMono (varianceMap D))
    {B : ℝ} (hB : 0 ≤ B)
    (hPrice : ∀ i ∈ cutBandIndices D.s, ∀ m : ℕ,
      (farShell D i m k).Nonempty →
      D.ρ * integratedVariance D ((freeMeasure D).restrict (farShell D i m k)) ≤ B) :
    D.ρ * integratedVariance D ((freeMeasure D).restrict (farLevels D k)) ≤
      ((2+(Real.log 2)⁻¹) * logSize D.N)^2 * B := by
  let I := cutBandIndices D.s
  let T := farIndices D
  let f (i m : ℕ) := integratedVariance D ((freeMeasure D).restrict (farShell D i m k))
  have hInt := (physicalTraceDecompositionV3 D hρ).varianceIntegrable
  have hc : ∀ i ∈ I, ∀ m ∈ T, D.ρ*f i m ≤ B := by
    intro i hi m _
    by_cases h : (farShell D i m k).Nonempty
    · exact hPrice i hi m h
    · simpa [f,Set.not_nonempty_iff_eq_empty.mp h,integratedVariance] using hB
  have hCounts := cutLog_count D hS
  calc
    _ ≤ D.ρ * integratedVariance D ((freeMeasure D).restrict
          (⋃ i ∈ I, ⋃ m ∈ T, farShell D i m k)) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure (Measure.restrict_mono (farLevelCover D hk hS hMap) le_rfl)
          (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hInt.restrict) hρ.le
    _ ≤ D.ρ * ∑ i ∈ I, integratedVariance D ((freeMeasure D).restrict
          (⋃ m ∈ T, farShell D i m k)) :=
      mul_le_mul_of_nonneg_left (farVariance_union_finset D hρ I _) hρ.le
    _ ≤ ∑ i ∈ I, ∑ m ∈ T, D.ρ*f i m := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (farVariance_union_finset D hρ T _) hρ.le
    _ ≤ ∑ _i ∈ I, ∑ _m ∈ T, B := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hc i hi)
    _ = ((I.card:ℝ)*(T.card:ℝ))*B := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [pow_two]
      have hT : ((T.card:ℕ):ℝ) ≤ (2+(Real.log 2)⁻¹)*logSize D.N := hCounts.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul hCounts.1 hT (Nat.cast_nonneg _)
        ((Nat.cast_nonneg (α := ℝ) T.card).trans hT)) hB

theorem farVariance_sum_eventually {C a : ℝ} (hC : 0 < C) (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Trial) {k : ℝ}, D.N = n → 1 ≤ k →
      0 < D.ρ → hardStart n ≤ D.ρ → D.ρ ≤ 1 →
      (D.N:ℝ)⁻¹ ≤ D.s → StrictMono (varianceMap D) →
      (∀ i ∈ cutBandIndices D.s, ∀ m : ℕ, (farShell D i m k).Nonempty →
        D.ρ * integratedVariance D ((freeMeasure D).restrict (farShell D i m k)) ≤
          C * logSize n ^ a *
            (pressureBudget n * (radius n)^(1/100:ℝ) * (defectRatio D)^(2/9:ℝ))) →
      D.ρ * integratedVariance D ((freeMeasure D).restrict (farLevels D k)) ≤
        pressureBudget n * (D.ρ/hardStart n)^(-(1/10000:ℝ)) * (defectRatio D)^(2/9:ℝ) := by
  let U := 2+(Real.log 2)⁻¹
  have hU : 0 < U := add_pos (by norm_num) (inv_pos.mpr (Real.log_pos (by norm_num)))
  filter_upwards [eventually_ge_atTop 1, eventuallyClip (mul_pos (sq_pos_of_pos hU) hC)
    (add_nonneg ha (by norm_num : (0:ℝ) ≤ 2))] with n hn hUclip
  intro D k hN hk hρ hρ0 hρ1 hS hMap hPrice
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < hardStart n := pow_pos (radius_pos (by omega)) 2
  have hAn : D.ρ/hardStart n ≤ (n:ℝ) := by
    refine (div_le_div_of_nonneg_right hρ1 hs.le).trans ?_
    unfold hardStart endpointWidth
    rw [one_div, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_neg hn0.le]
    conv_rhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hA : 0 < D.ρ/hardStart n := div_pos hρ hs
  have hDec : (n:ℝ) ^ (1/1000:ℝ) * (radius n) ^ (1/100:ℝ) ≤
      (D.ρ/hardStart n)^(-(1/10000:ℝ)) := by
    unfold radius
    rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/1000:ℝ)+
      (-(1/5:ℝ))*(1/100) ≤ -(1/10000))).trans
        (Real.rpow_le_rpow_of_nonpos hA hAn (by norm_num))
  have hLog : 0 < logSize n := zero_lt_one.trans_le (farLog_ge_one n)
  have hP : 0 ≤ pressureBudget n := by unfold pressureBudget; positivity
  have hz : 0 ≤ defectRatio D := by
    have hd := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
      D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
    unfold defectRatio
    rw [hN]
    positivity
  have hPower := Real.rpow_nonneg hz (2/9:ℝ)
  have hR := Real.rpow_nonneg (radius_pos (by omega : 0 < n)).le (1/100:ℝ)
  have hFirst := farVariance_sum D hk hρ hS hMap (show 0 ≤
    C * logSize n ^ a * (pressureBudget n * (radius n)^(1/100:ℝ) *
      (defectRatio D)^(2/9:ℝ)) by positivity) hPrice
  rw [hN] at hFirst
  refine hFirst.trans ?_
  calc
    _ = (U^2*C * logSize n ^ (a+2)) * (radius n)^(1/100:ℝ) *
          (pressureBudget n * (defectRatio D)^(2/9:ℝ)) := by
      dsimp [U]
      rw [Real.rpow_add hLog, Real.rpow_two]
      ring
    _ ≤ ((n:ℝ)^(1/1000:ℝ) * (radius n)^(1/100:ℝ)) *
          (pressureBudget n * (defectRatio D)^(2/9:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUclip (by positivity)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hDec (by positivity)).trans_eq (by ring)

end
end SKSharp
