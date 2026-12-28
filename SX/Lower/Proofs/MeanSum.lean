module
public import SX.Lower.Statements.MeanOff

namespace SKSharp.Lower.Proofs

open SKSharp.Low SKUpper MeasureTheory Set Filter
open scoped Classical

set_option maxHeartbeats 400000

private theorem list_bill {β α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : β → α → ℝ) (K : ℝ) (l : List β)
    (h : ∀ R ∈ l, Integrable (g R) μ ∧ ∫ z, |g R z| ∂μ ≤ K) :
    Integrable (fun z => (l.map fun R => g R z).sum) μ ∧
      ∫ z, |(l.map fun R => g R z).sum| ∂μ ≤ (l.length : ℝ) * K := by
  induction l with
  | nil => simp
  | cons R l ih =>
    obtain ⟨h1, h2⟩ := h R (by simp)
    obtain ⟨ih1, ih2⟩ := ih fun R' hR' => h R' (by simp [hR'])
    have hsum : ∀ z, ((R :: l).map fun R' => g R' z).sum
        = g R z + (l.map fun R' => g R' z).sum := by
      intro z
      simp
    simp only [hsum]
    refine ⟨h1.add ih1, ?_⟩
    calc ∫ z, |g R z + (l.map fun R' => g R' z).sum| ∂μ
        ≤ ∫ z, (|g R z| + |(l.map fun R' => g R' z).sum|) ∂μ :=
          integral_mono (h1.add ih1).abs (h1.abs.add ih1.abs) (fun z => abs_add_le _ _)
      _ = (∫ z, |g R z| ∂μ) + ∫ z, |(l.map fun R' => g R' z).sum| ∂μ :=
          integral_add h1.abs ih1.abs
      _ ≤ K + (l.length : ℝ) * K := add_le_add h2 ih2
      _ = ((R :: l).length : ℝ) * K := by simp; ring

private theorem pair_bound {P : Parameters} (X : Sample P) {i j : ℕ} (k : ℕ) (K : ℝ)
    (hK : 0 ≤ K) (B : MeanPanel i j) (hst : MeanStamp X B) (hlen : B.list.length ≤ 2 ^ k)
    (hbill : ∀ R ∈ B.list, Bill X.square (B.read X R) K) :
    Integrable (Sample.delta (X.meanRaw i j)) X.square ∧
      ∫ z, |Sample.delta (X.meanRaw i j) z| ∂X.square ≤ 2 ^ k * K := by
  refine ⟨hst.raw, ?_⟩
  have hl2 : ∫ z, |(B.list.map fun R => B.read X R z).sum| ∂X.square
      ≤ (B.list.length : ℝ) * K :=
    (list_bill X.square (fun R z => B.read X R z) K B.list
      (fun R hR => hbill R hR)).2
  rw [integral_congr_ae hst.exactSum]
  have hk : (B.list.length : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hlen
  have hmul := mul_le_mul_of_nonneg_right hk hK
  linarith

public theorem MeanSum : SKSharp.Low.MeanSumStatement := by
  unfold SKSharp.Low.MeanSumStatement
  intro _hnorm P g k c
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt
    (P.β ^ 4 / 8 * ((2:ℝ) ^ k * ((2:ℝ) ^ c * P.A))) (one_lt_two : (1:ℝ) < 2)
  refine ⟨C, fun X _ _ _ hyp => ?_⟩

  have hr : 0 ≤ X.r := (SKSharp.radius_pos (by have := X.hn; omega)).le
  have hL : 0 ≤ X.L := by
    show 0 ≤ X.r * X.b ^ 4
    exact mul_nonneg hr (by positivity)
  have hD : 0 ≤ defect X.D := by
    unfold defect
    exact QuantitativePaper.vectorInterpolationDefect_nonneg X.D.positiveSize _ _ _ _ _
  have hQβ : X.Q.beta = P.β := X.hβ
  have hα0 : 0 ≤ X.Q.alpha := X.Q.alpha_pos.le
  have hαle : X.Q.alpha ≤ P.β ^ 2 := by
    have h := SKSharp.Heat.Sites.alpha_le X.Q
    rw [hQβ] at h
    exact h
  set K0 : ℝ := (2:ℝ) ^ c * X.L * defect X.D with hK0def
  have hK0 : 0 ≤ K0 := by
    rw [hK0def]
    exact mul_nonneg (mul_nonneg (by positivity) hL) hD

  have hpair : ∀ i j, i ≠ j → Integrable (Sample.delta (X.meanRaw i j)) X.square ∧
      ∫ z, |Sample.delta (X.meanRaw i j) z| ∂X.square ≤ 2 ^ k * K0 := by
    intro i j hij
    obtain ⟨B, hlen, hst, hbill⟩ := hyp i j hij
    exact pair_bound X k K0 hK0 B hst hlen hbill

  have hslot : ∀ x, X.slot [] 3 false x = X.Q.alpha ^ 2 / 8 *
      SKSharp.Cavity.poolAverage (Finset.range 4) 2 (fun A =>
        X.meanRaw (SKSharp.Heat.Sites.combMark A)
          (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) x) := by
    intro x
    rfl
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = X.Q.alpha ^ 2 / 8 *
      (((Finset.range 4).card.choose 2 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hwdef]
    positivity
  have key : ∀ x, X.slot [] 3 false x = ∑ A ∈ (Finset.range 4).powersetCard 2,
      w * X.meanRaw (SKSharp.Heat.Sites.combMark A)
        (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) x := by
    intro x
    rw [hslot x, hwdef]
    unfold SKSharp.Cavity.poolAverage
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    ring
  have hdel : ∀ z, Sample.delta (X.slot [] 3 false) z = ∑ A ∈ (Finset.range 4).powersetCard 2,
      w * Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
        (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z := by
    intro z
    unfold Sample.delta
    rw [key z.2, key z.1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    ring
  have hint_pair : ∀ A ∈ (Finset.range 4).powersetCard 2,
      Integrable (Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
        (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))))) X.square ∧
      ∫ z, |Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
        (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z| ∂X.square
        ≤ 2 ^ k * K0 := by
    intro A hA
    have hcard : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    have hne : SKSharp.Heat.Sites.combMark A
        ≠ SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)) :=
      (SKSharp.Heat.Sites.combMark_pair hcard).1
    exact hpair _ _ hne
  have hint_del : Integrable (Sample.delta (X.slot [] 3 false)) X.square :=
    (integrable_finsetSum _ fun A hA => (hint_pair A hA).1.const_mul w).congr
      (ae_of_all _ fun z => (hdel z).symm)
  have hpt : ∀ z, |Sample.delta (X.slot [] 3 false) z| ≤
      ∑ A ∈ (Finset.range 4).powersetCard 2,
        w * |Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
          (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z| := by
    intro z
    rw [hdel z]
    calc |∑ A ∈ (Finset.range 4).powersetCard 2,
          w * Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
            (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z|
        ≤ ∑ A ∈ (Finset.range 4).powersetCard 2,
          |w * Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
            (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun A _ => by rw [abs_mul, abs_of_nonneg hw0]
  have hI : ∫ z, |Sample.delta (X.slot [] 3 false) z| ∂X.square
      ≤ ∑ A ∈ (Finset.range 4).powersetCard 2, w * (2 ^ k * K0) := by
    calc ∫ z, |Sample.delta (X.slot [] 3 false) z| ∂X.square
        ≤ ∫ z, ∑ A ∈ (Finset.range 4).powersetCard 2,
          w * |Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
            (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z| ∂X.square :=
          integral_mono hint_del.abs
            (integrable_finsetSum _ fun A hA => ((hint_pair A hA).1.abs).const_mul w) hpt
      _ = ∑ A ∈ (Finset.range 4).powersetCard 2, ∫ z,
          w * |Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
            (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z| ∂X.square :=
          integral_finsetSum _ fun A hA => ((hint_pair A hA).1.abs).const_mul w
      _ = ∑ A ∈ (Finset.range 4).powersetCard 2, w * ∫ z,
          |Sample.delta (X.meanRaw (SKSharp.Heat.Sites.combMark A)
            (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) z| ∂X.square :=
          Finset.sum_congr rfl fun A _ => integral_const_mul _ _
      _ ≤ ∑ A ∈ (Finset.range 4).powersetCard 2, w * (2 ^ k * K0) :=
          Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hint_pair A hA).2 hw0
  have hsumw : ∑ A ∈ (Finset.range 4).powersetCard 2, w * (2 ^ k * K0)
      = X.Q.alpha ^ 2 / 8 * (2 ^ k * K0) := by
    have hch : (((Finset.range 4).card.choose 2 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by decide)
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hwdef]
    field_simp

  have hkey : X.L * defect X.D ≤ P.A * X.r ^ 3 := by
    have hLd : X.L * defect X.D ≤ X.L * (P.A * (X.r / X.b ^ 3) ^ 2) :=
      mul_le_mul_of_nonneg_left X.small hL
    have hb0 : X.b ≠ 0 := (by linarith [X.hb] : (0:ℝ) < X.b).ne'
    have heq : X.L * (P.A * (X.r / X.b ^ 3) ^ 2) = P.A * X.r ^ 3 * (1 / X.b ^ 2) := by
      show X.r * X.b ^ 4 * (P.A * (X.r / X.b ^ 3) ^ 2) = P.A * X.r ^ 3 * (1 / X.b ^ 2)
      field_simp
    have h1b : 1 / X.b ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [X.hb]
    have hAr : 0 ≤ P.A * X.r ^ 3 := mul_nonneg P.hA.le (pow_nonneg hr 3)
    calc X.L * defect X.D ≤ X.L * (P.A * (X.r / X.b ^ 3) ^ 2) := hLd
      _ = P.A * X.r ^ 3 * (1 / X.b ^ 2) := heq
      _ ≤ P.A * X.r ^ 3 * 1 := mul_le_mul_of_nonneg_left h1b hAr
      _ = P.A * X.r ^ 3 := mul_one _
  have hK : K0 ≤ 2 ^ c * (P.A * X.r ^ 3) := by
    rw [hK0def]
    calc (2:ℝ) ^ c * X.L * defect X.D = 2 ^ c * (X.L * defect X.D) := by ring
      _ ≤ 2 ^ c * (P.A * X.r ^ 3) := mul_le_mul_of_nonneg_left hkey (by positivity)
  have hα2 : X.Q.alpha ^ 2 ≤ P.β ^ 4 := by
    calc X.Q.alpha ^ 2 ≤ (P.β ^ 2) ^ 2 := pow_le_pow_left₀ hα0 hαle 2
      _ = P.β ^ 4 := by ring
  have hfin : X.Q.alpha ^ 2 / 8 * (2 ^ k * K0)
      ≤ P.β ^ 4 / 8 * ((2:ℝ) ^ k * ((2:ℝ) ^ c * P.A)) * X.r ^ 3 := by
    have hk0 : (0:ℝ) ≤ 2 ^ k * K0 := mul_nonneg (by positivity) hK0
    calc X.Q.alpha ^ 2 / 8 * (2 ^ k * K0) ≤ P.β ^ 4 / 8 * (2 ^ k * K0) :=
          mul_le_mul_of_nonneg_right (by linarith) hk0
      _ ≤ P.β ^ 4 / 8 * (2 ^ k * (2 ^ c * (P.A * X.r ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (by positivity))
            (by positivity)
      _ = P.β ^ 4 / 8 * ((2:ℝ) ^ k * ((2:ℝ) ^ c * P.A)) * X.r ^ 3 := by ring
  unfold SKSharp.Low.Bill
  refine ⟨hint_del, ?_⟩
  calc ∫ z, |Sample.delta (X.slot [] 3 false) z| ∂X.square
      ≤ X.Q.alpha ^ 2 / 8 * (2 ^ k * K0) := hI.trans_eq hsumw
    _ ≤ P.β ^ 4 / 8 * ((2:ℝ) ^ k * ((2:ℝ) ^ c * P.A)) * X.r ^ 3 := hfin
    _ ≤ (2:ℝ) ^ C * X.r ^ 3 := mul_le_mul_of_nonneg_right hC.le (pow_nonneg hr 3)

end SKSharp.Lower.Proofs
