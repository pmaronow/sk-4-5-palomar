module
public import SX.Lower.Statements.Cubic

open scoped Classical
open MeasureTheory Filter Set
open SKSharp.Cavity (poolAverage poolAverage_const)

namespace SKSharp.Lower.Proofs

private lemma nat_le_two_pow_aux (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 0 < 2 ^ n := by positivity
    rw [pow_succ]
    omega

private lemma alpha_bounds {n : ℕ} (Q : SKSharp.Heat.CompactRow n) :
    0 ≤ Q.alpha ∧ Q.alpha ≤ Q.beta ^ 2 := by
  have ht0 : 0 < Q.time := Q.time_range.1
  have ht1 : Q.time < 1 := Q.time_range.2
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hd : (0:ℝ) < (n:ℝ) + 1 := by linarith
  have hb : 0 ≤ Q.beta ^ 2 := sq_nonneg _
  have key : Q.alpha = ((n:ℝ) / ((n:ℝ) + 1)) * (Q.time * Q.beta ^ 2) := by
    show (n:ℝ) * (Q.time * (Q.beta ^ 2 / ((n:ℝ) + 1))) = _
    ring
  have hq0 : 0 ≤ (n:ℝ) / ((n:ℝ) + 1) := div_nonneg hn hd.le
  have hq1 : (n:ℝ) / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one hd]
    linarith
  rw [key]
  constructor
  · exact mul_nonneg hq0 (mul_nonneg ht0.le hb)
  · have h1 : (n:ℝ) / ((n:ℝ) + 1) * (Q.time * Q.beta ^ 2) ≤ Q.time * Q.beta ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg ht0.le hb) hq1
    have h2 : Q.time * Q.beta ^ 2 ≤ Q.beta ^ 2 := mul_le_of_le_one_left hb ht1.le
    exact h1.trans h2

private lemma pa_abs_le {K : Finset ℕ} {j : ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ S ∈ K.powersetCard j, |f S| ≤ g S) :
    |poolAverage K j f| ≤ poolAverage K j g := by
  unfold poolAverage
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((K.card.choose j : ℕ) : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)) (by positivity)

private lemma pa_mono {K : Finset ℕ} {j : ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ S ∈ K.powersetCard j, f S ≤ g S) :
    poolAverage K j f ≤ poolAverage K j g := by
  unfold poolAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

private lemma pa_mul {K : Finset ℕ} {j : ℕ} (c : ℝ) (f : Finset ℕ → ℝ) :
    poolAverage K j (fun S => c * f S) = c * poolAverage K j f := by
  unfold poolAverage
  simp only [← Finset.mul_sum]
  ring

private lemma pa_integral {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {K : Finset ℕ} {j : ℕ} {H : Finset ℕ → Z → ℝ}
    (hH : ∀ S ∈ K.powersetCard j, Integrable (H S) μ) :
    Integrable (fun x => poolAverage K j (fun S => H S x)) μ ∧
    ∫ x, poolAverage K j (fun S => H S x) ∂μ = poolAverage K j (fun S => ∫ x, H S x ∂μ) := by
  unfold poolAverage
  refine ⟨(integrable_finsetSum _ hH).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hH]

private lemma list_sum_integrable {Z ι : Type} [MeasurableSpace Z] {μ : Measure Z}
    (F : ι → Z → ℝ) (L : List ι) (hi : ∀ R ∈ L, Integrable (F R) μ) :
    Integrable (fun x => (L.map fun R => F R x).sum) μ := by
  induction L with
  | nil => simp
  | cons R L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hi R (by simp)).add (ih fun R' hR' => hi R' (by simp [hR']))

private lemma list_sum_integral_le {Z ι : Type} [MeasurableSpace Z] {μ : Measure Z}
    (F : ι → Z → ℝ) (B : ℝ) (L : List ι) (hi : ∀ R ∈ L, Integrable (F R) μ)
    (hb : ∀ R ∈ L, ∫ x, F R x ∂μ ≤ B) :
    ∫ x, (L.map fun R => F R x).sum ∂μ ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons R L ih =>
    have hint := list_sum_integrable F L (fun R' hR' => hi R' (by simp [hR']))
    have ih' := ih (fun R' hR' => hi R' (by simp [hR'])) (fun R' hR' => hb R' (by simp [hR']))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [integral_add (hi R (by simp)) hint]
    push_cast
    linarith [hb R (by simp)]

private lemma stamp_integral {Z ι : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] (F : ι → Z → ℝ) (c0 : ℝ) (L : List ι)
    (hi : ∀ R ∈ L, Integrable (F R) μ) :
    Integrable (fun x => c0 + (L.map fun R => F R x).sum) μ ∧
    ∫ x, (c0 + (L.map fun R => F R x).sum) ∂μ =
      μ.real univ * c0 + ∫ x, (L.map fun R => F R x).sum ∂μ := by
  refine ⟨(integrable_const c0).add (list_sum_integrable F L hi), ?_⟩
  rw [integral_add (integrable_const c0) (list_sum_integrable F L hi), integral_const, smul_eq_mul]

public theorem CubicSum : SKSharp.Low.CubicSumStatement := by
  intro _ P D M K C
  obtain ⟨E, hE⟩ : ∃ E : ℕ, (P.β ^ 2) ^ 3 ≤ (E : ℝ) := ⟨⌈(P.β ^ 2) ^ 3⌉₊, Nat.le_ceil _⟩
  refine ⟨M + K + C + E + 1, ?_⟩
  intro X Z _ μ f j Y hS
  have := Y.finite
  choose S hlen hfresh hdiff hscreen using hS
  have hr : 0 ≤ X.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr3 : 0 ≤ X.r ^ 3 := pow_nonneg hr 3
  obtain ⟨hα0, hαle⟩ := alpha_bounds X.Q
  rw [show X.Q.beta = P.β from X.hβ] at hαle
  have hα2 : 0 ≤ X.Q.alpha / 2 := by linarith
  have hβ2 : 0 ≤ P.β ^ 2 := sq_nonneg _
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have h1 : X.Q.alpha / 2 ≤ P.β ^ 2 := by linarith
  have h2 : (X.Q.alpha / 2) ^ 3 ≤ (P.β ^ 2) ^ 3 := pow_le_pow_left₀ hα2 h1 3
  have h4 : 0 ≤ (X.Q.alpha / 2) ^ 3 := pow_nonneg hα2 3
  have hkE : (X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤ (E : ℝ) := by
    rw [hfac]
    linarith
  have hkNonneg : 0 ≤ (X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ) :=
    div_nonneg h4 (by positivity)

  obtain ⟨Hf, hHf⟩ : ∃ Hf : Finset ℕ → Z → ℝ, ∀ (A : Finset ℕ) (h : A.card = 3) (x : Z),
      Hf A x = SKSharp.Sides.price j M * X.r ^ 3 +
        ((S A h).allRoutes.map fun R =>
          if SKSharp.Low.CubicFresh A R then (S A h).amount R x else 0).sum :=
    ⟨fun A x => if h : A.card = 3 then SKSharp.Sides.price j M * X.r ^ 3 +
        ((S A h).allRoutes.map fun R =>
          if SKSharp.Low.CubicFresh A R then (S A h).amount R x else 0).sum else 0,
      fun A h x => by simp [h]⟩
  have hcard : ∀ A ∈ (Finset.range 4).powersetCard 3, A.card = 3 :=
    fun A hA => (Finset.mem_powersetCard.mp hA).2
  have hB0 : 0 ≤ SKSharp.Sides.price j C * X.r ^ 3 :=
    mul_nonneg (SKSharp.Sides.price_pos j C).le hr3
  have hc0 : 0 ≤ SKSharp.Sides.price j M * X.r ^ 3 :=
    mul_nonneg (SKSharp.Sides.price_pos j M).le hr3
  have hstamp : ∀ A ∈ (Finset.range 4).powersetCard 3, Integrable (Hf A) μ ∧
      ∫ x, Hf A x ∂μ ≤ SKSharp.Sides.price j M * X.r ^ 3 +
        SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3) := by
    intro A hA
    have hc := hcard A hA
    have hF : ∀ R ∈ (S A hc).allRoutes,
        Integrable (fun x => if SKSharp.Low.CubicFresh A R then (S A hc).amount R x else 0) μ ∧
        ∫ x, (if SKSharp.Low.CubicFresh A R then (S A hc).amount R x else 0) ∂μ ≤
          SKSharp.Sides.price j C * X.r ^ 3 := by
      intro R hR
      by_cases hf : SKSharp.Low.CubicFresh A R
      · obtain ⟨hb1, hb2⟩ := hfresh A hc R hR hf
        simp only [hf, ↓reduceIte]
        exact ⟨hb1, (integral_mono hb1 hb1.abs (fun x => le_abs_self _)).trans hb2⟩
      · simp only [hf, ↓reduceIte]
        exact ⟨integrable_const 0, by rw [integral_zero]; exact hB0⟩
    have hint := (stamp_integral (μ := μ)
      (fun R x => if SKSharp.Low.CubicFresh A R then (S A hc).amount R x else 0)
      (SKSharp.Sides.price j M * X.r ^ 3) (S A hc).allRoutes (fun R hR => (hF R hR).1))
    have hL : ∫ x, ((S A hc).allRoutes.map fun R =>
        if SKSharp.Low.CubicFresh A R then (S A hc).amount R x else 0).sum ∂μ ≤
        ((S A hc).allRoutes.length : ℝ) * (SKSharp.Sides.price j C * X.r ^ 3) :=
      list_sum_integral_le (fun R x => if SKSharp.Low.CubicFresh A R then (S A hc).amount R x else 0)
        (SKSharp.Sides.price j C * X.r ^ 3) (S A hc).allRoutes (fun R hR => (hF R hR).1)
        (fun R hR => (hF R hR).2)
    have hsum : ((S A hc).allRoutes.length : ℝ) * (SKSharp.Sides.price j C * X.r ^ 3) ≤
        SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3) :=
      mul_le_mul_of_nonneg_right (hlen A hc) hB0
    have hmu : μ.real univ * (SKSharp.Sides.price j M * X.r ^ 3) ≤
        SKSharp.Sides.price j M * X.r ^ 3 :=
      mul_le_of_le_one_left hc0 Y.mass
    have hintHf : ∫ x, Hf A x ∂μ = μ.real univ * (SKSharp.Sides.price j M * X.r ^ 3) +
        ∫ x, ((S A hc).allRoutes.map fun R =>
          if SKSharp.Low.CubicFresh A R then (S A hc).amount R x else 0).sum ∂μ := by
      simp only [hHf A hc]
      exact hint.2
    have hIntHf : Integrable (Hf A) μ := by
      have : Hf A = fun x => SKSharp.Sides.price j M * X.r ^ 3 +
          ((S A hc).allRoutes.map fun R =>
            if SKSharp.Low.CubicFresh A R then (S A hc).amount R x else 0).sum :=
        funext (hHf A hc)
      rw [this]
      exact hint.1
    refine ⟨hIntHf, ?_⟩
    rw [hintHf]
    linarith [hmu, hsum, hL]

  have hae : ∀ᵐ x ∂μ, ∀ A ∈ (Finset.range 4).powersetCard 3,
      |Y.diff Y.G A x| ≤ Hf A x := by
    refine (Filter.eventually_all_finset _).2 (fun A hA => ?_)
    have hc := hcard A hA
    filter_upwards [hdiff A hc, hscreen A hc] with x h1 h2
    rw [hHf A hc x]
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

  have hfb : ∀ᵐ x ∂μ, |f x| ≤ ((X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ)) *
      poolAverage (Finset.range 4) 3 (fun A => Hf A x) := by
    filter_upwards [Y.value, hae] with x hv hx
    have hv' : |f x| = |poolAverage (Finset.range 4) 3
        (fun A => (X.Q.alpha / 2) ^ A.card * Y.diff Y.G A x) / (Nat.factorial 3 : ℝ)| := hv
    have hpa : |poolAverage (Finset.range 4) 3
        (fun A => (X.Q.alpha / 2) ^ A.card * Y.diff Y.G A x)| ≤
        (X.Q.alpha / 2) ^ 3 * poolAverage (Finset.range 4) 3 (fun A => Hf A x) := by
      rw [← pa_mul]
      apply pa_abs_le
      intro A hA
      have hc := hcard A hA
      show |(X.Q.alpha / 2) ^ A.card * Y.diff Y.G A x| ≤ (X.Q.alpha / 2) ^ 3 * Hf A x
      rw [hc, abs_mul, abs_of_nonneg (pow_nonneg hα2 3)]
      exact mul_le_mul_of_nonneg_left (hx A hA) (pow_nonneg hα2 3)
    have h6 : (0:ℝ) < (Nat.factorial 3 : ℝ) := by positivity
    rw [hv', abs_div, abs_of_pos h6]
    calc _ ≤ (X.Q.alpha / 2) ^ 3 * poolAverage (Finset.range 4) 3 (fun A => Hf A x) /
          (Nat.factorial 3 : ℝ) := by gcongr
      _ = _ := by ring

  have hint_pool : ∀ A ∈ (Finset.range 4).powersetCard 3, Integrable (Hf A) μ :=
    fun A hA => (hstamp A hA).1
  obtain ⟨hGint, hGeq⟩ := pa_integral (μ := μ) (H := Hf) hint_pool
  have hTT0 : 0 ≤ SKSharp.Sides.price j M * X.r ^ 3 +
      SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3) :=
    add_nonneg hc0 (mul_nonneg (SKSharp.Sides.price_pos j K).le hB0)
  have hpool_bound : poolAverage (Finset.range 4) 3 (fun A => ∫ x, Hf A x ∂μ) ≤
      SKSharp.Sides.price j M * X.r ^ 3 +
        SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3) := by
    calc poolAverage (Finset.range 4) 3 (fun A => ∫ x, Hf A x ∂μ)
        ≤ poolAverage (Finset.range 4) 3 (fun _ => SKSharp.Sides.price j M * X.r ^ 3 +
            SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3)) :=
          pa_mono (fun A hA => (hstamp A hA).2)
      _ = _ := poolAverage_const _ (by simp) _
  have hmain : ∫ x, |f x| ∂μ ≤ ∫ x, ((X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ)) *
      poolAverage (Finset.range 4) 3 (fun A => Hf A x) ∂μ :=
    integral_mono_ae Y.int.abs (hGint.const_mul _) (hfb.mono fun x hx => hx)
  have hfinal : ∫ x, ((X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ)) *
      poolAverage (Finset.range 4) 3 (fun A => Hf A x) ∂μ ≤
      ((X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ)) *
        (SKSharp.Sides.price j M * X.r ^ 3 +
          SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3)) := by
    rw [integral_const_mul, hGeq]
    exact mul_le_mul_of_nonneg_left hpool_bound hkNonneg

  have hpM : SKSharp.Sides.price j M ≤ (2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) := by
    unfold SKSharp.Sides.price
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.mul_le_mul (by omega) le_rfl
  have hpKC : SKSharp.Sides.price j K * SKSharp.Sides.price j C ≤
      (2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) := by
    unfold SKSharp.Sides.price
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have h5 : (K + C) * (j + 1) ^ 2 ≤ (M + K + C) * (j + 1) ^ 2 :=
      Nat.mul_le_mul (by omega) le_rfl
    rw [Nat.add_mul] at h5
    exact h5
  have hT : SKSharp.Sides.price j M * X.r ^ 3 +
      SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3) ≤
      2 * (2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) * X.r ^ 3 := by
    have h6 := mul_le_mul_of_nonneg_right hpM hr3
    have h7 := mul_le_mul_of_nonneg_right hpKC hr3
    linarith [h6, h7]
  have hE2 : (2:ℝ) * E ≤ (2:ℝ) ^ ((E + 1) * (j + 1) ^ 2) := by
    have hn : 2 * E ≤ 2 ^ (E + 1) := by
      have := nat_le_two_pow_aux E
      rw [pow_succ]
      omega
    have hn' : (2:ℝ) * E ≤ (2:ℝ) ^ (E + 1) := by exact_mod_cast hn
    have hexp : E + 1 ≤ (E + 1) * (j + 1) ^ 2 :=
      le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.succ_pos j))
    exact hn'.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hpow : (2:ℝ) ^ ((E + 1) * (j + 1) ^ 2) * (2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) =
      SKSharp.Sides.price j (M + K + C + E + 1) := by
    unfold SKSharp.Sides.price
    rw [← pow_add]
    congr 1
    ring
  have hkT : ((X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ)) *
      (SKSharp.Sides.price j M * X.r ^ 3 +
        SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3)) ≤
      SKSharp.Sides.price j (M + K + C + E + 1) * X.r ^ 3 := by
    calc ((X.Q.alpha / 2) ^ 3 / (Nat.factorial 3 : ℝ)) *
          (SKSharp.Sides.price j M * X.r ^ 3 +
            SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3))
        ≤ (E : ℝ) * (SKSharp.Sides.price j M * X.r ^ 3 +
            SKSharp.Sides.price j K * (SKSharp.Sides.price j C * X.r ^ 3)) :=
          mul_le_mul_of_nonneg_right hkE hTT0
      _ ≤ (E : ℝ) * (2 * (2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) * X.r ^ 3) :=
          mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg E)
      _ = (2 * (E : ℝ)) * ((2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) * X.r ^ 3) := by ring
      _ ≤ (2:ℝ) ^ ((E + 1) * (j + 1) ^ 2) * ((2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) * X.r ^ 3) :=
          mul_le_mul_of_nonneg_right hE2
            (mul_nonneg (by positivity) hr3)
      _ = (2:ℝ) ^ ((E + 1) * (j + 1) ^ 2) * (2:ℝ) ^ ((M + K + C) * (j + 1) ^ 2) * X.r ^ 3 := by
          ring
      _ = SKSharp.Sides.price j (M + K + C + E + 1) * X.r ^ 3 := by rw [hpow]
  unfold SKSharp.Low.Bill
  exact ⟨Y.int, hmain.trans (hfinal.trans hkT)⟩

end SKSharp.Lower.Proofs
