module
public import SX.Short.Statements.ShiftDirection

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical InnerProductSpace
open SKSharp.Twig
open SKSharp.Moving (Majorant)
open SKSharp.Path (unitSpin)

set_option maxHeartbeats 1000000

private theorem finite_bound {α : Type} [Finite α] (g : α → ℝ) :
    ∃ C : ℝ, ∀ a, |g a| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun a => |g a|).bddAbove
  exact ⟨C, fun a => hC ⟨a, rfl⟩⟩

private theorem nested_meas {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] (K : Kernel Ω Y) [IsMarkovKernel K]
    (h : Ω → Y → ℝ) (hm : ∀ y, Measurable fun ω => h ω y) :
    Measurable fun ω => ∫ y, h ω y ∂(K ω) := by
  have := Fintype.ofFinite Y
  have hK : ∀ y : Y, Measurable fun ω => (K ω).real {y} := fun y =>
    (Kernel.measurable_coe K (measurableSet_singleton y)).ennreal_toReal
  have hE : (fun ω => ∫ y, h ω y ∂(K ω)) =
      fun ω => ∑ y : Y, (K ω).real {y} * h ω y := by
    funext ω
    rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  rw [hE]
  exact Finset.measurable_sum _ fun y _ => (hK y).mul (hm y)

private theorem nested_integrable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    (K : Kernel Ω Y) [IsMarkovKernel K] {h : Ω → Y → ℝ}
    (hm : ∀ y, Measurable fun ω => h ω y) {C : ℝ} (hC : ∀ ω y, |h ω y| ≤ C) :
    Integrable (fun ω => ∫ y, h ω y ∂(K ω)) μ := by
  refine Integrable.of_bound (nested_meas K h hm).aestronglyMeasurable C
    (Eventually.of_forall fun ω => ?_)
  have hi := norm_integral_le_of_norm_le_const (μ := K ω) (f := fun y => h ω y) (C := C)
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC ω y)
  simpa using hi

private theorem nested_mono {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    (K : Kernel Ω Y) [IsMarkovKernel K] {h₁ h₂ : Ω → Y → ℝ}
    (hm₁ : ∀ y, Measurable fun ω => h₁ ω y) {C₁ : ℝ}
    (hC₁ : ∀ ω y, |h₁ ω y| ≤ C₁) (hm₂ : ∀ y, Measurable fun ω => h₂ ω y)
    {C₂ : ℝ} (hC₂ : ∀ ω y, |h₂ ω y| ≤ C₂) (hle : ∀ ω y, h₁ ω y ≤ h₂ ω y) :
    ∫ ω, ∫ y, h₁ ω y ∂(K ω) ∂μ ≤ ∫ ω, ∫ y, h₂ ω y ∂(K ω) ∂μ :=
  integral_mono (nested_integrable K hm₁ hC₁) (nested_integrable K hm₂ hC₂)
    fun ω => integral_mono Integrable.of_finite Integrable.of_finite (fun y => hle ω y)

private theorem nested_abs_le {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    (K : Kernel Ω Y) [IsMarkovKernel K] {g : Ω → Y → ℝ}
    (hm : ∀ y, Measurable fun ω => g ω y) {C : ℝ} (hC : ∀ ω y, |g ω y| ≤ C) :
    |∫ ω, ∫ y, g ω y ∂(K ω) ∂μ| ≤ ∫ ω, ∫ y, |g ω y| ∂(K ω) ∂μ := by
  have hm' : ∀ y, Measurable fun ω => |g ω y| := fun y => (hm y).abs
  have hC' : ∀ ω y, |(|g ω y|)| ≤ C := fun ω y => by rw [abs_abs]; exact hC ω y
  have h1 : |∫ ω, ∫ y, g ω y ∂(K ω) ∂μ| ≤
      ∫ ω, |∫ y, g ω y ∂(K ω)| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
      (fun ω => ∫ y, g ω y ∂(K ω))
  refine h1.trans (integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
    (nested_integrable K hm' hC') (Eventually.of_forall fun ω => ?_))
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := K ω) (fun y => g ω y)

private theorem nested_add {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    (K : Kernel Ω Y) [IsMarkovKernel K] {h₁ h₂ : Ω → Y → ℝ}
    (hm₁ : ∀ y, Measurable fun ω => h₁ ω y) {C₁ : ℝ}
    (hC₁ : ∀ ω y, |h₁ ω y| ≤ C₁) (hm₂ : ∀ y, Measurable fun ω => h₂ ω y)
    {C₂ : ℝ} (hC₂ : ∀ ω y, |h₂ ω y| ≤ C₂) :
    ∫ ω, ∫ y, (h₁ ω y + h₂ ω y) ∂(K ω) ∂μ =
      ∫ ω, ∫ y, h₁ ω y ∂(K ω) ∂μ + ∫ ω, ∫ y, h₂ ω y ∂(K ω) ∂μ := by
  have hpt : ∀ ω, ∫ y, (h₁ ω y + h₂ ω y) ∂(K ω) =
      (∫ y, h₁ ω y ∂(K ω)) + ∫ y, h₂ ω y ∂(K ω) :=
    fun ω => integral_add Integrable.of_finite Integrable.of_finite
  simp_rw [hpt]
  exact integral_add (nested_integrable K hm₁ hC₁) (nested_integrable K hm₂ hC₂)

private theorem nested_const_mul {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} (K : Kernel Ω Y) (c : ℝ) (h : Ω → Y → ℝ) :
    ∫ ω, ∫ y, c * h ω y ∂(K ω) ∂μ = c * ∫ ω, ∫ y, h ω y ∂(K ω) ∂μ := by
  simp_rw [integral_const_mul]

private theorem wsq_abs_le {x w Cw M : ℝ} (hw : |w| ≤ Cw) (hx : |x| ≤ M)
    (hC : 0 ≤ Cw) : |w * x ^ 2| ≤ Cw * M ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hsq : x ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  exact mul_le_mul hw hsq (sq_nonneg _) hC

private theorem sq_split3 (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

private theorem inner_bd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x d : E) {M N : ℝ} (hx : ‖x‖ ≤ M) (hd : ‖d‖ ≤ N) :
    |inner ℝ x d| ≤ M * N :=
  (abs_real_inner_le_norm x d).trans
    (mul_le_mul hx hd (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem meas_inner {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] {x d : Ω → E} (hx : Measurable x) (hd : Measurable d) :
    Measurable fun ω => inner ℝ (x ω) (d ω) :=
  (continuous_inner.measurable).comp (hx.prodMk hd)

private theorem split_bound {Ω Y E : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    (K : Kernel Ω Y) [IsMarkovKernel K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (wt : Y → ℝ) (hw : ∀ y, 0 ≤ wt y)
    (u a b c : Ω → Y → E) (d : Ω → E)
    (hu : ∀ ω y, u ω y = a ω y + b ω y + c ω y)
    (ha : ∀ y, Measurable fun ω => a ω y) (hb : ∀ y, Measurable fun ω => b ω y)
    (hc : ∀ y, Measurable fun ω => c ω y) (hd : Measurable d)
    (hab : ∀ ω y, ‖a ω y‖ ≤ 2 ∧ ‖b ω y‖ ≤ 2 ∧ ‖c ω y‖ ≤ 2)
    (hdn : ∀ ω, ‖d ω‖ ≤ 2) :
    ∫ ω, ∫ y, wt y * inner ℝ (u ω y) (d ω) ^ 2 ∂(K ω) ∂μ ≤
      3 * (∫ ω, ∫ y, wt y * inner ℝ (a ω y) (d ω) ^ 2 ∂(K ω) ∂μ +
        ∫ ω, ∫ y, wt y * inner ℝ (b ω y) (d ω) ^ 2 ∂(K ω) ∂μ +
        ∫ ω, ∫ y, wt y * inner ℝ (c ω y) (d ω) ^ 2 ∂(K ω) ∂μ) := by
  obtain ⟨Cw, hCw⟩ := finite_bound wt
  have hmu : ∀ y, Measurable fun ω => u ω y := fun y => by
    simp_rw [hu]
    exact ((ha y).add (hb y)).add (hc y)
  have hun : ∀ ω y, ‖u ω y‖ ≤ 6 := fun ω y => by
    rw [hu]
    have h1 := norm_add_le (a ω y + b ω y) (c ω y)
    have h2 := norm_add_le (a ω y) (b ω y)
    linarith [hab ω y]
  have hmI : ∀ x : Ω → Y → E, (∀ y, Measurable fun ω => x ω y) → ∀ y,
      Measurable fun ω => wt y * inner ℝ (x ω y) (d ω) ^ 2 := fun x hx y =>
    measurable_const.mul ((meas_inner (hx y) hd).pow_const 2)
  have hbI : ∀ (x : Ω → Y → E), (∀ ω y, ‖x ω y‖ ≤ 6) → ∀ ω y,
      |wt y * inner ℝ (x ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 := by
    intro x hx ω y
    have h0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw y)
    exact wsq_abs_le (hCw y) (inner_bd (x ω y) (d ω) (hx ω y) (hdn ω)) h0
  have hpt : ∀ ω y, wt y * inner ℝ (u ω y) (d ω) ^ 2 ≤
      3 * (wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2 +
        wt y * inner ℝ (c ω y) (d ω) ^ 2) := by
    intro ω y
    have h := mul_le_mul_of_nonneg_left
      (sq_split3 (inner ℝ (a ω y) (d ω)) (inner ℝ (b ω y) (d ω))
        (inner ℝ (c ω y) (d ω))) (hw y)
    rw [hu, inner_add_left, inner_add_left]
    nlinarith [h]
  have hmA := hmI a ha
  have hmB := hmI b hb
  have hmC := hmI c hc
  have hCA : ∀ ω y, |wt y * inner ℝ (a ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 :=
    hbI a (fun ω y => by linarith [(hab ω y).1])
  have hCB : ∀ ω y, |wt y * inner ℝ (b ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 :=
    hbI b (fun ω y => by linarith [(hab ω y).2.1])
  have hCC : ∀ ω y, |wt y * inner ℝ (c ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 :=
    hbI c (fun ω y => by linarith [(hab ω y).2.2])
  have hCU : ∀ ω y, |wt y * inner ℝ (u ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 := hbI u hun
  have hmAB : ∀ y, Measurable fun ω => wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2 := fun y => (hmA y).add (hmB y)
  have hCAB : ∀ ω y, |wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 + Cw * (6 * 2) ^ 2 :=
    fun ω y => (abs_add_le _ _).trans (add_le_add (hCA ω y) (hCB ω y))
  have hmABC : ∀ y, Measurable fun ω => (wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2 :=
    fun y => (hmAB y).add (hmC y)
  have hCABC : ∀ ω y, |(wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2| ≤
      (Cw * (6 * 2) ^ 2 + Cw * (6 * 2) ^ 2) + Cw * (6 * 2) ^ 2 := fun ω y =>
    (abs_add_le _ _).trans (add_le_add (hCAB ω y) (hCC ω y))
  have e1 : ∫ ω, ∫ y, (wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2) ∂(K ω) ∂μ =
      (∫ ω, ∫ y, wt y * inner ℝ (a ω y) (d ω) ^ 2 ∂(K ω) ∂μ) +
        ∫ ω, ∫ y, wt y * inner ℝ (b ω y) (d ω) ^ 2 ∂(K ω) ∂μ :=
    nested_add K hmA hCA hmB hCB
  have e2 : ∫ ω, ∫ y, ((wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2)
      ∂(K ω) ∂μ =
      (∫ ω, ∫ y, (wt y * inner ℝ (a ω y) (d ω) ^ 2 +
        wt y * inner ℝ (b ω y) (d ω) ^ 2) ∂(K ω) ∂μ) +
        ∫ ω, ∫ y, wt y * inner ℝ (c ω y) (d ω) ^ 2 ∂(K ω) ∂μ :=
    nested_add K hmAB hCAB hmC hCC
  have e3 : ∫ ω, ∫ y, 3 * ((wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2)
      ∂(K ω) ∂μ =
      3 * ∫ ω, ∫ y, ((wt y * inner ℝ (a ω y) (d ω) ^ 2 +
        wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2)
        ∂(K ω) ∂μ := nested_const_mul K 3 _
  have hle : ∫ ω, ∫ y, wt y * inner ℝ (u ω y) (d ω) ^ 2 ∂(K ω) ∂μ ≤
      ∫ ω, ∫ y, 3 * ((wt y * inner ℝ (a ω y) (d ω) ^ 2 +
        wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2)
        ∂(K ω) ∂μ := nested_mono (μ := μ) K (hmI u hmu) hCU
      (fun y => measurable_const.mul (hmABC y))
      (C₂ := 3 * ((Cw * (6 * 2) ^ 2 + Cw * (6 * 2) ^ 2) + Cw * (6 * 2) ^ 2))
      (fun ω y => by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
        exact mul_le_mul_of_nonneg_left (hCABC ω y) (by norm_num)) hpt
  rw [e3, e2, e1] at hle
  linarith [hle]

private theorem pay_split {f : Fixed} (b : Band f) {Z : Type} [MeasurableSpace Z]
    {a : ℕ} (s : Shift b Z a) (hN : 2 ≤ b.D.N) (ht : 0 < b.D.ρ)
    (z : Z) (K : Weight b.D s.l) [IsMarkovKernel K] (j : Bool) :
    payDir s z K (fun _ y => unitSpin b.D (y.2 j)) ≤
      3 * (payDir s z K (along s z) + payDir s z K (drift s z) + payDir s z K (rest s z j)) := by
  have hxm : ∀ q : Level, Measurable (SKSharp.Path.x b.D q) :=
    fun q => SKSharp.Path.xMeas hN ht q
  have hu : ∀ (ω : SKSharp.Path.Point b.D) (y : Record b.D s.l),
      unitSpin b.D (y.2 j) = along s z ω y + drift s z ω y + rest s z j ω y := by
    intro ω y
    simp only [along, drift, rest]
    abel
  have hab : ∀ (ω : SKSharp.Path.Point b.D) (y : Record b.D s.l),
      ‖along s z ω y‖ ≤ 2 ∧ ‖drift s z ω y‖ ≤ 2 ∧ ‖rest s z j ω y‖ ≤ 2 := by
    intro ω y
    have h1 := SKSharp.Path.meanNorm b.D (s.t z) ω
    have h2 := SKSharp.Path.meanNorm b.D (s.o z) ω
    have h3 := SKSharp.Path.unitSpin_norm b.D (y.2 j)
    refine ⟨?_, ?_, ?_⟩
    · show ‖SKSharp.Path.x b.D (s.t z) ω‖ ≤ 2
      linarith
    · show ‖SKSharp.Path.x b.D (s.o z) ω - SKSharp.Path.x b.D (s.t z) ω‖ ≤ 2
      exact (norm_sub_le _ _).trans (by linarith)
    · show ‖unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (s.o z) ω‖ ≤ 2
      exact (norm_sub_le _ _).trans (by linarith)
  have hdn : ∀ ω : SKSharp.Path.Point b.D, ‖dx s z ω‖ ≤ 2 := fun ω => by
    have h1 := SKSharp.Path.meanNorm b.D (s.p' z) ω
    have h2 := SKSharp.Path.meanNorm b.D (s.p z) ω
    exact (norm_sub_le _ _).trans (by linarith)
  unfold payDir
  exact split_bound K (fun y => Word b (s.τ z) y)
    (fun y => by
      have hW : 0 ≤ b.W := by
        unfold Band.W SKSharp.UpperFlank.width
        have hr : 0 ≤ b.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hA : 0 ≤ b.A := by
          have hρ := b.ht.1.le
          have hHS : 0 < hardStart b.D.N := by
            unfold hardStart endpointWidth
            exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr b.D.positiveSize) _) 2
          unfold Band.A
          exact div_nonneg hρ hHS.le
        exact mul_nonneg hr (Real.rpow_nonneg hA _)
      unfold Word
      exact Finset.prod_nonneg fun i _ =>
        add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW))
    (fun _ y => unitSpin b.D (y.2 j)) (along s z) (drift s z) (rest s z j) (dx s z)
    hu (fun y => hxm (s.t z)) (fun y => (hxm (s.o z)).sub (hxm (s.t z)))
    (fun y => measurable_const.sub (hxm (s.o z))) ((hxm (s.p' z)).sub (hxm (s.p z)))
    hab hdn

private theorem band_sign_facts {f : Fixed} (b : Band f) :
    2 ≤ b.D.N ∧ 0 < b.D.ρ ∧ 0 < b.A ∧ 0 ≤ b.v ∧
      0 ≤ b.M ∧ 0 ≤ b.r ∧ 0 ≤ b.W ∧ 0 ≤ b.F := by
  obtain ⟨hρ0, hρ1⟩ := b.ht
  have hN : 2 ≤ b.D.N := by
    have h1 : b.D.N = b.row + 1 := b.hN
    have h2 := b.hr
    omega
  have hNpos : (0:ℝ) < (b.D.N : ℝ) := by exact_mod_cast (by omega : 0 < b.D.N)
  have hEW : 0 < endpointWidth b.D.N := Real.rpow_pos_of_pos hNpos _
  have hhard : 0 < hardStart b.D.N := by
    unfold hardStart
    exact pow_pos hEW 2
  have hA : 0 < b.A := div_pos hρ0 hhard
  have hr : 0 ≤ b.r := by
    unfold Band.r radius
    exact Real.rpow_nonneg hNpos.le _
  have hv : 0 ≤ b.v := by
    have h0 : 0 ≤ (b.D.ρ / hardStart b.D.N) ^ (-(501/500:ℝ)) :=
      Real.rpow_nonneg (div_nonneg hρ0.le hhard.le) _
    exact h0.trans b.floor
  have hM : 0 ≤ b.M := by
    unfold Band.M clockMass fieldSpeed
    exact mul_nonneg hNpos.le (mul_nonneg (sq_nonneg _) hρ0.le)
  have hW : 0 ≤ b.W := by
    unfold Band.W SKSharp.UpperFlank.width
    exact mul_nonneg hr (Real.rpow_nonneg hA.le _)
  have hF : 0 ≤ b.F := by
    unfold Band.F SKSharp.UpperFlank.fineDensity
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA.le _))
      (Real.sqrt_nonneg _)
  exact ⟨hN, hρ0, hA, hv, hM, hr, hW, hF⟩

private theorem upper_shift_bounds {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (m : ℕ) :
    r * A ^ (89/100:ℝ) ≤ SKSharp.UpperFlank.upperShift r A m ∧
      r ≤ SKSharp.UpperFlank.upperShift r A m := by
  have hA0 : 0 < A := by linarith
  have h1 : A ^ (89/100:ℝ) ≤ A ^ SKSharp.UpperFlank.upperShiftExponent := by
    calc A ^ (89/100:ℝ) ≤ A ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A ^ 1 := by rw [Real.rpow_one, pow_one]
      _ ≤ A ^ SKSharp.UpperFlank.upperShiftExponent :=
          pow_le_pow_right₀ hA (by unfold SKSharp.UpperFlank.upperShiftExponent; norm_num)
  have h2 : 1 ≤ A ^ SKSharp.UpperFlank.upperShiftExponent := one_le_pow₀ hA
  have h3 : (1:ℝ) ≤ (2:ℝ) ^ (32 * (m + 1) ^ 2) := one_le_pow₀ (by norm_num)
  have hE : 0 ≤ A ^ SKSharp.UpperFlank.upperShiftExponent :=
    pow_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hA)
      SKSharp.UpperFlank.upperShiftExponent
  unfold SKSharp.UpperFlank.upperShift
  constructor
  · calc r * A ^ (89/100:ℝ) ≤ r * A ^ SKSharp.UpperFlank.upperShiftExponent :=
          mul_le_mul_of_nonneg_left h1 hr.le
      _ = r * A ^ SKSharp.UpperFlank.upperShiftExponent * 1 := (mul_one _).symm
      _ ≤ r * A ^ SKSharp.UpperFlank.upperShiftExponent * (2:ℝ) ^ (32 * (m + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hr.le hE)
  · calc r = r * 1 * 1 := by ring
      _ ≤ r * A ^ SKSharp.UpperFlank.upperShiftExponent * (2:ℝ) ^ (32 * (m + 1) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hr.le) h3 zero_le_one
            (mul_nonneg hr.le hE)

private theorem fine_bounds {A v : ℝ} (hA : 1 ≤ A) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 < 4 * A ^ (51/50:ℝ) * Real.sqrt v ∧
      4 * A ^ (51/50:ℝ) * Real.sqrt v ≤ 4 * A ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hsq : Real.sqrt v ≤ 1 := by
    have := Real.sqrt_le_sqrt hv1
    rwa [Real.sqrt_one] at this
  have hsqpos : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
  have hpow : A ^ (51/50:ℝ) ≤ A ^ 2 := by
    calc A ^ (51/50:ℝ) ≤ A ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A ^ 2 := Real.rpow_two A
  have hpowpos : 0 < A ^ (51/50:ℝ) := Real.rpow_pos_of_pos hA0 _
  refine ⟨mul_pos (mul_pos (by norm_num) hpowpos) hsqpos, ?_⟩
  calc 4 * A ^ (51/50:ℝ) * Real.sqrt v ≤ 4 * A ^ (51/50:ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hpowpos.le)
    _ = 4 * A ^ (51/50:ℝ) := mul_one _
    _ ≤ 4 * A ^ 2 := by linarith

private theorem rpow_pow_aux {A : ℝ} (hA : 0 < A) (t : ℝ) (n : ℕ) :
    (A ^ t) ^ n = A ^ (t * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]

private theorem radius_five {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * ((N : ℝ) ^ (-(1/5:ℝ))) ^ 5 = 1 := by
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  have h5 : (-(1/5:ℝ)) * ((5:ℕ):ℝ) = -1 := by norm_num
  rw [rpow_pow_aux hNp, h5, Real.rpow_neg_one, mul_inv_cancel₀ hN0]

private theorem MhW_ge_one {N : ℕ} (hN : 0 < N) {β ρ h W : ℝ} (hβ : 1 ≤ β ^ 2)
    (hρ : ((N : ℝ) ^ (-(1/5:ℝ))) ^ 2 ≤ ρ) (hρ0 : 0 ≤ ρ)
    (hh : (N : ℝ) ^ (-(1/5:ℝ)) ≤ h) (hW : (N : ℝ) ^ (-(1/5:ℝ)) ≤ W)
    (hr0 : 0 ≤ (N : ℝ) ^ (-(1/5:ℝ))) : 1 ≤ (N : ℝ) * (β ^ 2 * ρ) * h * W ^ 2 := by
  have h5 := radius_five hN
  set r := (N : ℝ) ^ (-(1/5:ℝ)) with hr_def
  have hβρ : ρ ≤ β ^ 2 * ρ := le_mul_of_one_le_left hρ0 hβ
  have hβρ0 : 0 ≤ β ^ 2 * ρ := le_trans hρ0 hβρ
  have a1 : r ^ 2 * r ≤ (β ^ 2 * ρ) * h :=
    mul_le_mul (hρ.trans hβρ) hh hr0 hβρ0
  have a2 : r ^ 2 * r * r ^ 2 ≤ (β ^ 2 * ρ) * h * W ^ 2 :=
    mul_le_mul a1 (pow_le_pow_left₀ hr0 hW 2) (sq_nonneg r)
      (mul_nonneg hβρ0 (le_trans hr0 hh))
  have hNn : (0:ℝ) ≤ N := Nat.cast_nonneg N
  calc (1:ℝ) = (N:ℝ) * r ^ 5 := h5.symm
    _ = (N:ℝ) * (r ^ 2 * r * r ^ 2) := by ring
    _ ≤ (N:ℝ) * ((β ^ 2 * ρ) * h * W ^ 2) := mul_le_mul_of_nonneg_left a2 hNn
    _ = (N:ℝ) * (β ^ 2 * ρ) * h * W ^ 2 := by ring

private theorem drift_bound {F W h M v A y t : ℝ} (hF0 : 0 ≤ F)
    (hFA : F ≤ 4 * A ^ 2) (hW0 : 0 ≤ W) (hM : 0 < M) (hv : 0 < v)
    (hh : 0 < h) (hWh : W ≤ h) (hA : 0 ≤ A) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hv3 : 1 ≤ A ^ 3 * v ^ 2) :
    0 ≤ F * (W + 16 * A ^ 52 * y ^ 6 * t * h) / (M * v ^ 2 * h) ∧
      F * (W + 16 * A ^ 52 * y ^ 6 * t * h) / (M * v ^ 2 * h) ≤
        (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) / M := by
  have hX0 : 0 ≤ 16 * A ^ 52 * y ^ 6 * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hA _))
      (pow_nonneg hy _)) ht
  have hD : 0 < M * v ^ 2 * h := mul_pos (mul_pos hM (pow_pos hv 2)) hh
  have hNum : 0 ≤ F * (W + 16 * A ^ 52 * y ^ 6 * t * h) :=
    mul_nonneg hF0 (add_nonneg hW0 (mul_nonneg hX0 hh.le))
  refine ⟨div_nonneg hNum hD.le, ?_⟩
  have k1 : F * W ≤ 4 * A ^ 5 * v ^ 2 * h := by
    have hA2 : A ^ 2 ≤ A ^ 5 * v ^ 2 := by
      calc A ^ 2 = A ^ 2 * 1 := (mul_one _).symm
        _ ≤ A ^ 2 * (A ^ 3 * v ^ 2) := mul_le_mul_of_nonneg_left hv3 (sq_nonneg _)
        _ = A ^ 5 * v ^ 2 := by ring
    calc F * W ≤ F * h := mul_le_mul_of_nonneg_left hWh hF0
      _ ≤ (4 * A ^ 2) * h := mul_le_mul_of_nonneg_right hFA hh.le
      _ ≤ (4 * (A ^ 5 * v ^ 2)) * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by norm_num)) hh.le
      _ = 4 * A ^ 5 * v ^ 2 * h := by ring
  have k2 : (16 * A ^ 52 * y ^ 6 * t) * (F * h) ≤
      4 * (16 * A ^ 52 * y ^ 6 * t) * A ^ 5 * v ^ 2 * h := by
    have hA2 : A ^ 2 ≤ A ^ 5 * v ^ 2 := by
      calc A ^ 2 = A ^ 2 * 1 := (mul_one _).symm
        _ ≤ A ^ 2 * (A ^ 3 * v ^ 2) := mul_le_mul_of_nonneg_left hv3 (sq_nonneg _)
        _ = A ^ 5 * v ^ 2 := by ring
    have hFh : F * h ≤ 4 * A ^ 5 * v ^ 2 * h := by
      calc F * h ≤ (4 * A ^ 2) * h := mul_le_mul_of_nonneg_right hFA hh.le
        _ ≤ (4 * (A ^ 5 * v ^ 2)) * h :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by norm_num)) hh.le
        _ = 4 * A ^ 5 * v ^ 2 * h := by ring
    calc (16 * A ^ 52 * y ^ 6 * t) * (F * h) ≤
          (16 * A ^ 52 * y ^ 6 * t) * (4 * A ^ 5 * v ^ 2 * h) :=
          mul_le_mul_of_nonneg_left hFh hX0
      _ = 4 * (16 * A ^ 52 * y ^ 6 * t) * A ^ 5 * v ^ 2 * h := by ring
  have hs : F * (W + 16 * A ^ 52 * y ^ 6 * t * h) ≤
      (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (v ^ 2 * h) := by
    calc F * (W + 16 * A ^ 52 * y ^ 6 * t * h)
        = F * W + (16 * A ^ 52 * y ^ 6 * t) * (F * h) := by ring
      _ ≤ 4 * A ^ 5 * v ^ 2 * h +
          4 * (16 * A ^ 52 * y ^ 6 * t) * A ^ 5 * v ^ 2 * h := add_le_add k1 k2
      _ = (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (v ^ 2 * h) := by ring
  rw [div_le_div_iff₀ hD hM]
  calc F * (W + 16 * A ^ 52 * y ^ 6 * t * h) * M
      = M * (F * (W + 16 * A ^ 52 * y ^ 6 * t * h)) := by ring
    _ ≤ M * ((4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (v ^ 2 * h)) :=
        mul_le_mul_of_nonneg_left hs hM.le
    _ = (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (M * v ^ 2 * h) := by ring

private theorem cs_bound {F M v h W A C L : ℝ} (hF0 : 0 ≤ F)
    (hFA : F ≤ 4 * A ^ 2) (hM : 0 < M) (hv : 0 < v) (hh : 0 < h)
    (hW : 0 < W) (hA : 1 ≤ A) (hC : 0 ≤ C) (hL0 : 0 ≤ L) (hLA : L ≤ A)
    (hMhW : 1 ≤ M * h * W ^ 2) (hv4 : 1 ≤ A ^ 4 * v ^ 3) :
    F / (M * v ^ 2 * h * W ^ 2) * (C * L / (M * v)) ≤ 4 * C * A ^ 7 / M := by
  have hA0 : 0 < A := by linarith
  have hMhWpos : 0 < M * h * W ^ 2 := lt_of_lt_of_le one_pos hMhW
  have hid : F / (M * v ^ 2 * h * W ^ 2) * (C * L / (M * v)) =
      (F * C * L / M) * (1 / v ^ 3) * (1 / (M * h * W ^ 2)) := by field_simp
  have hY0 : 0 ≤ 1 / (M * h * W ^ 2) := one_div_nonneg.2 hMhWpos.le
  have hY1 : 1 / (M * h * W ^ 2) ≤ 1 := (div_le_one hMhWpos).2 hMhW
  have hFCL : F * C * L ≤ 4 * C * A ^ 3 := by
    calc F * C * L ≤ (4 * A ^ 2) * C * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right hFA hC) hLA hL0
            (mul_nonneg (by positivity) hC)
      _ = 4 * C * A ^ 3 := by ring
  have hX0 : 0 ≤ (F * C * L / M) * (1 / v ^ 3) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hF0 hC) hL0) hM.le)
      (one_div_nonneg.2 (pow_pos hv 3).le)
  have hX1 : (F * C * L / M) * (1 / v ^ 3) ≤ 4 * C * A ^ 7 / M := by
    have hq : F * C * L / M ≤ 4 * C * A ^ 3 / M := div_le_div_of_nonneg_right hFCL hM.le
    have hr : 1 / v ^ 3 ≤ A ^ 4 := by
      rw [div_le_iff₀ (pow_pos hv 3)]
      linarith
    have hnn : 0 ≤ 4 * C * A ^ 3 / M :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (pow_nonneg hA0.le 3)) hM.le
    calc (F * C * L / M) * (1 / v ^ 3) ≤ (4 * C * A ^ 3 / M) * A ^ 4 :=
          mul_le_mul hq hr (one_div_nonneg.2 (pow_pos hv 3).le) hnn
      _ = 4 * C * A ^ 7 / M := by ring
  rw [hid]
  calc (F * C * L / M) * (1 / v ^ 3) * (1 / (M * h * W ^ 2))
      ≤ (F * C * L / M) * (1 / v ^ 3) := mul_le_of_le_one_right hX0 hY1
    _ ≤ 4 * C * A ^ 7 / M := hX1

private theorem final_ineq {x A M C t y : ℝ} {j k c : ℕ} (hx : 2 ≤ x)
    (hA : 1 ≤ A) (hM : 0 < M) (hC : 0 ≤ C) (hy : 1 ≤ y)
    (ht : 0 ≤ t) (htx : t ≤ x) (hc : 4 + 4 * C ≤ (c:ℝ)) :
    x ^ j * (x ^ k * A ^ 14 / M + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) / M +
      4 * C * A ^ 7 / M) ≤ x ^ (j + k + c + 9) * y ^ 200 * A ^ 100 / M := by
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hA100 : 0 ≤ A ^ 100 := pow_nonneg hA0.le 100
  have hyy : 1 ≤ y ^ 200 := one_le_pow₀ hy
  have hy6 : y ^ 6 ≤ y ^ 200 := pow_le_pow_right₀ hy (by norm_num)
  have hxk0 : 0 ≤ x ^ k := pow_nonneg hx0.le k
  have hy6t : 0 ≤ y ^ 6 * t := mul_nonneg (pow_nonneg hy0 6) ht
  have hnum : x ^ k * A ^ 14 + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) +
      4 * C * A ^ 7 ≤ A ^ 100 * (x ^ k + 4 + 4 * C + 64 * y ^ 6 * t) := by
    have h14 : A ^ 14 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have h5 : A ^ 5 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have h57 : A ^ 57 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have h7 : A ^ 7 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have e1 : x ^ k * A ^ 14 ≤ x ^ k * A ^ 100 := mul_le_mul_of_nonneg_left h14 hxk0
    have e2 : 4 * A ^ 5 ≤ 4 * A ^ 100 := mul_le_mul_of_nonneg_left h5 (by norm_num)
    have e3 : 64 * A ^ 57 * y ^ 6 * t ≤ 64 * A ^ 100 * y ^ 6 * t := by
      calc 64 * A ^ 57 * y ^ 6 * t = (64 * (y ^ 6 * t)) * A ^ 57 := by ring
        _ ≤ (64 * (y ^ 6 * t)) * A ^ 100 :=
            mul_le_mul_of_nonneg_left h57 (mul_nonneg (by norm_num) hy6t)
        _ = 64 * A ^ 100 * y ^ 6 * t := by ring
    have e4 : 4 * C * A ^ 7 ≤ 4 * C * A ^ 100 :=
      mul_le_mul_of_nonneg_left h7 (by linarith)
    nlinarith [e1, e2, e3, e4]
  have hxk : x ^ k ≤ x ^ (k + c + 7) := pow_le_pow_right₀ (by linarith) (by omega)
  have hxc' : x ^ c ≤ x ^ (k + c + 7) := pow_le_pow_right₀ (by linarith) (by omega)
  have hx7 : x ^ 7 ≤ x ^ (k + c + 7) := pow_le_pow_right₀ (by linarith) (by omega)
  have hcx : (c:ℝ) ≤ x ^ c := by
    have h1 : (c:ℝ) < (2:ℝ) ^ c := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2:ℝ) ^ c ≤ x ^ c := pow_le_pow_left₀ (by norm_num) hx c
    linarith
  have hx6 : (64:ℝ) ≤ x ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 6
    norm_num at this
    linarith
  have h64x : 64 * x ≤ x ^ 7 := by
    calc 64 * x ≤ x ^ 6 * x := mul_le_mul_of_nonneg_right hx6 hx0.le
      _ = x ^ 7 := by ring
  have hZ1 : x ^ (k + c + 7) ≤ x ^ (k + c + 7) * y ^ 200 :=
    le_mul_of_one_le_right (pow_nonneg hx0.le _) hyy
  have hyt : y ^ 6 * t ≤ y ^ 200 * x := by
    calc y ^ 6 * t ≤ y ^ 6 * x := mul_le_mul_of_nonneg_left htx (pow_nonneg hy0 6)
      _ ≤ y ^ 200 * x := mul_le_mul_of_nonneg_right hy6 hx0.le
  have h64y : 64 * y ^ 6 * t ≤ x ^ (k + c + 7) * y ^ 200 := by
    calc 64 * y ^ 6 * t = 64 * (y ^ 6 * t) := by ring
      _ ≤ 64 * (y ^ 200 * x) := mul_le_mul_of_nonneg_left hyt (by norm_num)
      _ = (64 * x) * y ^ 200 := by ring
      _ ≤ x ^ 7 * y ^ 200 := mul_le_mul_of_nonneg_right h64x (pow_nonneg hy0 200)
      _ ≤ x ^ (k + c + 7) * y ^ 200 :=
          mul_le_mul_of_nonneg_right hx7 (pow_nonneg hy0 200)
  have hS : x ^ k + 4 + 4 * C + 64 * y ^ 6 * t ≤
      3 * (x ^ (k + c + 7) * y ^ 200) := by linarith
  have hx2 : (3:ℝ) ≤ x ^ 2 := by nlinarith
  have hW0' : 0 ≤ x ^ j * (x ^ (k + c + 7) * y ^ 200) :=
    mul_nonneg (pow_nonneg hx0.le _) (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg hy0 200))
  have hL : x ^ j * (x ^ k * A ^ 14 / M +
      (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) / M + 4 * C * A ^ 7 / M) =
      x ^ j * (x ^ k * A ^ 14 + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) +
        4 * C * A ^ 7) / M := by ring
  rw [hL]
  apply div_le_div_of_nonneg_right _ hM.le
  calc x ^ j * (x ^ k * A ^ 14 + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) +
      4 * C * A ^ 7) ≤ x ^ j * (A ^ 100 * (x ^ k + 4 + 4 * C + 64 * y ^ 6 * t)) :=
        mul_le_mul_of_nonneg_left hnum (pow_nonneg hx0.le j)
    _ = A ^ 100 * (x ^ j * (x ^ k + 4 + 4 * C + 64 * y ^ 6 * t)) := by ring
    _ ≤ A ^ 100 * (x ^ j * (3 * (x ^ (k + c + 7) * y ^ 200))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (pow_nonneg hx0.le j)) hA100
    _ = A ^ 100 * (3 * (x ^ j * (x ^ (k + c + 7) * y ^ 200))) := by ring
    _ ≤ A ^ 100 * (x ^ 2 * (x ^ j * (x ^ (k + c + 7) * y ^ 200))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx2 hW0') hA100
    _ = x ^ (j + k + c + 9) * y ^ 200 * A ^ 100 := by ring

private theorem one_le_cube_sq {A v : ℝ} (hA : 1 ≤ A)
    (hv : A ^ (-(501/500:ℝ)) ≤ v) : 1 ≤ A ^ 3 * v ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hp : 0 < A ^ (-(501/500:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have h2 : (A ^ (-(501/500:ℝ))) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hp.le hv 2
  have h3 : A ^ 3 * (A ^ (-(501/500:ℝ))) ^ 2 = A ^ (249/250:ℝ) := by
    rw [rpow_pow_aux hA0, ← Real.rpow_natCast A 3, ← Real.rpow_add hA0]
    congr 1
    norm_num
  calc (1:ℝ) ≤ A ^ (249/250:ℝ) := Real.one_le_rpow hA (by norm_num)
    _ = A ^ 3 * (A ^ (-(501/500:ℝ))) ^ 2 := h3.symm
    _ ≤ A ^ 3 * v ^ 2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hA0.le 3)

private theorem one_le_four_quartic {A v : ℝ} (hA : 1 ≤ A)
    (hv : A ^ (-(501/500:ℝ)) ≤ v) : 1 ≤ A ^ 4 * v ^ 3 := by
  have hA0 : 0 < A := by linarith
  have hp : 0 < A ^ (-(501/500:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have h2 : (A ^ (-(501/500:ℝ))) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hp.le hv 3
  have h3 : A ^ 4 * (A ^ (-(501/500:ℝ))) ^ 3 = A ^ (497/500:ℝ) := by
    rw [rpow_pow_aux hA0, ← Real.rpow_natCast A 4, ← Real.rpow_add hA0]
    congr 1
    norm_num
  calc (1:ℝ) ≤ A ^ (497/500:ℝ) := Real.one_le_rpow hA (by norm_num)
    _ = A ^ 4 * (A ^ (-(501/500:ℝ))) ^ 3 := h3.symm
    _ ≤ A ^ 4 * v ^ 3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hA0.le 4)

private theorem band_A_one {f : Fixed} (b : Band f) : 1 ≤ b.A := by
  have hpos : 0 < hardStart b.D.N := by
    have hN : 0 < b.D.N := b.D.positiveSize
    unfold hardStart endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _) 2
  show 1 ≤ b.D.ρ / hardStart b.D.N
  rw [le_div_iff₀ hpos, one_mul]
  have hρ : b.D.ρ = b.ρ := b.node.2.2.1
  have hN : b.D.N = b.n := b.node.1
  rw [hρ, hN]
  exact b.hρ

private theorem band_r_pos {f : Fixed} (b : Band f) : 0 < b.r :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr b.D.positiveSize) _

private theorem band_M_eq {f : Fixed} (b : Band f) :
    b.M = (b.D.N:ℝ) * (b.D.β ^ 2 * b.D.ρ) := rfl

private theorem band_MhW {f : Fixed} (b : Band f) {Z : Type} [MeasurableSpace Z]
    {a : ℕ} (s : Shift b Z a) : 1 ≤ b.M * s.h * b.W ^ 2 := by
  have hN : 0 < b.D.N := b.D.positiveSize
  have hA1 := band_A_one b
  have hr0 : 0 < b.r := band_r_pos b
  have hβ : 1 ≤ b.D.β ^ 2 := by
    have hβ' : b.D.β = f.β := b.node.2.1
    rw [hβ']
    nlinarith [f.β₁]
  have hρ : ((b.D.N:ℝ) ^ (-(1/5:ℝ))) ^ 2 ≤ b.D.ρ := by
    have hN' : b.D.N = b.n := b.node.1
    have hρ' : b.D.ρ = b.ρ := b.node.2.2.1
    rw [hN', hρ']
    exact b.hρ
  have hρ0 : 0 ≤ b.D.ρ := le_trans (sq_nonneg _) hρ
  have hh : (b.D.N:ℝ) ^ (-(1/5:ℝ)) ≤ s.h :=
    (upper_shift_bounds hr0 hA1 s.m).2
  have hW : (b.D.N:ℝ) ^ (-(1/5:ℝ)) ≤ b.W :=
    le_mul_of_one_le_right hr0.le (Real.one_le_rpow hA1 (by norm_num))
  rw [band_M_eq b]
  exact MhW_ge_one hN hβ hρ hρ0 hh hW (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem span_eq {f : Fixed} (b : Band f) {Z : Type} [MeasurableSpace Z]
    {a : ℕ} (s : Shift b Z a) :
    s.spanMax = 16 * b.A ^ 52 * ((s.j:ℝ)+1)^6 * 2^s.m * s.h := by
  show SKSharp.UpperFlank.upperTotalSpan b.r b.A s.j s.m =
    16 * b.A ^ 52 * ((s.j:ℝ)+1)^6 * 2^s.m * SKSharp.UpperFlank.upperShift b.r b.A s.m
  unfold SKSharp.UpperFlank.upperTotalSpan SKSharp.UpperFlank.upperGrowth
    SKSharp.UpperFlank.upperRankShift
  ring

private theorem thermal_transfer {Z L : Type} [MeasurableSpace Z] [MeasurableSpace L]
    (χ : Measure Z) (o : Z → L) (Ψ : L → ℝ) (c0 : ℝ) (ho : Measurable o)
    (hT : Integrable Ψ (χ.map o) ∧ SKSharp.UpperFlank.listAbs (χ.map o) Ψ ≤ c0) :
    Integrable (fun z => Ψ (o z)) χ ∧ ∫ z, Ψ (o z) ∂χ ≤ c0 := by
  obtain ⟨hi, hl⟩ := hT
  have hi' : Integrable (fun z => Ψ (o z)) χ :=
    (integrable_map_measure hi.aestronglyMeasurable ho.aemeasurable).1 hi
  refine ⟨hi', ?_⟩
  have hab : Integrable (fun q => |Ψ q|) (χ.map o) := hi.abs
  have hlist : ∫ z, |Ψ (o z)| ∂χ = SKSharp.UpperFlank.listAbs (χ.map o) Ψ := by
    unfold SKSharp.UpperFlank.listAbs
    rw [integral_map ho.aemeasurable hab.aestronglyMeasurable]
  calc ∫ z, Ψ (o z) ∂χ ≤ ∫ z, |Ψ (o z)| ∂χ := integral_mono hi' hi'.abs fun z => le_abs_self _
    _ = SKSharp.UpperFlank.listAbs (χ.map o) Ψ := hlist
    _ ≤ c0 := hl

private theorem energy_nonneg {f : Fixed} {Z : Type} [MeasurableSpace Z]
    {a : ℕ} (b : Band f) (s : Shift b Z a) (z : Z) (p : Level) :
    0 ≤ energy s z p := by
  obtain ⟨hN, hρ, -⟩ := band_sign_facts b
  have hψ : ∀ ω : SKSharp.Path.Point b.D, 0 ≤ psi s z ω := by
    intro ω
    unfold psi
    exact add_nonneg zero_le_one
      (Finset.sum_nonneg fun i _ => SKSharp.Path.sidePair_nonneg _ _ _ _ _)
  unfold SKSharp.Twig.energy
  refine integral_nonneg_of_ae ?_
  filter_upwards [(SKSharp.Energy.covarianceForm_longitudinal b.D hN hρ p).2.1] with ω hω
  exact mul_nonneg (hψ ω) (add_nonneg hω (SKSharp.Energy.V_nonneg b.D p ω))

private theorem rate_mono {k M m : ℕ} (h : k ≤ M) : rate k m ≤ rate M m := by
  unfold rate
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem rate_nonneg (k m : ℕ) : 0 ≤ rate k m := by
  unfold rate
  positivity

private theorem rate_one_le (k m : ℕ) : 1 ≤ rate k m := by
  unfold rate
  exact one_le_pow₀ (by norm_num)

private theorem rate_eq_pow (k m : ℕ) :
    rate k m = ((2:ℝ)^((m+1)^2))^k := by
  unfold rate
  rw [← pow_mul, Nat.mul_comm]

private theorem pay_arith (Pf Pa Pd Pr Pres cen Et Eo Ep dB rB rk rj ri R Q : ℝ)
    (h1 : Pf ≤ 3 * (Pa + Pd + Pr)) (hA : Pa ≤ rk * Et) (hD : Pd ≤ rj * dB)
    (hR : Pr ≤ ri * cen + Pres) (hcen : cen ≤ Eo + Ep)
    (hPres : Pres ≤ 17280 * rB) (hri : 0 ≤ ri) (hrk : rk ≤ R)
    (hrj : rj ≤ R) (hri' : ri ≤ R) (hR1 : 1 ≤ R)
    (hEt : 0 ≤ Et) (hEo : 0 ≤ Eo) (hEp : 0 ≤ Ep)
    (hdB : 0 ≤ dB) (hrB : 0 ≤ rB)
    (hQ : Q = Et + Eo + Ep + dB + rB) :
    Pf ≤ 3 * (R * (17280 * Q)) := by
  subst hQ
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have e1 : rk * Et ≤ R * Et := mul_le_mul_of_nonneg_right hrk hEt
  have e2 : rj * dB ≤ R * dB := mul_le_mul_of_nonneg_right hrj hdB
  have e3 : ri * cen ≤ R * (Eo + Ep) :=
    (mul_le_mul_of_nonneg_left hcen hri).trans
      (mul_le_mul_of_nonneg_right hri' (by linarith))
  have e4 : Pres ≤ R * (17280 * rB) :=
    hPres.trans (le_mul_of_one_le_left (by linarith) hR1)
  have hXY : Et + dB + (Eo + Ep) + 17280 * rB ≤
      17280 * (Et + Eo + Ep + dB + rB) := by linarith
  have hRXY := mul_le_mul_of_nonneg_left hXY hR0
  have eq : R * (Et + dB + (Eo + Ep) + 17280 * rB) =
      R * Et + R * dB + R * (Eo + Ep) + R * (17280 * rB) := by ring
  linarith

private theorem two_pow_le_x (m : ℕ) :
    (2:ℝ)^m ≤ (2:ℝ)^((m+1)^2) := by
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

private theorem thermal_nonneg {D : Trial} (q : Level) :
    0 ≤ physicalThermalSquare D q := by
  unfold physicalThermalSquare
  exact integral_nonneg fun _ => sq_nonneg _

private theorem upper_shift_nonneg' (r A : ℝ) (m : ℕ)
    (hr : 0 ≤ r) (hA : 0 ≤ A) : 0 ≤ SKSharp.UpperFlank.upperShift r A m := by
  unfold SKSharp.UpperFlank.upperShift SKSharp.UpperFlank.upperShiftExponent
  exact mul_nonneg (mul_nonneg hr (pow_nonneg hA _)) (by positivity)

private theorem drift_nonneg {f : Fixed} {Z : Type} [MeasurableSpace Z]
    {a : ℕ} (b : Band f) (s : Shift b Z a) : 0 ≤ driftBase s := by
  obtain ⟨-, -, hA, -, hM, hr, hW, hF⟩ := band_sign_facts b
  have hh : 0 ≤ s.h := upper_shift_nonneg' b.r b.A s.m hr hA.le
  have hs : 0 ≤ s.spanMax := by
    unfold Shift.spanMax SKSharp.UpperFlank.upperTotalSpan
      SKSharp.UpperFlank.upperRankShift SKSharp.UpperFlank.upperGrowth
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)) ?_
    · exact mul_nonneg (pow_nonneg hA.le _) (by positivity)
    · exact mul_nonneg hA.le (upper_shift_nonneg' b.r b.A s.m hr hA.le)
  unfold driftBase
  exact div_nonneg (mul_nonneg hF (add_nonneg hW hs))
    (mul_nonneg (mul_nonneg hM (sq_nonneg _)) hh)

private theorem core_directions {f : Fixed} (C : ℝ) (i j l o : ℕ)
    (c : ℕ) (hc : 4 + 4 * C ≤ (c:ℝ)) (hC : 1 ≤ C)
    (b : Band f) {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (s : Shift b Z a) (hT : Therm b C) (hReady : Ready s)
    (hEnergy : EnergyCost s i) (hAxial : Axial s j) (hDrift : Drift s l)
    (hRemove : Remove s o) (hTrace : Trace s) (hResidual : Residual s) :
    Directions s (max j (max l o) + 16 + i + c + 9) := by
  let R := max j (max l o)
  let k := R + 16 + i + c + 9
  have hjR : j ≤ R := Nat.le_max_left j (max l o)
  have hlR : l ≤ R := le_trans (Nat.le_max_left l o) (Nat.le_max_right j (max l o))
  have hoR : o ≤ R := le_trans (Nat.le_max_right l o) (Nat.le_max_right j (max l o))
  have hA1 : 1 ≤ b.A := band_A_one b
  have hA0 : 0 < b.A := by linarith
  have hvfl : b.A ^ (-(501/500:ℝ)) ≤ b.v := b.floor
  have hv0 : 0 < b.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hvfl
  have hv1 : b.v ≤ 1 := b.cap
  have hr0 : 0 < b.r := band_r_pos b
  have hM0 : 0 < b.M := by
    rw [band_M_eq b]
    exact mul_pos (Nat.cast_pos.mpr b.D.positiveSize)
      (mul_pos (sq_pos_of_pos b.D.positiveBeta) (band_sign_facts b).2.1)
  have hF0 : 0 ≤ b.F := (band_sign_facts b).2.2.2.2.2.2.2
  have hFpos : 0 < b.F := (fine_bounds hA1 hv0 hv1).1
  have hFA : b.F ≤ 4 * b.A ^ 2 := (fine_bounds hA1 hv0 hv1).2
  have hWh : b.W ≤ s.h := (upper_shift_bounds hr0 hA1 s.m).1
  have hh0 : 0 < s.h := lt_of_lt_of_le hr0 (upper_shift_bounds hr0 hA1 s.m).2
  have hW0 : 0 < b.W := by
    unfold Band.W SKSharp.UpperFlank.width
    exact mul_pos hr0 (Real.rpow_pos_of_pos hA0 _)
  have hv3 : 1 ≤ b.A ^ 3 * b.v ^ 2 := one_le_cube_sq hA1 hvfl
  have hv4 : 1 ≤ b.A ^ 4 * b.v ^ 3 := one_le_four_quartic hA1 hvfl
  have hMhW : 1 ≤ b.M * s.h * b.W ^ 2 := band_MhW b s
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 ≤ b.L := by
    change 0 ≤ 1 + Real.log b.A
    exact add_nonneg zero_le_one (Real.log_nonneg hA1)
  have hLA : b.L ≤ b.A := by
    change 1 + Real.log b.A ≤ b.A
    linarith [Real.log_le_sub_one_of_pos hA0]
  have hMnn : 0 ≤ b.M := hM0.le
  have hFnn : 0 ≤ b.F := hF0
  have hWnn : 0 ≤ b.W := hW0.le
  have hA_nn : 0 ≤ b.A := hA0.le
  have hTnn : 0 ≤ (2:ℝ)^s.m := by positivity
  have htx : (2:ℝ)^s.m ≤ (2:ℝ)^((s.m+1)^2) := two_pow_le_x s.m
  have hspan : s.spanMax = 16 * b.A ^ 52 * ((s.j:ℝ)+1)^6 * 2^s.m * s.h :=
    span_eq b s
  have hdB_eq : driftBase s =
      b.F * (b.W + 16 * b.A ^ 52 * ((s.j:ℝ)+1)^6 * 2^s.m * s.h) /
        (b.M * b.v ^ 2 * s.h) := by
    unfold driftBase
    rw [hspan]
  have hyDr : 0 ≤ (s.j:ℝ)+1 := by positivity
  obtain ⟨hdB0, hdB1⟩ := drift_bound (F := b.F) (W := b.W) (h := s.h)
    (M := b.M) (v := b.v) (A := b.A) (y := (s.j:ℝ)+1) (t := (2:ℝ)^s.m)
    hF0 hFA hWnn hM0 hv0 hh0 hWh hA_nn hyDr hTnn hv3
  have hdB_nonneg : 0 ≤ driftBase s := by rw [hdB_eq]; exact hdB0
  have hdB_bound : driftBase s ≤
      (4 * b.A ^ 5 + 64 * b.A ^ 57 * ((s.j:ℝ)+1)^6 * 2^s.m) / b.M := by
    rw [hdB_eq]
    exact hdB1
  let Φ : Z → ℝ := fun z => physicalThermalSquare b.D (s.o z)
  let cs : ℝ := b.F / (b.M * b.v ^ 2 * s.h * b.W ^ 2)
  have hcs0 : 0 ≤ cs := by
    dsimp [cs]
    exact div_nonneg hF0
      (mul_nonneg (mul_nonneg (mul_nonneg hM0.le (sq_nonneg _)) hh0.le) (sq_nonneg _))
  have hrest : ∀ z, restBase s z = cs * Φ z := by
    intro z
    dsimp [restBase, cs, Φ]
    ring
  have hReady' := hReady
  unfold Ready at hReady'
  obtain ⟨hmass, -, -, -, -, hτ, hae⟩ := hReady'
  let hχ : IsFiniteMeasure s.χ := s.finiteχ
  have hoMeas : Measurable s.o := (hτ s.e.slot).1
  have hThermAt := hT (s.χ.map s.o) (hτ s.e.slot).2
  obtain ⟨hΦint, hΦcost⟩ := thermal_transfer s.χ s.o (physicalThermalSquare b.D)
    (C * b.L / (b.M * b.v)) hoMeas hThermAt
  have hPhiMaj : Majorant s.χ Φ (C * b.L / (b.M * b.v)) := by
    refine ⟨Φ, hΦint, hΦcost, .of_forall fun z => ⟨thermal_nonneg _, le_rfl⟩⟩
  have hRestCost : cs * (C * b.L / (b.M * b.v)) ≤ 4 * C * b.A ^ 7 / b.M := by
    dsimp [cs]
    exact cs_bound hF0 hFA hM0 hv0 hh0 hW0 hA1 hC0 hL0 hLA hMhW hv4
  have hDriftMaj : Majorant s.χ (fun _ : Z => driftBase s) (driftBase s) := by
    refine ⟨fun _ => driftBase s, integrable_const _, ?_, .of_forall fun _ =>
      ⟨hdB_nonneg, le_rfl⟩⟩
    simp only [integral_const, smul_eq_mul]
    calc s.χ.real Set.univ * driftBase s ≤ 1 * driftBase s :=
          mul_le_mul_of_nonneg_right hmass hdB_nonneg
      _ = driftBase s := one_mul _
  let Qfun : Z → ℝ := fun z => allEnergy s z + driftBase s + restBase s z
  let Qcost : ℝ := rate i s.m * b.A ^ 14 / b.M + driftBase s +
      cs * (C * b.L / (b.M * b.v))
  have hQmaj : Majorant s.χ Qfun Qcost := by
    have hSum := hEnergy.add hDriftMaj
    have hSum' := hSum.add (hPhiMaj.scale hcs0)
    apply hSum'.mono
    filter_upwards [] with z
    change allEnergy s z + driftBase s + restBase s z ≤
      (allEnergy s z + driftBase s) + cs * Φ z
    rw [hrest z]
  have hQcost0 : 0 ≤ Qcost := by
    dsimp [Qcost]
    exact add_nonneg (add_nonneg
      (div_nonneg (mul_nonneg (rate_nonneg i s.m) (pow_nonneg hA0.le 14)) hM0.le)
      hdB_nonneg)
      (mul_nonneg hcs0 (div_nonneg (mul_nonneg hC0 hL0) (mul_pos hM0 hv0).le))
  have hQcostBound : Qcost ≤
      (rate i s.m * b.A ^ 14 / b.M) +
        (4 * b.A ^ 5 + 64 * b.A ^ 57 * ((s.j:ℝ)+1)^6 * 2^s.m) / b.M +
        4 * C * b.A ^ 7 / b.M := by
    dsimp [Qcost]
    linarith [hdB_bound, hRestCost]
  have hrateR0 : 0 ≤ rate R s.m := rate_nonneg R s.m
  let P : ℝ := 3 * (rate R s.m * 17280)
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hQscaled := hQmaj.scale hP0
  let x : ℝ := (2:ℝ)^((s.m+1)^2)
  let y : ℝ := (s.j:ℝ)+1
  have hx : 2 ≤ x := by
    dsimp [x]
    have he : 1 ≤ (s.m+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos s.m)
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^((s.m+1)^2) := pow_le_pow_right₀ (by norm_num) he
  have hy : 1 ≤ y := by dsimp [y]; exact_mod_cast Nat.le_add_left 1 s.j
  have hPbound : P ≤ x ^ (R + 16) := by
    have hx16 : (51840:ℝ) ≤ x ^ 16 := by
      calc (51840:ℝ) ≤ (2:ℝ)^16 := by norm_num
        _ ≤ x ^ 16 := pow_le_pow_left₀ (by norm_num) hx 16
    have hrate : rate R s.m = x ^ R := by
      dsimp [x]
      exact rate_eq_pow R s.m
    calc P = 51840 * x ^ R := by dsimp [P]; rw [hrate]; ring
      _ ≤ x ^ 16 * x ^ R := mul_le_mul_of_nonneg_right hx16 (pow_nonneg (by linarith) _)
      _ = x ^ (R+16) := by rw [mul_comm, ← pow_add]
  have hqScaledBound : P * Qcost ≤
      x ^ (R+16) * (x ^ i * b.A ^ 14 / b.M +
        (4 * b.A ^ 5 + 64 * b.A ^ 57 * y ^ 6 * (2:ℝ)^s.m) / b.M +
        4 * C * b.A ^ 7 / b.M) := by
    calc P * Qcost ≤ x ^ (R+16) * Qcost :=
          mul_le_mul_of_nonneg_right hPbound hQcost0
      _ ≤ x ^ (R+16) * (x ^ i * b.A ^ 14 / b.M +
          (4 * b.A ^ 5 + 64 * b.A ^ 57 * y ^ 6 * (2:ℝ)^s.m) / b.M +
          4 * C * b.A ^ 7 / b.M) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith : 0 ≤ x) _)
          simpa [y, rate_eq_pow] using hQcostBound
  have hFinal := final_ineq (x := x) (A := b.A) (M := b.M) (C := C)
    (t := (2:ℝ)^s.m) (y := y) (j := R+16) (k := i) (c := c)
    hx hA1 hM0 hC0 hy hTnn htx hc
  have hTargetEq :
      x ^ (R + 16 + i + c + 9) * y ^ 200 * b.A ^ 100 / b.M =
        Shift.K s k * b.A ^ 100 / b.M := by
    dsimp [x, y, k, Shift.K, SKSharp.UpperFlank.shortPolynomial]
    rw [rate_eq_pow]
  have hcost : P * Qcost ≤ Shift.K s k * b.A ^ 100 / b.M := by
    calc P * Qcost ≤ x ^ (R+16) *
        (x ^ i * b.A ^ 14 / b.M +
          (4 * b.A ^ 5 + 64 * b.A ^ 57 * y ^ 6 * (2:ℝ)^s.m) / b.M +
          4 * C * b.A ^ 7 / b.M) := hqScaledBound
      _ ≤ x ^ (R+16+i+c+9) * y ^ 200 * b.A ^ 100 / b.M := hFinal
      _ = Shift.K s k * b.A ^ 100 / b.M := hTargetEq
  have hQpaid := hQscaled.enlarge hcost
  obtain ⟨F, hFint, hFcost, hFae⟩ := hQpaid
  have hFnon : ∀ᵐ z ∂s.χ, 0 ≤ F z := hFae.mono fun z hz => hz.1
  have hPay : Pay s.χ F (Shift.K s k * b.A ^ 100 / b.M) := by
    unfold Pay
    refine ⟨hFint, ?_⟩
    unfold SKSharp.UpperFlank.listAbs
    calc ∫ z, |F z| ∂s.χ = ∫ z, F z ∂s.χ :=
          integral_congr_ae (hFnon.mono fun z hz => abs_of_nonneg hz)
      _ ≤ Shift.K s k * b.A ^ 100 / b.M := hFcost
  unfold Axial at hAxial
  unfold Drift at hDrift
  unfold Remove at hRemove
  unfold Trace at hTrace
  unfold Residual at hResidual
  refine ⟨F, hPay, ?_⟩
  filter_upwards [hAxial, hDrift, hRemove, hTrace, hResidual, hFae]
      with z hAx hDr hRm hTr hRs hFz
  refine ⟨hFz.1, ?_⟩
  intro K hPL jb
  have hRateAx := hAx K hPL
  have hRateDr := hDr K hPL
  have hRateRm := hRm K hPL jb
  have hRateTr := hTr
  have hRateRs := hRs K hPL jb
  have : IsMarkovKernel K := hPL.1
  have hSplit := pay_split b s (band_sign_facts b).1 (band_sign_facts b).2.1 z K jb
  have hQdef : Qfun z = SKSharp.Twig.energy s z (s.t z) +
      SKSharp.Twig.energy s z (s.o z) + SKSharp.Twig.energy s z (s.p z) +
      driftBase s + restBase s z := by
    dsimp [Qfun, allEnergy]
    ring
  have hBound := pay_arith
    (Pf := payDir s z K (fun _ y => unitSpin b.D (y.2 jb)))
    (Pa := payDir s z K (along s z)) (Pd := payDir s z K (drift s z))
    (Pr := payDir s z K (rest s z jb)) (Pres := residualTerm s z K jb)
    (cen := centeredTerm s z) (Et := SKSharp.Twig.energy s z (s.t z))
    (Eo := SKSharp.Twig.energy s z (s.o z))
    (Ep := SKSharp.Twig.energy s z (s.p z))
    (dB := driftBase s) (rB := restBase s z)
    (rk := rate j s.m) (rj := rate l s.m) (ri := rate o s.m)
    (R := rate R s.m) (Q := Qfun z)
    hSplit hRateAx hRateDr hRateRm hRateTr hRateRs
    (rate_nonneg o s.m) (rate_mono hjR) (rate_mono hlR) (rate_mono hoR)
    (rate_one_le R s.m) (energy_nonneg b s z (s.t z))
    (energy_nonneg b s z (s.o z)) (energy_nonneg b s z (s.p z))
    (drift_nonneg b s) (by rw [hrest z]; exact mul_nonneg hcs0 (thermal_nonneg _)) hQdef
  have hPQ : 3 * (rate R s.m * (17280 * Qfun z)) ≤ F z := by
    simpa [P, mul_assoc] using hFz.2
  exact hBound.trans hPQ

public theorem ShortShiftDirections : SKSharp.Twig.DirectionsStatement := by
  intro g C i j l o hC
  obtain ⟨c, hc⟩ := exists_nat_ge (4 + 4 * C)
  refine ⟨max j (max l o) + 16 + i + c + 9, ?_⟩
  intro b Z _ a s hT hReady hEnergy hAxial hDrift hRemove hTrace hResidual
  exact core_directions C i j l o c hc hC b s hT hReady hEnergy hAxial
    hDrift hRemove hTrace hResidual

end SKSharp.Short.Proofs
