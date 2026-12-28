module
public import SX.Lower.Statements.Prescribed
public import UPhysicalRoot
public import LowerReplicaMoments

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper

noncomputable section

variable {T : Type*} [MeasurableSpace T]

private theorem cf_integrable_bdd {χ : Measure T} [IsFiniteMeasure χ]
    {ν : Measure Level} [IsFiniteMeasure ν] {f : T × Level → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ p, 0 ≤ f p ∧ f p ≤ B) : Integrable f (χ.prod ν) :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hB p).1]; exact (hB p).2)

private theorem cf_mass {ν : Measure Level} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    {g : Level → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ z, 0 ≤ g z) (hc' : ∀ z, g z ≤ c) :
    ∫ z, g z ∂ν ≤ c := by
  have h1 : ∫ z, g z ∂ν ≤ ∫ _z, c ∂ν :=
    integral_mono_of_nonneg (Eventually.of_forall h0) (integrable_const c)
      (Eventually.of_forall hc')
  rw [integral_const, smul_eq_mul] at h1
  exact h1.trans (mul_le_of_le_one_left hc hν)

private theorem cf_press_nonneg {ν : Measure Level} {K : Level → Level → ℝ}
    (hK : ∀ q z, 0 ≤ K q z) : 0 ≤ SKSharp.Low.press ν K := by
  unfold SKSharp.Low.press
  exact add_nonneg (integral_nonneg fun q => hK q q)
    (integral_nonneg fun q => integral_nonneg fun z => hK q z)

private theorem cf_press_fubini {χ : Measure T} [IsFiniteMeasure χ]
    {ν : Measure Level} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    {F : T → Level → Level → ℝ}
    (hM : Measurable (fun p : T × Level × Level => F p.1 p.2.1 p.2.2))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x q z, 0 ≤ F x q z ∧ F x q z ≤ B)
    {Ψ : Level → ℝ} (hΨi : Integrable Ψ ν) (hΨ0 : ∀ q, 0 ≤ Ψ q)
    (hmaj : ∀ q z, ∫ x, F x q z ∂χ ≤ Ψ q) :
    Integrable (fun x => SKSharp.Low.press ν (F x)) χ ∧
      ∫ x, SKSharp.Low.press ν (F x) ∂χ ≤ 2 * ∫ q, Ψ q ∂ν := by
  have hF0 : ∀ x q z, 0 ≤ F x q z := fun x q z => (hB x q z).1
  have hHb : ∀ x q, 0 ≤ ∫ z, F x q z ∂ν ∧ ∫ z, F x q z ∂ν ≤ B := fun x q =>
    ⟨integral_nonneg fun z => hF0 x q z,
      cf_mass hν hB0 (fun z => hF0 x q z) (fun z => (hB x q z).2)⟩
  have hD1b : ∀ x, 0 ≤ ∫ q, F x q q ∂ν ∧ ∫ q, F x q q ∂ν ≤ B := fun x =>
    ⟨integral_nonneg fun q => hF0 x q q,
      cf_mass hν hB0 (fun q => hF0 x q q) (fun q => (hB x q q).2)⟩
  have hEb : ∀ x, 0 ≤ ∫ q, ∫ z, F x q z ∂ν ∂ν ∧ ∫ q, ∫ z, F x q z ∂ν ∂ν ≤ B := fun x =>
    ⟨integral_nonneg fun q => integral_nonneg fun z => hF0 x q z,
      cf_mass hν hB0 (fun q => integral_nonneg fun z => hF0 x q z) (fun q => (hHb x q).2)⟩

  have hHm : Measurable (fun p : T × Level => ∫ z, F p.1 p.2 z ∂ν) := by
    have h : StronglyMeasurable (fun w : (T × Level) × Level => F w.1.1 w.1.2 w.2) :=
      (hM.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable
    exact (h.integral_prod_right' (ν := ν)).measurable
  have hD1m : Measurable (fun x : T => ∫ q, F x q q ∂ν) := by
    have h : StronglyMeasurable (fun w : T × Level => F w.1 w.2 w.2) :=
      (hM.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))).stronglyMeasurable
    exact (h.integral_prod_right' (ν := ν)).measurable
  have hEm : Measurable (fun x : T => ∫ q, ∫ z, F x q z ∂ν ∂ν) :=
    (hHm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

  have hI1 : Integrable (Function.uncurry fun x q => F x q q) (χ.prod ν) :=
    cf_integrable_bdd (hM.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))
      (fun p => hB p.1 p.2 p.2)
  have hI2 : Integrable (Function.uncurry fun x q => ∫ z, F x q z ∂ν) (χ.prod ν) :=
    cf_integrable_bdd hHm (fun p => hHb p.1 p.2)
  have hIz : ∀ q, Integrable (Function.uncurry fun x z => F x q z) (χ.prod ν) := fun q =>
    cf_integrable_bdd (hM.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (fun p => hB p.1 q p.2)

  have hD1int : Integrable (fun x => ∫ q, F x q q ∂ν) χ :=
    Integrable.of_bound hD1m.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD1b x).1]; exact (hD1b x).2)
  have hEint : Integrable (fun x => ∫ q, ∫ z, F x q z ∂ν ∂ν) χ :=
    Integrable.of_bound hEm.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hEb x).1]; exact (hEb x).2)

  have hD1le : ∫ x, ∫ q, F x q q ∂ν ∂χ ≤ ∫ q, Ψ q ∂ν :=
    (integral_integral_swap hI1).trans_le
      (integral_mono_of_nonneg (Eventually.of_forall fun q => integral_nonneg fun x => hF0 x q q)
        hΨi (Eventually.of_forall fun q => hmaj q q))

  have hHq : ∀ q, ∫ x, ∫ z, F x q z ∂ν ∂χ ≤ Ψ q := by
    intro q
    have h1 : ∫ x, ∫ z, F x q z ∂ν ∂χ = ∫ z, ∫ x, F x q z ∂χ ∂ν :=
      integral_integral_swap (hIz q)
    have h2 : ∫ z, ∫ x, F x q z ∂χ ∂ν ≤ ∫ _z, Ψ q ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun z => integral_nonneg fun x => hF0 x q z)
        (integrable_const _) (Eventually.of_forall fun z => hmaj q z)
    have h3 : ∫ _z, Ψ q ∂ν ≤ Ψ q := by
      rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (hΨ0 q) hν
    linarith
  have hEle : ∫ x, ∫ q, ∫ z, F x q z ∂ν ∂ν ∂χ ≤ ∫ q, Ψ q ∂ν := by
    have h1 : ∫ x, ∫ q, ∫ z, F x q z ∂ν ∂ν ∂χ = ∫ q, ∫ x, ∫ z, F x q z ∂ν ∂χ ∂ν :=
      integral_integral_swap hI2
    have h2 : ∫ q, ∫ x, ∫ z, F x q z ∂ν ∂χ ∂ν ≤ ∫ q, Ψ q ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun q => integral_nonneg fun x => (hHb x q).1)
        hΨi (Eventually.of_forall hHq)
    linarith
  have hsum : ∫ x, SKSharp.Low.press ν (F x) ∂χ
      = ∫ x, ∫ q, F x q q ∂ν ∂χ + ∫ x, ∫ q, ∫ z, F x q z ∂ν ∂ν ∂χ :=
    integral_add hD1int hEint
  refine ⟨hD1int.add hEint, ?_⟩
  rw [hsum]
  linarith

private theorem cf_rep_eq (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    SKSharp.Path.replicaMoment D q 1 2 = SKSharp.replicaVariance D q := by
  rw [← SKSharp.replica_centered_second D hρ q]
  unfold SKSharp.Path.replicaMoment
  congr 1
  funext z
  simp [centeredOverlap, sq_abs]

private theorem cf_defect_quarter {A b r δ : ℝ} (hA : 0 < A) (hb : 1 ≤ b) (hbA : 4 * A ≤ b)
    (h : δ ≤ A * (r / b ^ 3) ^ 2) : δ ≤ r ^ 2 / 4 := by
  have hb6 : 4 * A ≤ b ^ 6 := by
    have h5 : 1 ≤ b ^ 5 := one_le_pow₀ hb
    have h6 : b ≤ b ^ 6 := by
      have e : b ^ 6 = b * b ^ 5 := by ring
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0:ℝ) ≤ b)
      rw [e]
      linarith
    linarith
  have hu : 0 ≤ (r / b ^ 3) ^ 2 := sq_nonneg _
  have hb0 : b ≠ 0 := (by linarith : (0:ℝ) < b).ne'
  have key : (r / b ^ 3) ^ 2 * b ^ 6 = r ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb6 hu]

private theorem cf_price_one (d C : ℕ) : 1 ≤ SKSharp.Sides.price d C := by
  unfold SKSharp.Sides.price
  exact one_le_pow₀ (by norm_num)

private theorem cf_price_mul8 (d C : ℕ) :
    8 * SKSharp.Sides.price d C ≤ SKSharp.Sides.price d (C + 3) := by
  unfold SKSharp.Sides.price
  have hm : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h3 : (2:ℝ) ^ 3 ≤ (2:ℝ) ^ (3 * (d + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (by linarith)
  have hp : (0:ℝ) ≤ (2:ℝ) ^ (C * (d + 1) ^ 2) := by positivity
  have e : (C + 3) * (d + 1) ^ 2 = C * (d + 1) ^ 2 + 3 * (d + 1) ^ 2 := by ring
  rw [e, pow_add]
  nlinarith [mul_le_mul_of_nonneg_left h3 hp]

private theorem cf_bill_core {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (cov : ℝ → Level → Level → ℝ) (pr pr' : ℝ) {B : ℝ}
    (hmeas : Measurable (fun t : ℝ × Level × Level => cov t.1 t.2.1 t.2.2))
    (hB0 : 0 ≤ B) (hB : ∀ x q z, 0 ≤ cov x q z ∧ cov x q z ≤ B)
    (htr : ∀ q z, SKSharp.Moving.Majorant X.χ (fun x => cov x q z)
      (pr * (SKSharp.Path.replicaMoment X.D q 1 2 + X.r ^ 4)))
    (hpr0 : 0 ≤ pr) (hpr1 : 1 ≤ pr) (hpr8 : 8 * pr ≤ pr')
    (hfin : IsFiniteMeasure X.χ) (hmass : X.χ.real univ ≤ 1)
    (hr0 : 0 ≤ X.r) (hr1 : X.r ≤ 1)
    (hdef : defect X.D ≤ X.r ^ 2 / 4) :
    SKSharp.Low.Bill X.χ (fun x => X.r ^ 2 + SKSharp.Low.press (freeMeasure X.D) (cov x))
      (pr' * X.r ^ 2) := by
  have := hfin
  have hρ : 0 < X.D.ρ := X.ht.1
  have := freeMeasure_finite_reserve X.D
  have hν : (freeMeasure X.D).real univ ≤ 1 := SKSharp.Heat.Spine.freeReal_mass X.D le_rfl
  have hΨi : Integrable (fun q => pr * (SKSharp.replicaVariance X.D q + X.r ^ 4))
      (freeMeasure X.D) :=
    ((SKSharp.replicaVariance_integrable X.D hρ).add (integrable_const _)).const_mul pr
  have hΨ0 : ∀ q, 0 ≤ pr * (SKSharp.replicaVariance X.D q + X.r ^ 4) := fun q =>
    mul_nonneg hpr0 (add_nonneg (SKSharp.replicaVariance_nonneg X.D q) (pow_nonneg hr0 4))
  have hmaj : ∀ q z, ∫ x, cov x q z ∂X.χ ≤ pr * (SKSharp.replicaVariance X.D q + X.r ^ 4) := by
    intro q z
    have h := SKSharp.Moving.Majorant.bound (htr q z)
      (Eventually.of_forall fun x => (hB x q z).1)
    rw [cf_rep_eq X.D hρ q] at h
    exact h
  have hΨint : ∫ q, pr * (SKSharp.replicaVariance X.D q + X.r ^ 4) ∂(freeMeasure X.D)
      ≤ pr * (defect X.D + X.r ^ 4) := by
    rw [integral_const_mul, integral_add (SKSharp.replicaVariance_integrable X.D hρ)
      (integrable_const _), integral_const, smul_eq_mul]
    have h1 := SKSharp.replicaVariance_integral_le_defect X.D hρ
    have h2 : (freeMeasure X.D).real univ * X.r ^ 4 ≤ X.r ^ 4 :=
      mul_le_of_le_one_left (pow_nonneg hr0 4) hν
    exact mul_le_mul_of_nonneg_left (by linarith) hpr0
  obtain ⟨hPint, hPle⟩ := cf_press_fubini (F := cov) (χ := X.χ) (ν := freeMeasure X.D) hν hmeas
    hB0 hB (Ψ := fun q => pr * (SKSharp.replicaVariance X.D q + X.r ^ 4)) hΨi hΨ0 hmaj
  have hpos : ∀ x, 0 ≤ X.r ^ 2 + SKSharp.Low.press (freeMeasure X.D) (cov x) := fun x =>
    add_nonneg (sq_nonneg _) (cf_press_nonneg fun q z => (hB x q z).1)
  have hr4 : X.r ^ 4 ≤ X.r ^ 2 := by
    have h2 : X.r ^ 2 ≤ 1 := by nlinarith
    calc X.r ^ 4 = X.r ^ 2 * X.r ^ 2 := by ring
      _ ≤ X.r ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = X.r ^ 2 := mul_one _
  have hmass' : X.χ.real univ * X.r ^ 2 ≤ X.r ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hmass
  have hI : ∫ x, SKSharp.Low.press (freeMeasure X.D) (cov x) ∂X.χ
      ≤ 2 * (pr * (defect X.D + X.r ^ 4)) :=
    hPle.trans (mul_le_mul_of_nonneg_left hΨint zero_le_two)
  have hpδ : pr * defect X.D ≤ pr * (X.r ^ 2 / 4) := mul_le_mul_of_nonneg_left hdef hpr0
  have hpr4 : pr * X.r ^ 4 ≤ pr * X.r ^ 2 := mul_le_mul_of_nonneg_left hr4 hpr0
  have ha : 0 ≤ X.r ^ 2 := sq_nonneg _
  have hkey : X.r ^ 2 + 2 * (pr * (X.r ^ 2 / 4) + pr * X.r ^ 2) ≤ pr' * X.r ^ 2 := by
    nlinarith [mul_nonneg ha (by linarith : (0:ℝ) ≤ 11 / 2 * pr - 1),
      mul_le_mul_of_nonneg_right hpr8 ha]
  unfold SKSharp.Low.Bill
  refine ⟨(integrable_const _).add hPint, ?_⟩
  have habs : ∫ x, |X.r ^ 2 + SKSharp.Low.press (freeMeasure X.D) (cov x)| ∂X.χ
      = ∫ x, (X.r ^ 2 + SKSharp.Low.press (freeMeasure X.D) (cov x)) ∂X.χ :=
    integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (hpos x))
  rw [habs, integral_add (integrable_const _) hPint, integral_const, smul_eq_mul]
  linarith [hmass', hI, hpδ, hpr4, hkey]

public theorem CoverFubini : SKSharp.Low.CoverFubiniStatement := by
  unfold SKSharp.Low.CoverFubiniStatement
  intro hI hReg hTr
  have hG0 := hI.geo
  unfold SKSharp.Low.GeometryStatement SKSharp.Low.Uniform at hG0
  unfold SKSharp.Low.CoverTraceStatement at hTr
  have hT0 := hTr hI
  unfold SKSharp.Low.Uniform at hT0
  unfold SKSharp.Low.CoverRegularStatement at hReg
  unfold SKSharp.Low.Uniform
  intro P
  obtain ⟨Cg, hG⟩ := hG0 P
  obtain ⟨Ctr, hT⟩ := hT0 P
  refine ⟨Ctr + 3, ?_⟩
  unfold SKSharp.Low.Along at hG hT ⊢
  filter_upwards [hT, hG, eventually_ge_atTop (4 * P.A)] with b hTb hGb hb
  filter_upwards [hTb, hGb] with n hTn hGn
  intro X hXb hXn
  have hTX := hTn X hXb hXn
  have hGX := hGn X hXb hXn
  have hbX : 4 * P.A ≤ X.b := by rw [hXb]; exact hb
  have hn2 : 0 < X.n := by have := X.hn; omega
  have hr0 : 0 ≤ X.r := (SKSharp.radius_pos hn2).le
  have hr1 : X.r ≤ 1 := SKSharp.radius_le hn2
  have hdef : defect X.D ≤ X.r ^ 2 / 4 := cf_defect_quarter P.hA X.hb hbX X.small
  intro s hs e
  obtain ⟨hmeas, B, hB⟩ := hReg P X s e
  exact cf_bill_core X (X.cover s e) (SKSharp.Sides.price (SKSharp.Low.depth s) Ctr)
    (SKSharp.Sides.price (SKSharp.Low.depth s) (Ctr + 3)) hmeas (le_max_right B 0)
    (fun x q z => ⟨(hB x q z).1, (hB x q z).2.trans (le_max_left B 0)⟩)
    (fun q z => hTX s hs e q z)
    (zero_le_one.trans (cf_price_one _ _)) (cf_price_one _ _) (cf_price_mul8 _ _)
    hGX.finite hGX.mass_le hr0 hr1 hdef

end

end SKSharp.Lower.Proofs
