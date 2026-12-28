module
public import SX.Short.Statements.OrderedCurrent

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKSharp SKSharp.UpperFlank SKUpper

private theorem pow_mono_base {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hxy hx (pow_nonneg (le_trans hx hxy) m)

private theorem integral_two_terms {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (a b : ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ z, (a * f z + b * g z) ∂μ = a * ∫ z, f z ∂μ + b * ∫ z, g z ∂μ := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

private theorem integral_three_terms {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (a b c : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) :
    ∫ z, (a * f z + b * g z + c * h z) ∂μ =
      a * ∫ z, f z ∂μ + b * ∫ z, g z ∂μ + c * ∫ z, h z ∂μ := by
  have h1 : Integrable (fun z => a * f z + b * g z) μ := (hf.const_mul a).add (hg.const_mul b)
  rw [integral_add h1 (hh.const_mul c), integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem pay_of_majorant {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F Ψ : α → ℝ} {c : ℝ} (hF : AEStronglyMeasurable F μ) (hΨ : Integrable Ψ μ)
    (hle : ∀ᵐ z ∂μ, |F z| ≤ Ψ z) (hint : ∫ z, Ψ z ∂μ ≤ c) :
    Integrable F μ ∧ listAbs μ F ≤ c := by
  have hI : Integrable F μ :=
    hΨ.mono' hF (hle.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz)
  refine ⟨hI, ?_⟩
  unfold listAbs
  exact le_trans (integral_mono_ae hI.abs hΨ hle) hint

private theorem majorant_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F f g : α → ℝ} {ca cb A B : ℝ} (hF : AEStronglyMeasurable F μ)
    (hf : Integrable f μ) (hg : Integrable g μ) (ha : 0 ≤ ca) (hb : 0 ≤ cb)
    (hpt : ∀ᵐ z ∂μ, |F z| ≤ ca * |f z| + cb * |g z|)
    (I1 : ∫ z, |f z| ∂μ ≤ A) (I2 : ∫ z, |g z| ∂μ ≤ B) :
    Integrable F μ ∧ listAbs μ F ≤ ca * A + cb * B := by
  have hΨ : Integrable (fun z => ca * |f z| + cb * |g z|) μ :=
    (hf.abs.const_mul ca).add (hg.abs.const_mul cb)
  have hint : ∫ z, (ca * |f z| + cb * |g z|) ∂μ =
      ca * ∫ z, |f z| ∂μ + cb * ∫ z, |g z| ∂μ :=
    integral_two_terms ca cb hf.abs hg.abs
  have e1 := mul_le_mul_of_nonneg_left I1 ha
  have e2 := mul_le_mul_of_nonneg_left I2 hb
  apply pay_of_majorant hF hΨ hpt
  show ∫ z, (ca * |f z| + cb * |g z|) ∂μ ≤ ca * A + cb * B
  rw [hint]
  linarith

private theorem majorant_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F f g h : α → ℝ} {ca cb cc A B C : ℝ} (hF : AEStronglyMeasurable F μ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (ha : 0 ≤ ca) (hb : 0 ≤ cb) (hc : 0 ≤ cc)
    (hpt : ∀ᵐ z ∂μ, |F z| ≤ ca * |f z| + cb * |g z| + cc * |h z|)
    (I1 : ∫ z, |f z| ∂μ ≤ A) (I2 : ∫ z, |g z| ∂μ ≤ B) (I3 : ∫ z, |h z| ∂μ ≤ C) :
    Integrable F μ ∧ listAbs μ F ≤ ca * A + cb * B + cc * C := by
  have hΨ : Integrable (fun z => ca * |f z| + cb * |g z| + cc * |h z|) μ :=
    ((hf.abs.const_mul ca).add (hg.abs.const_mul cb)).add (hh.abs.const_mul cc)
  have hint : ∫ z, (ca * |f z| + cb * |g z| + cc * |h z|) ∂μ =
      ca * ∫ z, |f z| ∂μ + cb * ∫ z, |g z| ∂μ + cc * ∫ z, |h z| ∂μ :=
    integral_three_terms ca cb cc hf.abs hg.abs hh.abs
  have e1 := mul_le_mul_of_nonneg_left I1 ha
  have e2 := mul_le_mul_of_nonneg_left I2 hb
  have e3 := mul_le_mul_of_nonneg_left I3 hc
  apply pay_of_majorant hF hΨ hpt
  show ∫ z, (ca * |f z| + cb * |g z| + cc * |h z|) ∂μ ≤ ca * A + cb * B + cc * C
  rw [hint]
  linarith

private theorem pt_bound (K H v J Tq Tp s : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hv : 0 ≤ v)
    (hJ : 0 ≤ J) :
    K * (H * (v * (Tq + Tp) + s * J)) ≤
      K * H * v * |Tq| + K * H * v * |Tp| + K * H * J * |s| := by
  have a1 : v * Tq ≤ v * |Tq| := mul_le_mul_of_nonneg_left (le_abs_self Tq) hv
  have a2 : v * Tp ≤ v * |Tp| := mul_le_mul_of_nonneg_left (le_abs_self Tp) hv
  have a3 : s * J ≤ |s| * J := mul_le_mul_of_nonneg_right (le_abs_self s) hJ
  have h3 : H * (v * (Tq + Tp) + s * J) ≤ H * (v * |Tq| + v * |Tp| + |s| * J) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_add v Tq Tp]) hH
  have h4 := mul_le_mul_of_nonneg_left h3 hK
  have e : K * (H * (v * |Tq| + v * |Tp| + |s| * J)) =
      K * H * v * |Tq| + K * H * v * |Tp| + K * H * J * |s| := by ring
  linarith

private theorem pt_budget5 (K H b v V T : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hv : 0 ≤ v) :
    K * H * (b * V + v * T) ≤ K * H * b * |V| + K * H * v * |T| := by
  have a1 : b * V ≤ b * |V| := mul_le_mul_of_nonneg_left (le_abs_self V) hb
  have a2 : v * T ≤ v * |T| := mul_le_mul_of_nonneg_left (le_abs_self T) hv
  have h3 : K * H * (b * V + v * T) ≤ K * H * (b * |V| + v * |T|) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hH)
  have e : K * H * (b * |V| + v * |T|) = K * H * b * |V| + K * H * v * |T| := by ring
  linarith

private theorem sq_sqrt_div (W M : ℝ) (hM : 0 < M) :
    (W ^ 3 / Real.sqrt M) * (W ^ 3 / Real.sqrt M) = W ^ 6 / M := by
  rw [div_mul_div_comm, Real.mul_self_sqrt hM.le]
  ring

private theorem pow40_bound (kR W : ℝ) (hk : 100000 ≤ kR) (hkW : kR ≤ W) :
    kR ^ 12 * (2 * W + W ^ 6) ≤ W ^ 40 := by
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hk0 : 0 ≤ kR := by linarith
  have hk12 : kR ^ 12 ≤ W ^ 12 := pow_mono_base hk0 hkW 12
  have h6 : W ^ 1 ≤ W ^ 6 := pow_le_pow_right₀ hW1 (by norm_num)
  have h22 : W ^ 1 ≤ W ^ 22 := pow_le_pow_right₀ hW1 (by norm_num)
  rw [pow_one] at h6 h22
  have hA : 2 * W + W ^ 6 ≤ 3 * W ^ 6 := by linarith
  have hc : 0 ≤ 2 * W + W ^ 6 := by linarith [pow_nonneg hW0 6]
  have step1 : kR ^ 12 * (2 * W + W ^ 6) ≤ W ^ 12 * (3 * W ^ 6) :=
    mul_le_mul hk12 hA hc (pow_nonneg hW0 12)
  have h3 : 3 ≤ W ^ 22 := by linarith
  have step2 : W ^ 18 * 3 ≤ W ^ 18 * W ^ 22 :=
    mul_le_mul_of_nonneg_left h3 (pow_nonneg hW0 18)
  have e1 : W ^ 12 * (3 * W ^ 6) = W ^ 18 * 3 := by ring
  have e2 : W ^ 18 * W ^ 22 = W ^ 40 := by ring
  linarith

private theorem gate_numeric (kR W H v M X b0 IV : ℝ) (hk : 100000 ≤ kR) (hkW : kR ≤ W)
    (hH : 0 ≤ H) (hv : 0 < v) (hM : 0 < M) (hX : 0 ≤ X) (hb0 : 0 ≤ b0) (hIV : 0 ≤ IV) :
    (kR ^ 12 * H * v) * (W / (M * v)) + (kR ^ 12 * H * v) * (W / (M * v)) +
        (kR ^ 12 * H * (W ^ 3 / Real.sqrt M)) * (W ^ 3 / Real.sqrt M) ≤
      W ^ 40 * (X + b0 * H * IV + H / M) := by
  have hW0 : 0 ≤ W := by linarith
  have hv0 : v ≠ 0 := hv.ne'
  have hM0 : M ≠ 0 := hM.ne'
  have e1 : (kR ^ 12 * H * v) * (W / (M * v)) = kR ^ 12 * H * (W / M) := by
    field_simp
  have hJJ := sq_sqrt_div W M hM
  have hcc : (kR ^ 12 * H * (W ^ 3 / Real.sqrt M)) * (W ^ 3 / Real.sqrt M) =
      kR ^ 12 * H * ((W ^ 3 / Real.sqrt M) * (W ^ 3 / Real.sqrt M)) := by ring
  rw [e1, hcc, hJJ]
  have hK := pow40_bound kR W hk hkW
  have hKH : kR ^ 12 * (2 * W + W ^ 6) * H ≤ W ^ 40 * H :=
    mul_le_mul_of_nonneg_right hK hH
  have hdiv : kR ^ 12 * (2 * W + W ^ 6) * H / M ≤ W ^ 40 * H / M :=
    div_le_div_of_nonneg_right hKH hM.le
  have lhs_eq : kR ^ 12 * H * (W / M) + kR ^ 12 * H * (W / M) + kR ^ 12 * H * (W ^ 6 / M)
      = kR ^ 12 * (2 * W + W ^ 6) * H / M := by ring
  have rhs_eq : W ^ 40 * (X + b0 * H * IV + H / M)
      = W ^ 40 * X + W ^ 40 * (b0 * H * IV) + W ^ 40 * H / M := by ring
  have hXW : 0 ≤ W ^ 40 * X := mul_nonneg (pow_nonneg hW0 40) hX
  have hbHI : 0 ≤ W ^ 40 * (b0 * H * IV) :=
    mul_nonneg (pow_nonneg hW0 40) (mul_nonneg (mul_nonneg hb0 hH) hIV)
  rw [lhs_eq, rhs_eq]
  linarith

private theorem r5_numeric (kR W H v M X b0 IV : ℝ) (hk : 100000 ≤ kR) (hkW : kR ≤ W)
    (hH : 0 ≤ H) (hv : 0 < v) (hM : 0 < M) (hX : 0 ≤ X) (hb0 : 0 ≤ b0) (hIV : 0 ≤ IV) :
    (kR ^ 4 * H * b0) * IV + (kR ^ 4 * H * v) * (W / (M * v)) ≤
      W ^ 40 * (X + b0 * H * IV + H / M) := by
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hk0 : 0 ≤ kR := by linarith
  have hv0 : v ≠ 0 := hv.ne'
  have hM0 : M ≠ 0 := hM.ne'
  have e1 : (kR ^ 4 * H * v) * (W / (M * v)) = kR ^ 4 * H * (W / M) := by
    field_simp
  have hk4 : kR ^ 4 * W ≤ W ^ 40 := by
    have h1 : kR ^ 4 ≤ W ^ 4 := pow_mono_base hk0 hkW 4
    have h2 : kR ^ 4 * W ≤ W ^ 4 * W := mul_le_mul_of_nonneg_right h1 hW0
    have h3 : W ^ 4 * W ≤ W ^ 40 := by
      have e : W ^ 4 * W = W ^ 5 := by ring
      rw [e]
      exact pow_le_pow_right₀ hW1 (by norm_num)
    linarith
  have hk4' : kR ^ 4 ≤ W ^ 40 :=
    le_trans (le_mul_of_one_le_right (pow_nonneg hk0 4) hW1) hk4
  have hbHI : 0 ≤ b0 * H * IV := mul_nonneg (mul_nonneg hb0 hH) hIV
  have hHM : 0 ≤ H / M := div_nonneg hH hM.le
  have t1 : (kR ^ 4 * H * b0) * IV ≤ W ^ 40 * (b0 * H * IV) := by
    have e : (kR ^ 4 * H * b0) * IV = kR ^ 4 * (b0 * H * IV) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hk4' hbHI
  have t2 : kR ^ 4 * H * (W / M) ≤ W ^ 40 * (H / M) := by
    have e : kR ^ 4 * H * (W / M) = (kR ^ 4 * W) * (H / M) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hk4 hHM
  have hXW : 0 ≤ W ^ 40 * X := mul_nonneg (pow_nonneg hW0 40) hX
  have hsplit : W ^ 40 * (X + b0 * H * IV + H / M)
      = W ^ 40 * X + W ^ 40 * (b0 * H * IV) + W ^ 40 * (H / M) := by ring
  rw [e1, hsplit]
  linarith

private theorem basic_facts {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hG : d.Good k) :
    (100000 : ℝ) ≤ k ∧ (k : ℝ) ≤ d.W k ∧ 0 ≤ d.H ∧ 0 < d.x.v ∧ 0 < d.x.M ∧
      0 ≤ d.x.b₀ ∧ 0 ≤ d.x.r ^ 4 * d.x.A ^ (-(3/100 : ℝ)) ∧
      0 ≤ integratedVariance d.D d.x.η := by
  have h100 : (100000 : ℝ) ≤ k := by exact_mod_cast hG.geom.large
  have hkA : (k : ℝ) ≤ d.x.A := hG.geom.high
  have hA1 : 1 ≤ d.x.A := by linarith
  have hA0 : 0 ≤ d.x.A := by linarith
  have hr : 0 ≤ d.x.r := (radius_pos d.x.D.positiveSize).le
  have hL : 1 ≤ d.L := by
    have := Real.log_nonneg hA1
    show 1 ≤ 1 + Real.log d.x.A
    linarith
  have hkW : (k : ℝ) ≤ d.W k := le_mul_of_one_le_right (Nat.cast_nonneg k) hL
  have hH : 0 ≤ d.H := by
    show 0 ≤ rankWidth d.x.r d.x.A
    unfold rankWidth
    exact mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hv : 0 < d.x.v := SKUpper.Geometry.bandValue_pos d.x.D d.x.i
  have hh : 0 ≤ hardStart d.x.D.N := by
    unfold hardStart
    positivity
  have hA1' : 1 ≤ d.x.D.ρ / hardStart d.x.D.N := hA1
  have hρ : 0 < d.x.D.ρ := by
    have h1 : 0 < d.x.D.ρ / hardStart d.x.D.N := lt_of_lt_of_le one_pos hA1'
    rcases div_pos_iff.mp h1 with h | h
    · exact h.1
    · linarith [h.2, hh]
  have hM : 0 < d.x.M :=
    mul_pos (Nat.cast_pos.mpr d.x.D.positiveSize) (mul_pos (pow_pos d.x.D.positiveBeta 2) hρ)
  have hb0 : 0 ≤ d.x.b₀ := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hX : 0 ≤ d.x.r ^ 4 * d.x.A ^ (-(3/100 : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hA0 _)
  have hvar : Integrable (fun z : ShortOrderedZ => d.V (shortOrderedEnd false z)) d.χ ∧
      listAbs d.χ (fun z : ShortOrderedZ => d.V (shortOrderedEnd false z)) ≤
        integratedVariance d.D d.x.η :=
    hG.bounds.var false
  have hIV : 0 ≤ integratedVariance d.D d.x.η := le_trans (listAbs_nonneg _ _) hvar.2
  exact ⟨h100, hkW, hH, hv, hM, hb0, hX, hIV⟩

private theorem gate_pay {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hG : d.Good k) (b : Bool) (hm : AEStronglyMeasurable (d.gate b) d.χ)
    (hb : ∀ᵐ (z : ShortOrderedZ) ∂d.χ,
      |d.gate b z| ≤ (k : ℝ) ^ 12 * d.mCap k z.2 (shortOrderedEnd b z)) :
    d.Cost (d.gate b) (d.budget k) := by
  obtain ⟨h100, hkW, hH, hv, hM, hb0, hX, hIV⟩ := basic_facts d k hG
  have hq : Integrable (fun z : ShortOrderedZ => d.T z.2) d.χ ∧
      listAbs d.χ (fun z : ShortOrderedZ => d.T z.2) ≤ d.W k / (d.x.M * d.x.v) :=
    (hG.bounds.therm false).1
  have hp : Integrable (fun z : ShortOrderedZ => d.T (shortOrderedEnd b z)) d.χ ∧
      listAbs d.χ (fun z : ShortOrderedZ => d.T (shortOrderedEnd b z)) ≤
        d.W k / (d.x.M * d.x.v) :=
    (hG.bounds.therm b).1
  have hs : Integrable (fun z : ShortOrderedZ => Real.sqrt (d.T (shortOrderedEnd b z))) d.χ ∧
      listAbs d.χ (fun z : ShortOrderedZ => Real.sqrt (d.T (shortOrderedEnd b z))) ≤ d.J k :=
    (hG.bounds.therm b).2
  have hW0 : 0 ≤ d.W k := by linarith
  have hK : (0 : ℝ) ≤ (k : ℝ) ^ 12 := pow_nonneg (by linarith) 12
  have hJ0 : 0 ≤ d.J k := div_nonneg (pow_nonneg hW0 3) (Real.sqrt_nonneg _)
  have hpt : ∀ᵐ (z : ShortOrderedZ) ∂d.χ, |d.gate b z| ≤
      (k : ℝ) ^ 12 * d.H * d.x.v * |d.T z.2| +
        (k : ℝ) ^ 12 * d.H * d.x.v * |d.T (shortOrderedEnd b z)| +
        (k : ℝ) ^ 12 * d.H * d.J k * |Real.sqrt (d.T (shortOrderedEnd b z))| :=
    hb.mono fun z hz => le_trans hz (pt_bound ((k : ℝ) ^ 12) d.H d.x.v (d.J k) (d.T z.2)
      (d.T (shortOrderedEnd b z)) (Real.sqrt (d.T (shortOrderedEnd b z))) hK hH hv.le hJ0)
  have hmaj := majorant_three (ca := (k : ℝ) ^ 12 * d.H * d.x.v)
    (cb := (k : ℝ) ^ 12 * d.H * d.x.v) (cc := (k : ℝ) ^ 12 * d.H * d.J k)
    (A := d.W k / (d.x.M * d.x.v)) (B := d.W k / (d.x.M * d.x.v)) (C := d.J k)
    hm hq.1 hp.1 hs.1
    (mul_nonneg (mul_nonneg hK hH) hv.le) (mul_nonneg (mul_nonneg hK hH) hv.le)
    (mul_nonneg (mul_nonneg hK hH) hJ0) hpt hq.2 hp.2 hs.2
  obtain ⟨hI, hL⟩ := hmaj
  show Integrable (d.gate b) d.χ ∧ listAbs d.χ (d.gate b) ≤ (d.W k) ^ 40 * d.goal
  exact ⟨hI, le_trans hL (gate_numeric (k : ℝ) (d.W k) d.H d.x.v d.x.M
    (d.x.r ^ 4 * d.x.A ^ (-(3/100 : ℝ))) d.x.b₀ (integratedVariance d.D d.x.η)
    h100 hkW hH hv hM hX hb0 hIV)⟩

private theorem R5_pay {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hG : d.Good k) (b : Bool) (hm : AEStronglyMeasurable (d.R 5 b) d.χ)
    (hb : ∀ᵐ (z : ShortOrderedZ) ∂d.χ,
      |d.R 5 b z| ≤ (k : ℝ) ^ 4 * d.H *
        (d.x.b₀ * d.V (shortOrderedEnd b z) + d.x.v * d.T (shortOrderedEnd b z))) :
    d.Cost (d.R 5 b) (d.budget k) := by
  obtain ⟨h100, hkW, hH, hv, hM, hb0, hX, hIV⟩ := basic_facts d k hG
  have hVb : Integrable (fun z : ShortOrderedZ => d.V (shortOrderedEnd b z)) d.χ ∧
      listAbs d.χ (fun z : ShortOrderedZ => d.V (shortOrderedEnd b z)) ≤
        integratedVariance d.D d.x.η :=
    hG.bounds.var b
  have hp : Integrable (fun z : ShortOrderedZ => d.T (shortOrderedEnd b z)) d.χ ∧
      listAbs d.χ (fun z : ShortOrderedZ => d.T (shortOrderedEnd b z)) ≤
        d.W k / (d.x.M * d.x.v) :=
    (hG.bounds.therm b).1
  have hW0 : 0 ≤ d.W k := by linarith
  have hK4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := pow_nonneg (by linarith) 4
  have hpt : ∀ᵐ (z : ShortOrderedZ) ∂d.χ, |d.R 5 b z| ≤
      (k : ℝ) ^ 4 * d.H * d.x.b₀ * |d.V (shortOrderedEnd b z)| +
        (k : ℝ) ^ 4 * d.H * d.x.v * |d.T (shortOrderedEnd b z)| :=
    hb.mono fun z hz => le_trans hz (pt_budget5 ((k : ℝ) ^ 4) d.H d.x.b₀ d.x.v
      (d.V (shortOrderedEnd b z)) (d.T (shortOrderedEnd b z)) hK4 hH hb0 hv.le)
  have hmaj := majorant_two (ca := (k : ℝ) ^ 4 * d.H * d.x.b₀)
    (cb := (k : ℝ) ^ 4 * d.H * d.x.v) (A := integratedVariance d.D d.x.η)
    (B := d.W k / (d.x.M * d.x.v)) hm hVb.1 hp.1
    (mul_nonneg (mul_nonneg hK4 hH) hb0) (mul_nonneg (mul_nonneg hK4 hH) hv.le)
    hpt hVb.2 hp.2
  obtain ⟨hI, hL⟩ := hmaj
  show Integrable (d.R 5 b) d.χ ∧ listAbs d.χ (d.R 5 b) ≤ (d.W k) ^ 40 * d.goal
  exact ⟨hI, le_trans hL (r5_numeric (k : ℝ) (d.W k) d.H d.x.v d.x.M
    (d.x.r ^ 4 * d.x.A ^ (-(3/100 : ℝ))) d.x.b₀ (integratedVariance d.D d.x.η)
    h100 hkW hH hv hM hX hb0 hIV)⟩

public theorem ShortOrderedCurrentPay : SKSharp.ShortOrderedCurrentPayStatement := by
  unfold SKSharp.ShortOrderedCurrentPayStatement
  intro s n d k hG hC
  unfold ShortOrderedData.Current at hC
  refine ⟨fun b => ?_, fun b => ?_⟩
  · exact gate_pay d k hG b (hC b).1 ((hC b).2.2.mono fun z hz => hz.1)
  · exact R5_pay d k hG b (hC b).2.1 ((hC b).2.2.mono fun z hz => hz.2)

end SKSharp.Short.Proofs
