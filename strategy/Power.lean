module
public import Prefix

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
namespace SKSharp.Power
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem prodInner (hf : MemLp F 2 P) (hg : MemLp H 2 P) :
    ⟪hf.toLp F,hg.toLp H⟫_ℝ = ∫ ω, F ω * H ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with ω h₁ h₂
  rw [h₁,h₂,Real.inner_apply]

omit [IsProbabilityMeasure P] in
theorem sqMean (hf : MemLp F 2 P) (hg : MemLp H 2 P) :
    (∫ ω, F ω * H ω ∂P)^2 ≤ (∫ ω, F ω^2 ∂P) * (∫ ω, H ω^2 ∂P) := by
  have h := real_inner_mul_inner_self_le (hf.toLp F) (hg.toLp H)
  rw [prodInner,prodInner,prodInner] at h
  simpa only [sq] using h

theorem boundedPow (hf : MemLp F ⊤ P) (n : ℕ) :
    MemLp (fun ω => F ω^n) ⊤ P := by
  induction n with
  | zero => simpa using memLp_const (μ := P) (p := ⊤) (1:ℝ)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.fun_mul hf

theorem intYoung (n : ℕ) (hf : MemLp F ⊤ P) (hh : MemLp H ⊤ P)
    (hn : 0 ≤ᵐ[P] H) :
    ((n:ℝ)+1)*(∫ ω, (F ω^2)^n * H ω ∂P) ≤
      n*(∫ ω, (F ω^2)^(n+1) ∂P) + ∫ ω, H ω^(n+1) ∂P := by
  have hp := boundedPow hf 2
  have hi : Integrable (fun ω => (F ω^2)^n * H ω) P :=
    ((boundedPow hp n).fun_mul (r := ⊤) hh).integrable le_top
  have hj := ((boundedPow hp (n+1)).integrable le_top).const_mul (n:ℝ)
  have hu := (boundedPow hh (n+1)).integrable le_top
  rw [← integral_const_mul,← integral_const_mul,← integral_add hj hu]
  apply integral_mono_ae (hi.const_mul _) (hj.add hu)
  filter_upwards [hn] with ω hh'
  simp only [Pi.add_apply,← mul_assoc]
  exact Prefix.young n (sq_nonneg _) hh'

theorem twoTests (n : ℕ) (hf : MemLp F ⊤ P) (hh : MemLp H ⊤ P)
    (hn : 0 ≤ᵐ[P] H) (hz : (∫ ω, F ω ∂P) = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : Var[F; P] ≤ a * ∫ ω, H ω ∂P)
    (h₂ : Var[fun ω => F ω^(n+1); P] ≤ b * ∫ ω, (F ω^2)^n * H ω ∂P) :
    (∫ ω, (F ω^2)^(n+1) ∂P) ≤ (a+b)^(n+1)*(∫ ω, H ω^(n+1) ∂P) := by
  let c := a+b
  have hc : 0 ≤ c := add_nonneg ha hb
  have hf' := hf.mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)
  have hp (j : ℕ) := (boundedPow hf j).mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)
  rw [variance_eq_sub hf',hz] at h₁
  rw [variance_eq_sub (hp _)] at h₂
  simp only [Pi.pow_apply,zero_pow (by decide : 2 ≠ 0),sub_zero] at h₁ h₂
  have hs := sqMean (hp n) hf'
  have hpow (x : ℝ) (j : ℕ) : (x^j)^2 = (x^2)^j := by rw [← pow_mul,mul_comm j 2,pow_mul]
  simp only [← pow_succ, hpow (F _) n] at hs
  have hi := (boundedPow hh (n+1)).integrable le_top
  have he : (∫ ω, H ω ∂P)^(n+1) ≤ ∫ ω, H ω^(n+1) ∂P :=
    (convexOn_pow (𝕜 := ℝ) (n+1)).map_integral_le (by fun_prop) isClosed_Ici
      hn (hh.integrable le_top) hi
  have hm := intYoung n hf (hh.const_mul c)
    (hn.mono (fun ω hw => mul_nonneg hc hw))
  simp only [mul_left_comm ((F _ ^ 2)^n) c, mul_pow c,integral_const_mul] at hm
  have hv := intYoung n hf (memLp_const (c * ∫ ω, H ω ∂P))
    (P := P) (.of_forall fun _ => mul_nonneg hc (integral_nonneg_of_ae hn))
  simp only [integral_mul_const,integral_const,probReal_univ,one_smul,mul_pow c] at hv
  let X := ∫ ω, (F ω ^ 2) ^ n ∂P
  let Y := ∫ ω, (F ω ^ 2) ^ (n+1) ∂P
  let Z := ∫ ω, (F ω ^ 2) ^ n * H ω ∂P
  let R := c^(n+1) * (∫ ω, H ω^(n+1) ∂P)
  have hX : 0 ≤ X := integral_nonneg fun ω => pow_nonneg (sq_nonneg _) _
  have hR : 0 ≤ R := mul_nonneg (by positivity) (integral_nonneg_of_ae
    (hn.mono (fun _ h => pow_nonneg h _)))
  have hs' : Y ≤ b * Z + X * (a * ∫ ω, H ω ∂P) := by
    have h := hs.trans (mul_le_mul_of_nonneg_left h₁ hX)
    simp only [hpow (F _) (n+1)] at h₂
    unfold X Y Z
    linarith only [h,h₂]
  rcases hc.eq_or_lt with h|h
  · have ha' : a = 0 := by unfold c at h; linarith
    have hb' : b = 0 := by unfold c at h; linarith
    rw [ha',hb',zero_mul,zero_mul,mul_zero,add_zero] at hs'
    exact hs'.trans hR
  have hv' := hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
    (pow_nonneg hc (n+1))))
  change Y ≤ R
  apply le_of_mul_le_mul_left _ h
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hm hb)
    (mul_le_mul_of_nonneg_left hv' ha)
  have hout := mul_le_mul_of_nonneg_left hs' (show 0 ≤ ((n:ℝ)+1)*c by positivity)
  dsimp only [Y,X,Z,R,c] at hsum hout ⊢
  linarith only [hsum,hout]

theorem windows {d : ℕ → ℝ} {A B C : ℝ} (ha : 0 ≤ A) (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, d i ≤ B)
    (hC : 1 ≤ C) (h : ∀ i : ℕ, d i ^ 2 ≤ A * C ^ i * d (i+2)) (i : ℕ) :
    d i ≤ A * C ^ 2 * C ^ i := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  let v := fun i => d i / C ^ i
  have hn (i) : 0 ≤ v i := div_nonneg (hd i) (pow_nonneg hc.le i)
  have hb : BddAbove (range v) := ⟨B,forall_mem_range.mpr fun j =>
    (div_le_self (hd j) (one_le_pow₀ hC)).trans (hu _)⟩
  let S := ⨆ j, v j
  have hS : S ≤ A*C^2 := by
    by_contra! hS
    have hp : 0 < S := lt_of_le_of_lt (by positivity) hS
    have hf (j : ℕ) : v j ^ 2 ≤ A*C^2*S := by
      have hstep : v j ^ 2 ≤ A*C^2*v (j+2) := by
        unfold v
        rw [pow_add]
        field_simp
        simpa only [mul_assoc,mul_left_comm,mul_comm] using h j
      exact hstep.trans (mul_le_mul_of_nonneg_left (le_ciSup hb (j+2)) (by positivity))
    have hle : S ≤ √(A*C^2*S) := ciSup_le fun j => Real.le_sqrt_of_sq_le (hf j)
    exact (not_lt.mpr hle) ((Real.sqrt_lt (by positivity) hp.le).2
      (by rw [sq S]; exact mul_lt_mul_of_pos_right hS hp))
  exact (div_le_iff₀ (pow_pos hc i)).mp ((le_ciSup hb i).trans hS)

end
end SKSharp.Power
