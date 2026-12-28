module
public import KTrialStability

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SKUpper
open scoped Topology

namespace SKSharp.LowerTruncation
noncomputable section

def parameter (n : ℕ) : ℝ := radius n ^ (1/64:ℝ)

theorem parameter_pos {n : ℕ} (hn : 0 < n) : 0 < parameter n :=
  Real.rpow_pos_of_pos (radius_pos hn) _

theorem parameter_le {n : ℕ} (hn : 0 < n) : parameter n ≤ 1 :=
  Real.rpow_le_one (radius_pos hn).le (radius_le hn) (by norm_num)

theorem parameter_tendsto : Tendsto parameter atTop (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const (0:ℝ) (1/64:ℝ) (Or.inr (by norm_num))).tendsto.comp smallRadius
  change Tendsto (fun n : ℕ => radius n ^ (1/64:ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def,Real.zero_rpow (by norm_num : (1/64:ℝ) ≠ 0)] using h

theorem parameter_pow (n : ℕ) : parameter n ^ 64 = radius n := by
  unfold parameter
  rw [← Real.rpow_mul_natCast (show 0 ≤ radius n from Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  norm_num

theorem parameter_sqrt (n : ℕ) : parameter n ^ 32 = Real.sqrt (radius n) := by
  rw [← parameter_pow n,show (64:ℕ)=32*2 by norm_num,pow_mul,Real.sqrt_sq (by
    unfold parameter
    positivity)]

theorem parameter_mass {D : Trial} {n : ℕ} (hn : 0 < n) (hN : D.N = n)
    (hρ : D.ρ = radius n^2) :
    clockMass D.N D.β D.ρ = D.β^2/(parameter n)^192 := by
  have hr := radius_pos hn
  have hp := parameter_pos hn
  have hs : (n:ℝ) = (radius n^5)⁻¹ := by rw [radius_five,inv_inv]
  unfold clockMass fieldSpeed
  rw [hN,hρ,hs]
  have he : (parameter n)^192 = radius n^3 := by
    rw [show (192:ℕ) = 64*3 by norm_num,pow_mul,parameter_pow]
  rw [he]
  field_simp

def meshDepth (p : ℕ) (t : ℝ) : ℕ := (512*p)*⌈t⁻¹⌉₊

theorem meshDepth_bound {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (p : ℕ) :
    ((meshDepth p t : ℕ):ℝ)+2 ≤ (1024*(p:ℝ)+2)/t := by
  have hi : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht₁
  have h := (Nat.ceil_lt_add_one (inv_nonneg.mpr ht.le)).le
  have hc : ((⌈t⁻¹⌉₊ : ℕ):ℝ) ≤ 2*t⁻¹ := by linarith only [h,hi]
  have hj : ((meshDepth p t : ℕ):ℝ) ≤ (1024*(p:ℝ))*t⁻¹ := by
    unfold meshDepth
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (512:ℝ)*(p:ℝ) by positivity)]
  rw [div_eq_mul_inv,add_mul]
  nlinarith only [hj,hi]

theorem meshDepth_decay {t : ℝ} (ht : 0 < t) (p : ℕ) :
    (2:ℝ)^(meshDepth p t) ≥ t⁻¹^(512*p) := by
  have hc : t⁻¹ ≤ ((⌈t⁻¹⌉₊ : ℕ):ℝ) := Nat.le_ceil _
  have h₂ {m : ℕ} : (m:ℝ) ≤ (2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ihm =>
      have h := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=m)
      rw [Nat.cast_succ,pow_succ]
      linarith only [ihm,h]
  rw [meshDepth,mul_comm (512*p) ⌈t⁻¹⌉₊,pow_mul]
  exact pow_le_pow_left₀ (inv_nonneg.mpr ht.le) (hc.trans h₂) _

theorem window_scale_factor {β κ V B d t : ℝ} {z e : ℕ}
    (hβ : 0 < β) (hκ : 0 < κ) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hd : t^32 ≤ d) (he : e+z ≤ 127) :
    (t⁻¹*(432/((β^2/t^192)*(κ*(d/2))^2))*(V/t^32))*(B*d/t^z) ≤
      (1728*V*B/(β^2*κ^2))*t^e := by
  have hd' := (pow_pos ht 32).trans_le hd
  let C := 1728*V*B/(β^2*κ^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have heq : (t⁻¹*(432/((β^2/t^192)*(κ*(d/2))^2))*(V/t^32))*(B*d/t^z) =
      C*(t^192/(d*t^(z+33))) := by
    unfold C
    rw [pow_add]
    field_simp
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ hC
  apply (div_le_iff₀ (by positivity : 0 < d*t^(z+33))).mpr
  calc
    t^192 ≤ t^(e+(32+(z+33))) :=
      pow_le_pow_of_le_one ht.le ht₁ (by omega)
    _ = t^e*(t^32*t^(z+33)) := by rw [pow_add t e,pow_add t 32]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)

end
end SKSharp.LowerTruncation
