module
public import DelayWeight

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Delay
noncomputable section

variable {Ω : Type*} {m l m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F G W X : Ω → ℝ} {n : ℕ} {a B δ : ℝ}

omit [IsProbabilityMeasure P] in
lemma normalize {B : ℝ} (hb : 0 < B)
    (hf : (∫ ω, |F ω|^(n+2) ∂P) ≤ B^(n+2)) :
    (∫ ω, |B⁻¹ * F ω|^(n+2) ∂P) ≤ 1 := by
  simp only [abs_mul, abs_of_pos (inv_pos.mpr hb),mul_pow,inv_pow,integral_const_mul]
  exact (inv_mul_le_iff₀ (pow_pos hb _)).mpr (by rwa [mul_one])

lemma Dual.pair (d : Dual P n X) (hf : MemLp F ⊤ P) (hδ : 0 < δ)
    (he : (∫ ω, |F ω|^(n+2) ∂P) ≤ δ^(n+2)) :
    |∫ ω, F ω * X ω^(n+1) ∂P| ≤ 2 * δ := by
  have h := normalize hδ he
  let Z := fun ω => δ⁻¹ * F ω
  have hz : MemLp Z ⊤ P := hf.const_mul _
  have ha := (Power.boundedPow hz.norm (n+2)).integrable le_top
  simp only [Real.norm_eq_abs] at ha
  have hb := (Power.boundedPow d.bounded (n+2)).integrable le_top
  have hj := (bounded_mul hz (Power.boundedPow d.bounded (n+1))).integrable le_top
  have hu : |∫ ω, Z ω * X ω^(n+1) ∂P| ≤ 1+1 := by
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans ?_ (add_le_add h d.norm)
    rw [← integral_add ha hb]
    apply integral_mono_ae hj.abs (ha.add hb)
    filter_upwards [d.positive] with ω hw
    change |Z ω * X ω^(n+1)| ≤ |Z ω|^(n+2) + X ω^(n+2)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hw _)]
    rcases le_total |Z ω| (X ω) with ho|ho
    · exact (mul_le_mul_of_nonneg_right ho (pow_nonneg hw _)).trans
        (by rw [← pow_succ']; exact le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw ho _) (abs_nonneg _)).trans
      (by rw [← pow_succ']; exact le_add_of_nonneg_right (by positivity))
  simp only [Z,mul_assoc,integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ)] at hu
  rw [inv_mul_le_iff₀ hδ] at hu
  linarith only [hu]

lemma Dual.atLevel (d : Dual P n W) (hm : m ≤ m₀) : Dual P n (root P m n W) :=
  ⟨d.root_bounded hm, (d.conditional m).mono fun _ h => h.1, d.price_le_one hm⟩

lemma Dual.move_unit (d : Dual P n W) (hlm : l ≤ m) (hm : m ≤ m₀)
    (hf : MemLp F ⊤ P) (hn : (∫ ω, |F ω|^(n+2) ∂P) ≤ 1) (ha : 0 ≤ a) :
    a * |∫ ω, F ω * (root P m n W ω^(n+1) - root P l n W ω^(n+1)) ∂P| ≤
      3 * a^2 + ((n:ℝ)+1)^3 * (price P m n W - price P l n W) := by
  have hl := hlm.trans hm
  have ht := (Power.boundedPow hf.norm (n+2)).integrable le_top
  simp only [Real.norm_eq_abs] at ht
  have hx := (Power.boundedPow (d.root_bounded hm) (n+2)).integrable le_top
  have hy := (Power.boundedPow (d.root_bounded hl) (n+2)).integrable le_top
  have hu := ((ht.add hx).add hy).const_mul (a^2)
  have hv := (d.expected hlm hm).1.const_mul (((n:ℝ)+1)^2)
  have hi := (bounded_mul hf ((Power.boundedPow (d.root_bounded hm) (n+1)).sub
    (Power.boundedPow (d.root_bounded hl) (n+1)))).integrable le_top
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ha).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono_ae (hi.abs.const_mul a) (hu.add hv) ?_).trans ?_
  · filter_upwards [d.conditional m,d.conditional l] with ω h₁ h₂
    exact test n h₁.1 h₂.1 (F ω) ha
  · rw [integral_add' hu hv,integral_const_mul,integral_const_mul,
      integral_add' (ht.add hx) hy, integral_add' ht hx,(d.expected hlm hm).2]
    have hp := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hn (d.price_le_one hm)) (d.price_le_one hl)) (sq_nonneg a)
    unfold price at hp ⊢
    linarith only [hp]

lemma Dual.move (d : Dual P n W) (hlm : l ≤ m) (hm : m ≤ m₀)
    (hf : MemLp F ⊤ P) (hb : 0 < B) (hn : (∫ ω, |F ω|^(n+2) ∂P) ≤ B^(n+2))
    (ha : 0 < a) :
    |∫ ω, F ω * (root P m n W ω^(n+1) - root P l n W ω^(n+1)) ∂P| ≤
      3 * a * B + ((n:ℝ)+1)^3 * B / a * (price P m n W - price P l n W) := by
  have hh := d.move_unit hlm hm (hf.const_mul _) (normalize hb hn) ha.le
  simp only [mul_assoc B⁻¹,integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr hb)] at hh
  rw [mul_left_comm, inv_mul_le_iff₀ hb] at hh
  apply le_of_mul_le_mul_left _ ha
  exact hh.trans (le_of_eq (by field_simp))

end
end SKSharp.Delay
