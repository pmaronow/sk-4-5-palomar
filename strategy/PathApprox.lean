module
public import PathLp

@[expose] public section

open MeasureTheory
namespace SKSharp.MomentBound
noncomputable section

variable {Ω : Type*} {l m m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F G H : Ω → ℝ} {p j n : ℕ} {B δ : ℝ}

omit [IsProbabilityMeasure P] in
lemma ae (hf : MomentBound P p F B) (h : F =ᵐ[P] G) : MomentBound P p G B := by
  refine ⟨hf.bounded.ae_eq h,hf.nonneg,(integral_congr_ae ?_).trans_le hf.bound⟩
  filter_upwards [h] with ω hw
  rw [hw]

lemma approximate (hf : MomentBound P (2*((j+1)*p)) F B)
    (hd : MomentBound P (2*((j+1)*p)) (F-G) δ) (hp : 0 < p) :
    MomentBound P p (fun ω => |G ω|^(j+1)) ((B+δ)^(j+1)) ∧
    MomentBound P p (fun ω => |F ω|^(j+1) - |G ω|^(j+1))
      ((j+1:ℝ)*δ*(B+δ)^j) := by
  have hk : 0 < 2*((j+1)*p) := by positivity
  have hg := hf.sub hd hk
  rw [sub_sub_cancel] at hg
  have ha := hf.abs.add hd.abs hk
  have he := hd.lower (show 2*p ≤ 2*((j+1)*p) by rw [add_mul,one_mul]; omega)
  have hb := ha.lower (show j*(2*p) ≤ 2*((j+1)*p) by
    rw [add_mul,one_mul,mul_add,mul_left_comm j 2]; omega)
  refine ⟨(hg.abs.lower (by omega)).power,?_⟩
  refine (((he.scale ((j:ℝ)+1)).mul hb.power).enlarge (le_of_eq (by
    rw [abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1)]))).mono ?_ (.of_forall fun ω => ?_)
  · exact ((Power.boundedPow hf.bounded.abs (j+1)).sub
      (Power.boundedPow hg.bounded.abs (j+1))).aestronglyMeasurable
  simp only [Pi.sub_apply,Pi.add_apply,abs_mul,abs_pow,
    abs_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity),
    abs_of_nonneg (show 0 ≤ |F ω| + |F ω - G ω| by positivity)]
  refine (Delay.difference_upper _ (abs_nonneg _) (abs_nonneg _)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by positivity))
      (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) ?_ _) (by positivity) (by positivity))
  exact max_le (le_add_of_nonneg_right (abs_nonneg _))
    (by linarith only [neg_le_abs (|F ω|-|G ω|),abs_abs_sub_abs_le_abs_sub (F ω) (G ω)])

theorem near (hf : MomentBound P (2*((j+1)*(n+2))) F B)
    (hd : MomentBound P (2*((j+1)*(n+2))) (F-G) δ)
    (hg : StronglyMeasurable[m] G) (hh : H =ᵐ[P] P[fun ω => |F ω|^(j+1)|l]) :
    Delay.Near P n (fun ω => |F ω|^(j+1)) H ((B+δ)^(j+1))
      ((j+1:ℝ)*δ*(B+δ)^j) l m := by
  obtain ⟨hm,he⟩ := approximate hf hd (by omega)
  refine ⟨Power.boundedPow hf.bounded.abs _,hh,_,hm.bounded,?_,hm.bound,he.bound⟩
  let _ : MeasurableSpace Ω := m
  exact (hg.measurable.abs.pow_const (j+1)).stronglyMeasurable

end
end SKSharp.MomentBound
