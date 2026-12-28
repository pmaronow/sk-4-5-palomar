module
public import Retained

@[expose] public section

open SKUpper Filter
namespace SKSharp
noncomputable section

theorem prepare {β : ℝ} (hβ : 1 < β) (J : Core β) {M : ℝ} (hm : ShapeBound M)
    {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
        Design D J (tileLeft J L) B M L (1/b^11) R ∧
        64*L*B*A*R^2 < r^3 ∧ 1/b^11*L ≤ r ∧ L^2 ≤ r ∧ 2 ≤ n := by
  obtain ⟨B,hB,hl,hp,hw⟩ := designConstants J M A
  refine ⟨B,hA.trans_le hB,?_⟩
  have hδ : Tendsto (fun b : ℝ => 10*M*(1/b^11)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      (tendsto_pow_atTop (by decide : 11 ≠ 0))).const_mul (10*M)
  have hbudget : Tendsto (fun b : ℝ => 64*B*A/b^2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [eventually_ge_atTop (1:ℝ),hδ.eventually_lt_const J.positive,
    hbudget.eventually_lt_const zero_lt_one] with b hb hd hba
  have hb' := zero_lt_one.trans_le hb
  have hL : Tendsto (fun n => radius n*b^4) atTop (nhds 0) := by
    simpa using smallRadius.mul_const (b^4)
  have hR : Tendsto (fun n => radius n/b^3) atTop (nhds 0) := by
    simpa using smallRadius.div_const (b^3)
  have hS : Tendsto (fun n => (radius n^4/b^10)/β) atTop (nhds 0) := by
    simpa [Pi.div_def] using ((smallRadius.pow 4).div_const (b^10)).div tendsto_const_nhds
      (zero_lt_one.trans hβ).ne'
  have hsize : Tendsto (fun n => radius n*b^8) atTop (nhds 0) := by
    simpa using smallRadius.mul_const (b^8)
  filter_upwards [eventually_ge_atTop (2:ℕ),hS.eventually_lt_const J.mass,
    hL.eventually_lt_const (by positivity : 0 < 1/b^11),
    hL.eventually_lt_const (div_pos (sub_pos.mpr J.width) (by norm_num : (0:ℝ) < 6)),
    hR.eventually_lt_const (sub_pos.mpr J.interior),
    hsize.eventually_lt_const zero_lt_one] with n hn hfloor hheight htile htop hsq
  dsimp only
  intro D _ hDβ _ hDs
  have hr := radius_pos (show 0 < n by omega)
  refine ⟨⟨hDβ,tiles J (by positivity) (by linarith),hm,hDs.trans_le hfloor.le,
    by positivity,by linarith,hheight.le,hd.le,hl,hp,hw⟩,?_,?_,?_,hn⟩
  · calc
      64*(radius n*b^4)*B*A*(radius n/b^3)^2 = radius n^3*(64*B*A/b^2) := by
        field_simp
      _ < radius n^3 := mul_lt_of_lt_one_right (by positivity) hba
  · calc
      1/b^11*(radius n*b^4) = radius n*(b^4/b^11) := by ring
      _ ≤ radius n := mul_le_of_le_one_right hr.le
        ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hb (by decide)))
  · calc
      (radius n*b^4)^2 = radius n*(radius n*b^8) := by ring
      _ ≤ radius n := mul_le_of_le_one_right hr.le hsq.le

end
end SKSharp
