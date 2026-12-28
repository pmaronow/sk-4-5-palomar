module
public import EnergyThermalUpperScale
public import UEarlyTimeSplit

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Path SKSharp.BudgetScale SKSharp.UpperFlank
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def upperStemConstant (β C Q B P R v : ℝ) : ℝ :=
  (3*C)*Q*(√B/v+2*β*√R)+(2*(3*C))*√(4320*√P/v^2)

theorem upperStemConstant_rate {β C Q B P R v z M ell : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C) (hQ : 0 < Q) (hB : 0 ≤ B) (_hP : 0 ≤ P) (hR : 0 ≤ R)
    (hv : 0 < v) (hz : 0 < z) (hz₁ : z ≤ 1) (hM : 0 < M) (hM' : M ≤ β^2/z^302)
    (hE : 0 ≤ ell) (hE' : ell ≤ z⁻¹) :
    let η := Q*z^40
    let L := (z^40)⁻¹
    (3*C)*η*√(L*(B*ell^2/(M*v^2))+4*(R/L^(10-1:ℕ)))+(2*(3*C))*√(4320*√P/(M*v^2)) ≤
      upperStemConstant β C Q B P R v/√M := by
  intro η L
  have hL : 0 < L := by unfold L; positivity
  have hη : 0 < η := by unfold η; positivity
  have hLog : z^20*ell ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hE' (pow_nonneg hz.le 20)).trans ?_
    rw [show (20:ℕ)=19+1 by norm_num,pow_add,pow_one,mul_assoc,mul_inv_cancel₀ hz.ne',mul_one]
    exact pow_le_one₀ hz.le hz₁
  have hOne : √(L*(B*ell^2/(M*v^2))) = z^20*ell*(√B/(v*√M))/z^40 := by
    rw [Real.sqrt_mul hL.le,Real.sqrt_div (by positivity : 0 ≤ B*ell^2),
      Real.sqrt_mul hB,Real.sqrt_sq hE,Real.sqrt_mul hM.le,Real.sqrt_sq hv.le]
    unfold L
    rw [Real.sqrt_inv,show z^40=(z^20)^2 by ring,Real.sqrt_sq (pow_nonneg hz.le _)]
    field_simp [hz.ne',hv.ne',(Real.sqrt_pos.mpr hM).ne']
  have hSpill : √(4*(R/L^(10-1:ℕ))) = 2*√R*z^180 := by
    have he : 4*(R/L^(10-1:ℕ)) = 4*R*(z^180)^2 := by
      unfold L
      rw [inv_pow,div_inv_eq_mul,← pow_mul,← pow_mul]
      norm_num
      ring
    rw [he,Real.sqrt_mul (by positivity : 0 ≤ 4*R),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      Real.sqrt_sq (pow_nonneg hz.le _),show √(4:ℝ)=2 by norm_num]
  have hMsqrt : √M ≤ β/z^151 := by
    have h := Real.sqrt_le_sqrt hM'
    rw [Real.sqrt_div (sq_nonneg β),Real.sqrt_sq hβ.le,show z^302=(z^151)^2 by ring,
      Real.sqrt_sq (pow_nonneg hz.le _)] at h
    exact h
  have hZ : z^220*√M ≤ β := by
    calc
      _ ≤ z^220*(β/z^151) := mul_le_mul_of_nonneg_left hMsqrt (pow_nonneg hz.le _)
      _ = β*z^69 := by rw [show (220:ℕ)=69+151 by norm_num,pow_add]; field_simp [hz.ne']
      _ ≤ _ := mul_le_of_le_one_right hβ.le (pow_le_one₀ hz.le hz₁)
  have hNear₁ : η*√(L*(B*ell^2/(M*v^2))) ≤ Q*(√B/v)/√M := by
    rw [hOne]
    calc
      _ = (Q*(√B/v)/√M)*(z^20*ell) := by unfold η; field_simp [hz.ne',hv.ne']
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hLog
  have hNear₂ : η*√(4*(R/L^(10-1:ℕ))) ≤ (Q*(2*β*√R))/√M := by
    rw [hSpill]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hM)).mpr
    calc
      _ = (2*Q*√R)*(z^220*√M) := by unfold η; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hZ (by positivity)).trans_eq (by ring)
  have hNear : η*√(L*(B*ell^2/(M*v^2))+4*(R/L^(10-1:ℕ))) ≤
      Q*(√B/v+2*β*√R)/√M := by
    have he : η*(√(L*(B*ell^2/(M*v^2)))+√(4*(R/L^(10-1:ℕ)))) =
        η*√(L*(B*ell^2/(M*v^2)))+η*√(4*(R/L^(10-1:ℕ))) := by ring
    have hSub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a+b) ≤ √a+√b := by
      refine (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr ?_
      nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    exact ((mul_le_mul_of_nonneg_left (hSub _ _ (by positivity) (by positivity)) hη.le).trans_eq he).trans
      ((add_le_add hNear₁ hNear₂).trans_eq (by ring))
  have hFar : √(4320*√P/(M*v^2))=√(4320*√P/v^2)/√M := by
    rw [show 4320*√P/(M*v^2)=(4320*√P/v^2)/M by ring,Real.sqrt_div (by positivity : 0 ≤ 4320*√P/v^2)]
  rw [hFar]
  unfold upperStemConstant
  calc
    _ = (3*C)*(η*√(L*(B*ell^2/(M*v^2))+4*(R/L^(10-1:ℕ))))+
        (2*(3*C))*(√(4320*√P/v^2)/√M) := by ring
    _ ≤ (3*C)*(Q*(√B/v+2*β*√R)/√M) +
        (2*(3*C))*(√(4320*√P/v^2)/√M) :=
      add_le_add (mul_le_mul_of_nonneg_left hNear (by positivity)) le_rfl
    _ = _ := by ring

theorem short_weighted_clock_root_upper (D : Trial) {n : ℕ} (hn : 0 < n) {A β : ℝ}
    (hN : D.N=n) (hβ : D.β=β) (hA : D.ρ/hardStart n=A) (hA' : A ≤ (root n)⁻¹) :
    clockMass D.N D.β D.ρ ≤ β^2/(root n)^302 := by
  let z := root n
  have hz := root_pos hn
  have hz₁ := root_le hn
  rw [short_weighted_clock D hn hN hβ hA,← root_pow n,← pow_mul]
  change β^2*A/z^300 ≤ β^2/z^302
  calc
    _ ≤ β^2*z⁻¹/z^300 := by gcongr
    _ = β^2/z^301 := by
      rw [show z^301=z^300*z by ring,div_mul_eq_div_div]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hz 302)
      (pow_le_pow_of_le_one hz.le hz₁ (by norm_num))

end
end SKSharp.Energy
