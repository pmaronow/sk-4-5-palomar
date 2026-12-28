module
public import UActualWidth
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

namespace SKSharp
noncomputable section

private def powerProduct (c r a x e₀ e₁ e₂ e₃ : ℝ) :=
  c^e₀ * r^e₁ * a^e₂ * x^e₃

private theorem powerProduct_pos {c r a x : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ha : 0 < a) (hx : 0 < x) (e₀ e₁ e₂ e₃ : ℝ) :
    0 < powerProduct c r a x e₀ e₁ e₂ e₃ := by
  unfold powerProduct
  positivity

private theorem powerProduct_mul {c r a x : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ha : 0 < a) (hx : 0 < x) (e₀ e₁ e₂ e₃ f₀ f₁ f₂ f₃ : ℝ) :
    powerProduct c r a x e₀ e₁ e₂ e₃ * powerProduct c r a x f₀ f₁ f₂ f₃ =
      powerProduct c r a x (e₀+f₀) (e₁+f₁) (e₂+f₂) (e₃+f₃) := by
  unfold powerProduct
  rw [Real.rpow_add hc,Real.rpow_add hr,Real.rpow_add ha,Real.rpow_add hx]
  ring

private theorem powerProduct_rpow {c r a x : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ha : 0 < a) (hx : 0 < x) (e₀ e₁ e₂ e₃ p : ℝ) :
    (powerProduct c r a x e₀ e₁ e₂ e₃)^p =
      powerProduct c r a x (e₀*p) (e₁*p) (e₂*p) (e₃*p) := by
  unfold powerProduct
  simp only [Real.mul_rpow (show 0 ≤ c^e₀ * r^e₁ * a^e₂ by positivity)
        (Real.rpow_nonneg hx.le _),
    Real.mul_rpow (show 0 ≤ c^e₀ * r^e₁ by positivity) (Real.rpow_nonneg ha.le _),
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hc.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul ha.le, ← Real.rpow_mul hx.le]

private theorem powerProduct_bound {c r a x d e₀ e₁ e₂ e₃ : ℝ}
    (hc : 1 ≤ c) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hA : a ≤ r^(-d)) (hc' : e₀ ≤ 3) (ha' : 0 ≤ e₂)
    (hr' : (4+1/100:ℝ) ≤ e₁-d*e₂) (hx' : e₃ ≤ 2/9) :
    powerProduct c r a x e₀ e₁ e₂ e₃ ≤ c^3 * (r^(4+1/100:ℝ) * x^(2/9:ℝ)) := by
  have hA' := Real.rpow_le_rpow (zero_lt_one.trans_le ha).le hA ha'
  rw [← Real.rpow_mul hr₀.le] at hA'
  unfold powerProduct
  calc
    _ ≤ c^(3:ℝ) * r^e₁ * r^(-d*e₂) * x^(2/9:ℝ) := by gcongr
    _ = c^(3:ℝ) * (r^(e₁-d*e₂) * x^(2/9:ℝ)) := by
      rw [sub_eq_add_neg,neg_mul,Real.rpow_add hr₀]
      ring
    _ ≤ _ := by
      rw [show c^(3:ℝ) = c^(3:ℕ) by norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ hr') (by positivity)) (by positivity)

theorem farShellPowerLedger {c r a x M v Δ j b D : ℝ}
    (hc : 1 ≤ c) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hA : a ≤ r^(-(6/5:ℝ)))
    (hM : r^(-(3:ℝ))*a ≤ M) (hv : r^(4/5:ℝ)/c ≤ v)
    (hΔ : 0 ≤ Δ) (hj : 0 ≤ j) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hWidth : Δ ≤ c*(r^2/a*x)^(1/5:ℝ)) (hRadius : j ≤ c*(r^2/a*x)^(1/5:ℝ))
    (hDef : D ≤ c*(r^2/a*x))
    (hEarly : a ≤ r^(-(7/20:ℝ)) → b ≤ c*r*a^(-(253/250:ℝ)))
    (hLate : r^(-(7/20:ℝ)) < a → b ≤ c*r^(15:ℝ)) :
    let ρ := r^2*a
    let pref := ρ*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))
    let B := c^3*(r^(4+1/100:ℝ)*x^(2/9:ℝ))
    ρ*(M*v)⁻¹ ≤ B ∧
    pref*(v*D)^(2/9:ℝ) ≤ B ∧
    pref*(M⁻¹)^(2/9:ℝ) ≤ B ∧
    pref*(Δ/(M*v))^(2/9:ℝ) ≤ B ∧
    pref*(ρ*b*Real.sqrt (2*v))^(2/9:ℝ) ≤ 2*B ∧
    ρ*M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ) ≤ B := by
  let ρ := r^2*a
  let pref := ρ*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))
  let B := c^3*(r^(4+1/100:ℝ)*x^(2/9:ℝ))
  let Q := powerProduct c r a x
  have hc0 := zero_lt_one.trans_le hc
  have ha0 := zero_lt_one.trans_le ha
  have hx0 := zero_lt_one.trans_le hx
  have hpos := powerProduct_pos hc0 hr ha0 hx0
  have hm := powerProduct_mul hc0 hr ha0 hx0
  have hp := powerProduct_rpow hc0 hr ha0 hx0
  have hbound {d e₀ e₁ e₂ e₃ : ℝ} (hA : a ≤ r^(-d)) (hc' : e₀ ≤ 3) (ha' : 0 ≤ e₂)
      (hr' : (4+1/100:ℝ) ≤ e₁-d*e₂) (hx' : e₃ ≤ 2/9) : Q e₀ e₁ e₂ e₃ ≤ B :=
    powerProduct_bound hc hr hr₁ ha hx hA hc' ha' hr' hx'
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρQ : ρ = Q 0 2 1 0 := by simp [Q,powerProduct,ρ]
  have hM' : Q 0 (-3) 1 0 ≤ M := by simpa [Q,powerProduct] using hM
  have hv' : Q (-1) (4/5) 0 0 ≤ v := by
    simpa [Q,powerProduct,Real.rpow_neg_one,div_eq_mul_inv,mul_comm] using hv
  have hM0 := (hpos 0 (-3) 1 0).trans_le hM'
  have hv0 := (hpos (-1) (4/5) 0 0).trans_le hv'
  have hW : c*(r^2/a*x)^(1/5:ℝ) = Q 1 (2/5) (-(1/5)) (1/5) := by
    have hcQ : c = Q 1 0 0 0 := by simp [Q,powerProduct]
    have hbQ : r^2/a*x = Q 0 2 (-1) 1 := by
      simp [Q,powerProduct,Real.rpow_neg_one,div_eq_mul_inv]
    rw [hcQ,hbQ]
    simp only [Q,hp,hm]
    norm_num
  have hD' : D ≤ Q 1 2 (-1) 1 := by
    simpa [Q,powerProduct,Real.rpow_neg_one,div_eq_mul_inv,mul_assoc] using hDef
  have hΔ' := hWidth.trans_eq hW
  have hj' := hRadius.trans_eq hW
  have hMF (p : ℝ) (hp0 : p ≤ 0) : M^p ≤ (Q 0 (-3) 1 0)^p :=
    Real.rpow_le_rpow_of_nonpos (hpos 0 (-3) 1 0) hM' hp0
  have hVF (p : ℝ) (hp0 : p ≤ 0) : v^p ≤ (Q (-1) (4/5) 0 0)^p :=
    Real.rpow_le_rpow_of_nonpos (hpos (-1) (4/5) 0 0) hv' hp0
  have hRow {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
      (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
      ρ*a₁*a₂*a₃ ≤ ρ*b₁*b₂*b₃ :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hρ.le) h₂ ha₂
      (mul_nonneg hρ.le (ha₁.trans h₁))) h₃ ha₃
      (mul_nonneg (mul_nonneg hρ.le (ha₁.trans h₁)) (ha₂.trans h₂))
  have hN : ρ*(M*v)⁻¹ ≤ B := by
    rw [mul_inv, ← Real.rpow_neg_one M, ← Real.rpow_neg_one v]
    calc
      _ ≤ ρ*(Q 0 (-3) 1 0)^(-1:ℝ)*(Q (-1) (4/5) 0 0)^(-1:ℝ) := by
        rw [mul_assoc ρ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hMF (-1) (by norm_num)) (hVF (-1) (by norm_num))
            (by positivity) (hpos 0 (-3) 1 0 |> le_of_lt |> fun h => Real.rpow_nonneg h _)) hρ.le
      _ = Q 1 (21/5) 0 0 := by simp only [hρQ,Q,hp,hm]; norm_num
      _ ≤ B := hbound hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPD : pref*(v*D)^(2/9:ℝ) ≤ B := by
    calc
      _ = ρ*M^(-(2/3:ℝ))*v^(-(1/3:ℝ))*D^(2/9:ℝ) := by
        unfold pref
        rw [Real.mul_rpow hv0.le hD,
          show (-(1/3:ℝ)) = -(5/9:ℝ) + (2/9:ℝ) by norm_num,Real.rpow_add hv0]
        ring
      _ ≤ ρ*(Q 0 (-3) 1 0)^(-(2/3:ℝ))*(Q (-1) (4/5) 0 0)^(-(1/3:ℝ)) *
          (Q 1 2 (-1) 1)^(2/9:ℝ) :=
        hRow (hMF _ (by norm_num)) (hVF _ (by norm_num))
          (Real.rpow_le_rpow hD hD' (by norm_num)) (by positivity) (by positivity) (by positivity)
      _ = Q (5/9) (188/45) (1/9) (2/9) := by simp only [hρQ,Q,hp,hm]; norm_num
      _ ≤ B := hbound hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPM : pref*(M⁻¹)^(2/9:ℝ) ≤ B := by
    calc
      _ = ρ*M^(-(8/9:ℝ))*v^(-(5/9:ℝ)) := by
        unfold pref
        rw [Real.inv_rpow hM0.le,← Real.rpow_neg hM0.le,
          show (-(8/9:ℝ)) = -(2/3:ℝ) + -(2/9:ℝ) by norm_num,Real.rpow_add hM0]
        ring
      _ ≤ ρ * (Q 0 (-3) 1 0)^(-(8/9:ℝ)) * (Q (-1) (4/5) 0 0)^(-(5/9:ℝ)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hMF (-(8/9)) (by norm_num)) hρ.le)
          (hVF (-(5/9)) (by norm_num)) (by positivity)
          (mul_nonneg hρ.le (Real.rpow_nonneg (hpos 0 (-3) 1 0).le _))
      _ = Q (5/9) (38/9) (1/9) 0 := by simp only [hρQ,Q,hp,hm]; norm_num
      _ ≤ B := hbound hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPΔ : pref*(Δ/(M*v))^(2/9:ℝ) ≤ B := by
    calc
      _ = ρ*M^(-(8/9:ℝ))*v^(-(7/9:ℝ))*Δ^(2/9:ℝ) := by
        unfold pref
        rw [Real.div_rpow hΔ (mul_nonneg hM0.le hv0.le), Real.mul_rpow hM0.le hv0.le,
          div_eq_mul_inv (Δ^(2/9:ℝ)) (M^(2/9:ℝ)*v^(2/9:ℝ)),
          mul_inv, ← Real.rpow_neg hM0.le, ← Real.rpow_neg hv0.le]
        rw [show (-(8/9:ℝ)) = -(2/3:ℝ) + -(2/9:ℝ) by norm_num,
          show (-(7/9:ℝ)) = -(5/9:ℝ) + -(2/9:ℝ) by norm_num,
          Real.rpow_add hM0,Real.rpow_add hv0]
        ring
      _ ≤ ρ*(Q 0 (-3) 1 0)^(-(8/9:ℝ))*(Q (-1) (4/5) 0 0)^(-(7/9:ℝ)) *
          (Q 1 (2/5) (-(1/5)) (1/5))^(2/9:ℝ) :=
        hRow (hMF _ (by norm_num)) (hVF _ (by norm_num))
          (Real.rpow_le_rpow hΔ hΔ' (by norm_num)) (by positivity) (by positivity) (by positivity)
      _ = Q 1 (62/15) (1/15) (2/45) := by simp only [hρQ,Q,hp,hm]; norm_num
      _ ≤ B := hbound hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPb : pref*(ρ*b*Real.sqrt (2*v))^(2/9:ℝ) ≤ 2*B := by
    have he : pref*(ρ*b*Real.sqrt (2*v))^(2/9:ℝ) =
        (2:ℝ)^(1/9:ℝ)*(ρ*M^(-(2/3:ℝ))*v^(-(4/9:ℝ))*(ρ*b)^(2/9:ℝ)) := by
      unfold pref
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity : 0 ≤ 2*v),
        show (1/2:ℝ)*(2/9:ℝ) = 1/9 by norm_num,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hv0.le,
        show (-(4/9:ℝ)) = -(5/9:ℝ)+1/9 by norm_num,Real.rpow_add hv0]
      ring
    rw [he]
    refine mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) ?_
      (by positivity) (by norm_num)
    by_cases hcut : a ≤ r^(-(7/20:ℝ))
    · have hB' : ρ*b ≤ Q 1 3 (-(3/250)) 0 := by
        have h := mul_le_mul_of_nonneg_left (hEarly hcut) hρ.le
        refine h.trans_eq ?_
        have hbQ : c*r*a^(-(253/250:ℝ)) = Q 1 1 (-(253/250)) 0 := by simp [Q,powerProduct]
        simp only [hρQ,hbQ,Q,hm]
        norm_num
      calc
        _ ≤ ρ*(Q 0 (-3) 1 0)^(-(2/3:ℝ))*(Q (-1) (4/5) 0 0)^(-(4/9:ℝ)) *
            (Q 1 3 (-(3/250)) 0)^(2/9:ℝ) :=
          hRow (hMF _ (by norm_num)) (hVF _ (by norm_num))
            (Real.rpow_le_rpow (by positivity) hB' (by norm_num)) (by positivity) (by positivity) (by positivity)
        _ = Q (2/3) (194/45) (124/375) 0 := by simp only [hρQ,Q,hp,hm]; norm_num
        _ ≤ B := hbound hcut (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hB' : ρ*b ≤ Q 1 17 1 0 := by
        have h := mul_le_mul_of_nonneg_left (hLate (lt_of_not_ge hcut)) hρ.le
        refine h.trans_eq ?_
        have hbQ : c*r^(15:ℝ) = Q 1 15 0 0 := by simp [Q,powerProduct]
        simp only [hρQ,hbQ,Q,hm]
        norm_num
      calc
        _ ≤ ρ*(Q 0 (-3) 1 0)^(-(2/3:ℝ))*(Q (-1) (4/5) 0 0)^(-(4/9:ℝ)) *
            (Q 1 17 1 0)^(2/9:ℝ) :=
          hRow (hMF _ (by norm_num)) (hVF _ (by norm_num))
            (Real.rpow_le_rpow (by positivity) hB' (by norm_num)) (by positivity) (by positivity) (by positivity)
        _ = Q (2/3) (334/45) (5/9) 0 := by simp only [hρQ,Q,hp,hm]; norm_num
        _ ≤ B := hbound hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ : ρ*M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ) ≤ B := by
    calc
      _ ≤ ρ*(Q 0 (-3) 1 0)^(-(6/7:ℝ))*(Q (-1) (4/5) 0 0)^(-(5/7:ℝ)) *
          (Q 1 (2/5) (-(1/5)) (1/5))^(2/7:ℝ) :=
        hRow (hMF _ (by norm_num)) (hVF _ (by norm_num))
          (Real.rpow_le_rpow hj hj' (by norm_num)) (by positivity) (by positivity) (by positivity)
      _ = Q 1 (144/35) (3/35) (2/35) := by simp only [hρQ,Q,hp,hm]; norm_num
      _ ≤ B := hbound hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hN,hPD,hPM,hPΔ,hPb,hJ⟩

theorem farShellPriceWithMargin {c r a x M v Δ j b D E S F : ℝ}
    (hc : 1 ≤ c) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hA : a ≤ r^(-(6/5:ℝ)))
    (hM : r^(-(3:ℝ))*a ≤ M) (hv : r^(4/5:ℝ)/c ≤ v)
    (hΔ : 0 ≤ Δ) (hj : 0 ≤ j) (hb : 0 ≤ b) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hWidth : Δ ≤ c*(r^2/a*x)^(1/5:ℝ)) (hRadius : j ≤ c*(r^2/a*x)^(1/5:ℝ))
    (hDef : D ≤ c*(r^2/a*x))
    (hMismatch : E ≤ (r^2*a)*b*Real.sqrt (2*v))
    (hEarly : a ≤ r^(-(7/20:ℝ)) → b ≤ c*r*a^(-(253/250:ℝ)))
    (hLate : r^(-(7/20:ℝ)) < a → b ≤ c*r^(15:ℝ))
    (hF : 0 ≤ F)
    (hPrice : S ≤ F*((M*v)⁻¹ +
      M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*(v*D + M⁻¹ + Δ/(M*v) + E)^(2/9:ℝ) +
      M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ))) :
    (r^2*a)*S ≤ 7*F*c^3*(r^(4+1/100:ℝ)*x^(2/9:ℝ)) := by
  let ρ := r^2*a
  let pref := ρ*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))
  let B := c^3*(r^(4+1/100:ℝ)*x^(2/9:ℝ))
  have hM0 : 0 < M := (mul_pos (Real.rpow_pos_of_pos hr _) (zero_lt_one.trans_le ha)).trans_le hM
  have hv0 : 0 < v := (div_pos (Real.rpow_pos_of_pos hr _) (zero_lt_one.trans_le hc)).trans_le hv
  have hmD := mul_nonneg hv0.le hD
  have hmM := inv_nonneg.mpr hM0.le
  have hmΔ := div_nonneg hΔ (mul_nonneg hM0.le hv0.le)
  have hPower {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (u+v)^(2/9:ℝ) ≤ u^(2/9:ℝ)+v^(2/9:ℝ) :=
    Real.rpow_add_le_add_rpow hu hv (by norm_num) (by norm_num)
  have hsum : (v*D + M⁻¹ + Δ/(M*v) + E)^(2/9:ℝ) ≤
      (v*D)^(2/9:ℝ) + (M⁻¹)^(2/9:ℝ) + (Δ/(M*v))^(2/9:ℝ) + E^(2/9:ℝ) :=
    (hPower (add_nonneg (add_nonneg hmD hmM) hmΔ) hE).trans
      (add_le_add (le_trans (hPower (add_nonneg hmD hmM) hmΔ)
        (add_le_add (hPower hmD hmM) le_rfl)) le_rfl)
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hpref : 0 ≤ pref := by positivity
  have hpowers := farShellPowerLedger hc hr hr₁ ha hx hA hM hv hΔ hj hb hD
    hWidth hRadius hDef hEarly hLate
  obtain ⟨hN,hVD,hInv,hDel,hB,hJ⟩ := hpowers
  have hBE := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hE hMismatch (by norm_num)) hpref).trans hB
  have hTotal := mul_le_mul_of_nonneg_left hsum hpref
  simp only [mul_add] at hTotal
  have hBound : pref*(v*D + M⁻¹ + Δ/(M*v) + E)^(2/9:ℝ) ≤ 5*B := by
    change pref*(v*D)^(2/9:ℝ) ≤ B at hVD
    change pref*(M⁻¹)^(2/9:ℝ) ≤ B at hInv
    change pref*(Δ/(M*v))^(2/9:ℝ) ≤ B at hDel
    change pref*E^(2/9:ℝ) ≤ 2*B at hBE
    linarith only [hTotal,hVD,hInv,hDel,hBE]
  refine (mul_le_mul_of_nonneg_left hPrice hρ).trans ?_
  rw [mul_left_comm ρ]
  have hExpanded : ρ*((M*v)⁻¹ +
      M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*(v*D + M⁻¹ + Δ/(M*v) + E)^(2/9:ℝ) +
      M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ)) ≤ 7*B := by
    have hAux :
        ρ*(M*v)⁻¹ + pref*(v*D + M⁻¹ + Δ/(M*v) + E)^(2/9:ℝ) +
          ρ*M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ) ≤ 7*B := by
      change ρ*(M*v)⁻¹ ≤ B at hN
      change ρ*M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ) ≤ B at hJ
      linarith only [hN,hJ,hBound]
    simpa only [mul_add, pref, mul_assoc] using hAux
  exact (mul_le_mul_of_nonneg_left hExpanded hF).trans_eq (by unfold B; ring)

theorem farShellPriceWithInflation {c r a x M v Δ j b D E S F L : ℝ}
    (hc : 1 ≤ c) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hA : a ≤ r^(-(6/5:ℝ)))
    (hM : r^(-(3:ℝ))*a ≤ M) (hv : r^(4/5:ℝ)/c ≤ v)
    (hΔ : 0 ≤ Δ) (hj : 0 ≤ j) (hb : 0 ≤ b) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hL : 1 ≤ L) (hWidth : Δ ≤ L*c*(r^2/a*x)^(1/5:ℝ))
    (hRadius : j ≤ L*c*(r^2/a*x)^(1/5:ℝ)) (hDef : D ≤ c*(r^2/a*x))
    (hMismatch : E ≤ (r^2*a)*b*Real.sqrt (2*v))
    (hEarly : a ≤ r^(-(7/20:ℝ)) → b ≤ c*r*a^(-(253/250:ℝ)))
    (hLate : r^(-(7/20:ℝ)) < a → b ≤ c*r^(15:ℝ))
    (hF : 0 ≤ F)
    (hPrice : S ≤ F*((M*v)⁻¹ +
      M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*(v*D + M⁻¹ + Δ/(M*v) + E)^(2/9:ℝ) +
      M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ))) :
    (r^2*a)*S ≤ 7*(F*L)*c^3*(r^(4+1/100:ℝ)*x^(2/9:ℝ)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := (mul_pos (Real.rpow_pos_of_pos hr _) (zero_lt_one.trans_le ha)).trans_le hM
  have hv0 : 0 < v := (div_pos (Real.rpow_pos_of_pos hr _) (zero_lt_one.trans_le hc)).trans_le hv
  let Δ₀ := Δ/L
  let j₀ := j/L
  have hΔ₀ : 0 ≤ Δ₀ := div_nonneg hΔ hL0.le
  have hj₀ : 0 ≤ j₀ := div_nonneg hj hL0.le
  have hWidth₀ : Δ₀ ≤ c*(r^2/a*x)^(1/5:ℝ) :=
    (div_le_iff₀ hL0).2 (hWidth.trans_eq (by ring))
  have hRadius₀ : j₀ ≤ c*(r^2/a*x)^(1/5:ℝ) :=
    (div_le_iff₀ hL0).2 (hRadius.trans_eq (by ring))
  have eΔ : L*Δ₀ = Δ := mul_div_cancel₀ Δ hL0.ne'
  have ej : L*j₀ = j := mul_div_cancel₀ j hL0.ne'
  let T := v*D + M⁻¹ + Δ/(M*v) + E
  let T₀ := v*D + M⁻¹ + Δ₀/(M*v) + E
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  have hT₀ : 0 ≤ T₀ := by
    change 0 ≤ v*D + M⁻¹ + Δ₀/(M*v) + E
    positivity
  have hTT : T ≤ L*T₀ := by
    have hΔV : Δ/(M*v) = L*(Δ₀/(M*v)) := by rw [←mul_div_assoc,eΔ]
    dsimp [T,T₀]
    rw [hΔV]
    nlinarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ v*D + M⁻¹ + E by positivity)]
  have hPow {u w p : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u ≤ L*w)
      (hp : 0 ≤ p) (hp1 : p ≤ 1) : u^p ≤ L*w^p := by
    calc
      _ ≤ (L*w)^p := Real.rpow_le_rpow hu huw hp
      _ = L^p*w^p := Real.mul_rpow hL0.le hw
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hL hp1) (by positivity)
  apply farShellPriceWithMargin hc hr hr₁ ha hx hA hM hv hΔ₀ hj₀ hb hD hE
    hWidth₀ hRadius₀ hDef hMismatch hEarly hLate (mul_nonneg hF hL0.le)
  apply hPrice.trans
  change F*((M*v)⁻¹ + M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*T^(2/9:ℝ) +
      M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j^(2/7:ℝ)) ≤ (F*L)*
      ((M*v)⁻¹ + M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*T₀^(2/9:ℝ) +
      M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*j₀^(2/7:ℝ))
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hF
  have h₁ : (M*v)⁻¹ ≤ L*(M*v)⁻¹ := le_mul_of_one_le_left (by positivity) hL
  have h₂ := mul_le_mul_of_nonneg_left
    (hPow hT hT₀ hTT (by norm_num : (0:ℝ) ≤ 2/9) (by norm_num))
    (show 0 ≤ M^(-(2/3:ℝ))*v^(-(5/9:ℝ)) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (hPow hj hj₀ ej.symm.le (by norm_num : (0:ℝ) ≤ 2/7) (by norm_num))
    (show 0 ≤ M^(-(6/7:ℝ))*v^(-(5/7:ℝ)) by positivity)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end
end SKSharp
