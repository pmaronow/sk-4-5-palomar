module
public import EnergyThermalWeightedChargeNumbers
public import KTrialStability

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 820000
set_option backward.isDefEq.respectTransparency false

theorem signed_clockMass_eq {D : Trial} {n : ℕ} {β : ℝ}
    (hn : 0 < n) (hN : D.N = n) (hβ : D.β = β) (hρ : D.ρ = radius n^2) :
    clockMass D.N D.β D.ρ = β^2/radius n^3 := by
  let r := radius n
  have hr := radius_pos hn
  have hN₀ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hPower : (n:ℝ)*r^5 = 1 := by unfold r; rw [radius_five,mul_inv_cancel₀ hN₀]
  unfold clockMass fieldSpeed
  rw [hN,hβ,hρ]
  change (n:ℝ)*(β^2*r^2) = β^2/r^3
  apply (eq_div_iff (pow_pos hr 3).ne').mpr
  calc
    _ = ((n:ℝ)*r^5)*β^2 := by ring
    _ = _ := by rw [hPower,one_mul]

def signedRestoreConstant (β : ℝ) (m : ℕ) : ℝ :=
  restorationFactor β*β^2*(4*(m:ℝ)*2^m+(4+2*β^2))

theorem restoration_prices_of_time (D : Trial) {n : ℕ} (hn : 2 ≤ n)
    {β w P : ℝ} (hN : D.N = n) (hβ : D.β = β) (hρ : 0 < D.ρ) (hρ₁ : D.ρ ≤ 1) (hρw : D.ρ ≤ w)
    (hr₁ : radius n ≤ 1/2) (hw : radius n ≤ w) (hP : 0 ≤ P) (m : ℕ) :
    let M := clockMass D.N D.β D.ρ
    siteStep (n-1) w ≤ 1 ∧ firstFactor (n-1) w m ≤ 4*(1+(m:ℝ)*2^m) ∧
    squareOffset (n-1) ≤ 16*β^2/M ∧
    weightRestError D w m P ≤ β^2*(16*(1+P)+64)/M ∧
    restorationFactor D.β*SKSharp.Heat.Sites.weightPrice (n-1) D.β w m ≤ signedRestoreConstant β m/M := by
  intro M
  let r := radius n
  let N : ℝ := n
  have hn₀ : 0 < n := by omega
  have hN₀ : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast (show (1:ℕ) ≤ n by omega)
  have hr := radius_pos hn₀
  have hw₀ := hr.trans_le hw
  have hβ₀ : 0 < β := hβ ▸ D.positiveBeta
  have hM : 0 < M := clockMass_pos D hρ
  have hNc : ((n-1:ℕ):ℝ)+1 = N := by
    change ((n-1:ℕ):ℝ)+1 = (n:ℝ)
    exact_mod_cast Nat.sub_add_cancel (n:=n) (m:=1) (by omega)
  have hMr : M = N*β^2*D.ρ := by unfold M clockMass fieldSpeed N; rw [hN,hβ]; ring
  have hInv : N⁻¹ ≤ β^2/M := by
    apply (le_div_iff₀ hM).mpr
    rw [hMr,show (N:ℝ)⁻¹*(N*β^2*D.ρ)=β^2*D.ρ by field_simp [hN₀.ne']]
    exact mul_le_of_le_one_right (sq_nonneg _) hρ₁
  have hStep : 2/(N*w) ≤ 2*β^2/M := by
    apply (le_div_iff₀ hM).mpr
    rw [hMr,show 2/(N*w)*(N*β^2*D.ρ)=2*β^2*(D.ρ/w) by field_simp [hN₀.ne',hw₀.ne']]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hw₀).mpr hρw)
  have hStep₁ : 2/(N*w) ≤ 1 := by
    have hN' : N⁻¹ = r^5 := (radius_five n).symm
    calc
      _ ≤ 2/(N*r) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hN₀ hr) (mul_le_mul_of_nonneg_left hw hN₀.le)
      _ = 2*r^4 := by
        rw [mul_comm N r,div_mul_eq_div_div,div_eq_mul_inv (2/r) N,hN']
        field_simp [hr.ne']
      _ ≤ 1 := by
        have h := pow_le_pow_left₀ hr.le hr₁ 4
        norm_num at h
        linarith only [h]
  have hstepEq : siteStep (n-1) w = 2/(N*w) := by unfold siteStep; rw [hNc]
  have hPrice : SKSharp.Heat.Sites.weightPrice (n-1) D.β w m ≤
      β^2*(4*(m:ℝ)*2^m+(4+2*β^2))/M := by
    unfold SKSharp.Heat.Sites.weightPrice powerLoss spinPrice
    rw [hβ,hNc,hstepEq]
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg (α:=ℝ) m))
      (by positivity : 0 ≤ (2:ℝ)^m)
    have hI := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 4+2*β^2)
    have hI' : (4+2*β^2)/N ≤ (4+2*β^2)*(β^2/M) := by
      simpa only [div_eq_mul_inv] using hI
    exact (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) hI').trans_eq (by ring)
  have hCh₀ : chargeRestOffset D ≤ 16 := by
    unfold chargeRestOffset
    rw [hN]
    exact (pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) hN₁) 4).trans_eq (by norm_num)
  have hCh : chargeRestOffset D ≤ 16*β^2/M := by
    unfold chargeRestOffset
    rw [hN]
    have hi := (inv_le_one_of_one_le₀ hN₁)
    have hInv₀ : 0 ≤ N⁻¹ := inv_nonneg.mpr hN₀.le
    calc
      _ = 16*(N⁻¹)^4 := by ring
      _ ≤ 16*N⁻¹ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hInv₀ hi (by decide : 4 ≠ 0)) (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hInv (by norm_num)).trans_eq (by ring)
  have hOld : oldRestOffset D w m ≤ 2*β^2/M := by
    unfold oldRestOffset
    rw [hN]
    split_ifs with hZero
    · positivity
    · exact (pow_le_of_le_one (by positivity) hStep₁ hZero).trans hStep
  refine ⟨hstepEq.symm ▸ hStep₁,?_,?_,?_,?_⟩
  · unfold firstFactor powerLoss
    rw [hstepEq]
    have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) m) hStep₁)
      (by positivity : 0 ≤ (2:ℝ)^m)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by norm_num)
  · unfold squareOffset
    rw [hNc,show (4/N)^2=16*(N⁻¹)^2 by ring]
    exact (mul_le_mul_of_nonneg_left
      ((pow_le_of_le_one (inv_nonneg.mpr hN₀.le) (inv_le_one_of_one_le₀ hN₁) (by decide : 2 ≠ 0)).trans hInv)
      (by norm_num)).trans_eq (by ring)
  · unfold weightRestError
    have hOld₀ := oldRestOffset_nonneg D w hw₀ m
    have hB := mul_le_mul hOld (add_le_add (le_refl (a:=(16:ℝ))) hCh₀)
      (by positivity) (by positivity : 0 ≤ 2*β^2/M)
    exact (add_le_add (mul_le_mul_of_nonneg_right hCh (by positivity)) hB).trans_eq (by ring)
  · rw [show restorationFactor D.β = restorationFactor β from congrArg restorationFactor hβ]
    exact (mul_le_mul_of_nonneg_left hPrice (by unfold restorationFactor; positivity)).trans_eq
      (by unfold signedRestoreConstant; ring)

theorem signed_restoration_prices (D : Trial) {n : ℕ} (hn : 2 ≤ n)
    {β w P : ℝ} (hN : D.N = n) (hβ : D.β = β) (hρ : D.ρ = radius n^2)
    (hr₁ : radius n ≤ 1/2) (hw : radius n ≤ w) (hP : 0 ≤ P) (m : ℕ) :
    let M := clockMass D.N D.β D.ρ
    siteStep (n-1) w ≤ 1 ∧ firstFactor (n-1) w m ≤ 4*(1+(m:ℝ)*2^m) ∧
    squareOffset (n-1) ≤ 16*β^2/M ∧
    weightRestError D w m P ≤ β^2*(16*(1+P)+64)/M ∧
    restorationFactor D.β*SKSharp.Heat.Sites.weightPrice (n-1) D.β w m ≤ signedRestoreConstant β m/M := by
  have hr := radius_pos (by omega : 0 < n)
  have hρ₀ : 0 < D.ρ := hρ.symm ▸ sq_pos_of_pos hr
  have hρ₁ : D.ρ ≤ 1 := hρ.symm ▸ pow_le_one₀ hr.le (hr₁.trans (by norm_num))
  have hρw : D.ρ ≤ w := hρ.symm ▸
    (pow_le_of_le_one hr.le (hr₁.trans (by norm_num)) (by decide : (2:ℕ) ≠ 0)).trans hw
  exact restoration_prices_of_time D hn hN hβ hρ₀ hρ₁ hρw hr₁ hw hP m

end
end SKSharp.Energy
