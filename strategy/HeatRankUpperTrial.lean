module
public import HeatRankSaving
public import UpperMeshTruncation

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper
open scoped Classical Topology BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Path SKSharp.LowerTruncation

set_option maxHeartbeats 1500000 in
theorem trialCenter_rankFourth {β : ℝ} (hβ : 1<β) :
    ∃ C k : ℝ, 0<C ∧ 0≤k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n≤ρ → ρ≤parameter n ^ 32 →
        ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
        ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
          let D := atProfile O μ
          rankFourthIntegral D (rankCharge D (parameter n))≤
            C*logSize n^k * parameter n/clockMass D.N D.β D.ρ := by
  obtain ⟨H,hH,hTail⟩ := mesh_truncation hβ
  obtain ⟨W,K,B,C₃,C₄,hW,hK,hB,h₃,h₄,hMom⟩ := trialCenterMoments hβ
  let a := (1+3/Real.log 2)
  let L := (1+2*Real.sqrt B)
  let C := C₄+H*a*C₃*L+16*β^2
  let k := max C₄ (C₃+1)
  have ha : 0≤a := by unfold a; positivity [Real.log_pos (show (1:ℝ)<2 by norm_num)]
  have hL : 0≤L := by unfold L; positivity
  have hC : 0<C := by unfold C; positivity
  have hk : 0≤k := h₄.le.trans (le_max_left ..)
  have hBSize : ∀ᶠ n : ℕ in atTop, B≤(n:ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)
  have hTiny : ∀ᶠ n : ℕ in atTop, parameter n≤1/2 := parameter_tendsto.eventually_le_const (by norm_num)
  refine ⟨C,k,hC,hk,?_⟩
  filter_upwards [hMom,hTail 20,eventually_ge_atTop (2:ℕ),hBSize,hTiny] with n hnMom hnTail hn₂ hnB hnTiny
  intro ρ hρ hρ' O hNode hOrd μ hPen
  let D := atProfile O μ
  let t := parameter n
  let r := radius n
  let Δ := W*pressureWidth D
  let M := clockMass D.N D.β D.ρ
  let Q := logSize n
  have hn : 0<n := by omega
  have ht : 0<t := parameter_pos hn
  have ht₁ : t≤1 := parameter_le hn
  have hρHalf : ρ≤1/2 := hρ'.trans
    ((pow_le_of_le_one ht.le ht₁ (by decide : (32:ℕ)≠0)).trans hnTiny)
  obtain ⟨hComp,hBound,hMom⟩ := hnMom ρ hρ hρHalf O hNode hOrd μ hPen
  have hN : D.N = n := hNode.1
  have hβD : D.β = β := hNode.2.1
  have hρD : D.ρ = ρ := hNode.2.2.1
  have hMP : 0<M := by
    unfold M clockMass fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hPen.1)
  have hN₀ : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hΔn : (n:ℝ)⁻¹≤Δ := hN ▸ hComp.2.1
  have hΔ₀ : 0≤Δ := (inv_nonneg.mpr hN₀.le).trans hΔn
  have hΔs : Δ^2≤B*D.s := (div_le_iff₀ D.floorRange.1).mp hBound
  have hΔ : Δ≤Real.sqrt B := (Real.le_sqrt hΔ₀ hB.le).mpr
    (hΔs.trans ((mul_le_mul_of_nonneg_left (D.floorRange.2.trans (by norm_num)) hB.le).trans_eq (mul_one _)))
  have hFloor : (D.N:ℝ)^(-(3:ℝ))≤D.s := by
    have h₂ : ((n:ℝ)⁻¹)^2≤(n:ℝ)*D.s :=
      ((pow_le_pow_left₀ (inv_nonneg.mpr hN₀.le) hΔn 2).trans hΔs).trans
        (mul_le_mul_of_nonneg_right hnB D.floorRange.1.le)
    rw [hN,Real.rpow_neg hN₀.le,show (n:ℝ)^(3:ℝ)=(n:ℝ)^(3:ℕ) from Real.rpow_natCast _ 3,
      ←inv_pow,pow_succ]
    exact (mul_le_mul_of_nonneg_right h₂ (inv_nonneg.mpr hN₀.le)).trans_eq
      (by rw [mul_right_comm,mul_inv_cancel₀ hN₀.ne',one_mul])
  have hQ : 1≤Q := le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hN₀]))
  let P₃ := C₃*Q^C₃/M
  let P₄ := C₄*Q^C₄/M
  have hP₃ : 0≤P₃ := by unfold P₃; positivity
  have hCube (j : ℕ) :
      (∫ q in cdfBand D j,momentPower D q .overlap 3 ∂freeMeasure D)≤P₃*(1+Δ/bandValue D.s j) := by
    exact ((hMom .overlap).1 j).trans_eq (by unfold P₃ M Q Δ; ring)
  have hFourth : (∫ q,momentPower D q .overlap 4 ∂freeMeasure D)≤P₄ := (hMom .overlap).2
  have hSave := rankFourth_saved D ht ht₁ (by positivity : 0≤H*t^2) (by positivity : 0≤r^20)
    hΔ₀ hP₃ (by norm_num : (0:ℝ)<3) hFloor
    (hnTail ρ hρ hρ' O hNode hOrd μ hPen) hCube hFourth hPen.1
  rw [hN] at hSave
  change _≤t*P₄+(H*t^2)*(a*Q*P₃*(1+2*Δ/t))+16*r^20 at hSave
  have hExp₃ : Q^(C₃+1)≤Q^k := Real.rpow_le_rpow_of_exponent_le hQ (le_max_right ..)
  have hExp₄ : Q^C₄≤Q^k := Real.rpow_le_rpow_of_exponent_le hQ (le_max_left ..)
  have hExp : 1≤Q^k := Real.one_le_rpow hQ hk
  have hM₃ : H*t^2*(a*Q*P₃*(1+2*Δ/t))≤(H*a*C₃*L)*Q^k*t/M := by
    have htB : t+2*Δ≤L := by unfold L; linarith only [ht₁,hΔ]
    have hF : 0≤H*a*C₃*t/M := by positivity
    have hEq : H*t^2*(a*Q*P₃*(1+2*Δ/t))=(H*a*C₃*t/M)*(Q^(C₃+1)*(t+2*Δ)) := by
      unfold P₃
      rw [Real.rpow_add (zero_lt_one.trans_le hQ),Real.rpow_one]
      field_simp [ht.ne',hMP.ne']
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hExp₃ htB (by linarith only [ht,hΔ₀]) (by positivity)) hF).trans_eq (by ring)
  have hM₄ : t*P₄≤C₄*Q^k*t/M := by
    unfold P₄
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp₄ h₄.le)
      hMP.le) ht.le).trans_eq (by ring)
  have hTail' : 16*r^20≤16*β^2*Q^k*t/M := by
    have hr : 0<r := radius_pos hn
    have hr₁ : r≤1 := radius_le hn
    have hR : r≤t := by
      have h := pow_le_of_le_one ht.le ht₁ (by decide : (64:ℕ)≠0)
      rwa [show t^64=r from parameter_pow n] at h
    have hRM : (n:ℝ)*r^20=r^15 := by
      rw [show (20:ℕ)=5+15 by decide,pow_add,show r^5=(n:ℝ)⁻¹ from radius_five n,←mul_assoc,
        mul_inv_cancel₀ hN₀.ne',one_mul]
    have hM : M≤(n:ℝ)*β^2 := by
      unfold M clockMass fieldSpeed
      rw [hN,hβD,hρD,←mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hρHalf.trans (by norm_num)) (by positivity)).trans_eq (mul_one _)
    apply (le_div_iff₀ hMP).mpr
    calc
      _ ≤ 16*r^20*((n:ℝ)*β^2) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 16*β^2*r^15 := by rw [show 16*r^20*((n:ℝ)*β^2)=16*β^2*((n:ℝ)*r^20) by ring,hRM]
      _ ≤ 16*β^2*t := mul_le_mul_of_nonneg_left ((pow_le_of_le_one hr.le hr₁ (by decide)).trans hR) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hExp) ht.le
  exact hSave.trans ((add_le_add (add_le_add hM₄ hM₃) hTail').trans_eq (by unfold C; ring))

theorem trialCenter_rankFourth_saved {β : ℝ} (hβ : 1<β) :
    ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n≤ρ → ρ≤parameter n ^ 32 →
        ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
        ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
          let D := atProfile O μ
          rankFourthIntegral D (rankCharge D (parameter n))≤
            (radius n)^(1/500:ℝ)/clockMass D.N D.β D.ρ := by
  obtain ⟨C,k,hC,hk,hPrice⟩ := trialCenter_rankFourth hβ
  obtain ⟨N,hN⟩ := native.decay k (1/640) (1/C) hk (by norm_num) (by positivity)
  filter_upwards [hPrice,eventually_ge_atTop (max N 1)] with n hTrial hn
  have hn₀ : 0<n := by omega
  have hr := radius_pos hn₀
  have hnReal : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hSmall : C*logSize n^k*(n:ℝ)^(-(1/640:ℝ))≤1 := by
    have h := mul_le_mul_of_nonneg_left (hN n (by omega)).2 hC.le
    rwa [mul_one_div,div_self hC.ne',←mul_assoc] at h
  have he : (radius n)^(1/128:ℝ)=(n:ℝ)^(-(1/640:ℝ)) := by
    unfold radius
    rw [←Real.rpow_mul hnReal.le]
    norm_num
  have ht : parameter n=(radius n)^(1/128:ℝ)*(radius n)^(1/128:ℝ) := by
    unfold parameter
    rw [←Real.rpow_add hr]
    norm_num
  have h : C*logSize n^k*parameter n≤(radius n)^(1/500:ℝ) := by
    rw [ht,←mul_assoc,he] at ⊢
    refine ((mul_le_mul_of_nonneg_right hSmall (by positivity)).trans_eq (one_mul _)).trans ?_
    rw [←he]
    exact Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn₀) (by norm_num)
  intro ρ hρ hρ' O hO hOrd μ hPen
  let D := atProfile O μ
  have hP : 0≤clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity [hPen.1]
  exact (hTrial ρ hρ hρ' O hO hOrd μ hPen).trans (div_le_div_of_nonneg_right h hP)

end
end SKSharp.Heat.Sites
