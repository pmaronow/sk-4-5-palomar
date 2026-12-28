module
public import HeatCubicYoungTotal
public import LowerGlobalFourth

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path

theorem threeMoment_caps {r d M₂ M₄ K H : ℝ}
    (hr : 0<r) (hr' : r≤1) (hd : 0≤d) (hK : 0≤K) (hH : 0≤H)
    (hM₂ : M₂≤d) (hM₄ : M₄≤K*(r*d+r^20)) :
    (Real.sqrt r/2)*M₂+(1/(2*Real.sqrt r))*M₄ ≤ (1+K)*(Real.sqrt r*d+r^19) ∧
    (H*Real.sqrt r)*M₂+Real.sqrt M₂*Real.sqrt M₄ ≤ (H+Real.sqrt K)*(Real.sqrt r*d+r^19) := by
  let t := Real.sqrt r
  have ht : 0<t := Real.sqrt_pos.mpr hr
  have htSq : t^2=r := Real.sq_sqrt hr.le
  have ht₁ : t≤1 := (Real.sqrt_le_sqrt hr').trans_eq Real.sqrt_one
  have hrt : r≤t := by
    calc
      r = t*t := by rw [←pow_two,htSq]
      _ ≤ t*1 := mul_le_mul_of_nonneg_left ht₁ ht.le
      _ = t := mul_one _
  have htail : r^20≤t*r^19 := by
    rw [show r^20=r*r^19 by ring]
    exact mul_le_mul_of_nonneg_right hrt (pow_nonneg hr.le _)
  have htM : (1/(2*t))*(r*d+r^20)≤(t*d+r^19)/2 := by
    rw [show (1/(2*t))*(r*d+r^20)=(r*d+r^20)/(t*2) by rw [one_div,div_eq_mul_inv,mul_comm (2:ℝ) t,mul_comm]]
    apply (div_le_iff₀ (by positivity : 0<t*2)).mpr
    have he : ((t*d+r^19)/2)*(t*2)=r*d+t*r^19 := by
      rw [←htSq]
      ring
    rw [he]
    exact add_le_add_right htail _
  constructor
  · change (t/2)*M₂+(1/(2*t))*M₄≤_
    have hA := mul_le_mul_of_nonneg_left hM₂ (by positivity : 0≤t/2)
    have hB := mul_le_mul_of_nonneg_left hM₄ (by positivity : 0≤1/(2*t))
    have hB' : (1/(2*t))*M₄≤K*((t*d+r^19)/2) := by
      refine hB.trans_eq (by ring) |>.trans (mul_le_mul_of_nonneg_left htM hK)
    have h := add_le_add hA hB'
    change (t/2)*M₂+(1/(2*t))*M₄≤(1+K)*(t*d+r^19)
    exact h.trans (by nlinarith only [mul_nonneg ht.le hd,pow_nonneg hr.le 19,mul_nonneg hK (by positivity : 0≤t*d+r^19)])
  · have hDiff : d*(r*d+r^20)≤(t*d+r^19)^2 := by
      have hSq : (t*d)^2=r*d^2 := by rw [mul_pow,htSq]
      have hCross := mul_le_mul_of_nonneg_left htail hd
      rw [add_sq,hSq]
      nlinarith only [hCross,mul_nonneg (mul_nonneg ht.le hd) (pow_nonneg hr.le 19),sq_nonneg (r^19)]
    have hRoot : Real.sqrt (d*(r*d+r^20))≤t*d+r^19 := by
      exact (Real.sqrt_le_iff).mpr ⟨by positivity,hDiff⟩
    have hRoot' : Real.sqrt M₂*Real.sqrt M₄≤Real.sqrt K*(t*d+r^19) := by
      refine (mul_le_mul (Real.sqrt_le_sqrt hM₂) (Real.sqrt_le_sqrt hM₄)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
      rw [Real.sqrt_mul hK,← mul_assoc,mul_comm (Real.sqrt d) (Real.sqrt K),mul_assoc,
        ←Real.sqrt_mul hd]
      exact mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)
    change (H*t)*M₂+Real.sqrt M₂*Real.sqrt M₄≤(H+Real.sqrt K)*(t*d+r^19)
    exact (add_le_add (mul_le_mul_of_nonneg_left hM₂ (by positivity)) hRoot').trans
      (by nlinarith only [mul_nonneg hH (pow_nonneg hr.le 19)])

set_option maxHeartbeats 1400000 in
theorem signed_cubic_charge_budgets {β : ℝ} (hβ : 1<β) (J : Core β) :
    ∃ H C : ℝ,0<H ∧ 0<C ∧ ∀ (A : ℝ),∀ᶠ n : ℕ in atTop,
      ∀ (b : ℝ),1≤b → ∀ {D : Trial} {i : ℕ} {l : Fin i → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {v : Fin i → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ v →
        D.N=n → D.ρ=radius n^2 → D.s=(radius n^4/b^10)/β →
        R≤radius n → defect D≤A*(radius n)^2 →
        let r := radius n
        let M₂ := ∫ q,evenReplicaCharge D 1 q ∂freeMeasure D
        let M₄ := ∫ q,evenReplicaCharge D 2 q ∂freeMeasure D
        (∫ q,cubicYoungCharge D (Real.sqrt r) q ∂freeMeasure D) ≤ C*(Real.sqrt r*defect D+r^19) ∧
        (H*Real.sqrt r)*M₂+Real.sqrt M₂*Real.sqrt M₄ ≤ C*(Real.sqrt r*defect D+r^19) := by
  obtain ⟨H,hH,_⟩ := signed_global_truncation hβ J
  obtain ⟨K,hK,hFour⟩ := signed_replica_fourth hβ J
  let C := 1+K+H+Real.sqrt K
  have hC : 0<C := by unfold C; positivity
  refine ⟨H,C,hH,hC,fun A => ?_⟩
  filter_upwards [hFour A,eventually_gt_atTop (0:ℕ)] with n hF hn
  intro b hb D i l B M L δ R d v hf hN hρ hs hR hDef
  let r := radius n
  have hr : 0<r := radius_pos hn
  have hρ' : 0<D.ρ := hρ.symm ▸ pow_pos hr 2
  have h₂ : (∫ q,evenReplicaCharge D 1 q ∂freeMeasure D)≤defect D := by
    have e (q : Level) : evenReplicaCharge D 1 q=replicaVariance D q := by
      unfold evenReplicaCharge
      simpa only [Nat.mul_one] using replica_centered_second D hρ' q
    simp_rw [e]
    exact replicaVariance_integral_le_defect D hρ'
  have h₄ : (∫ q,evenReplicaCharge D 2 q ∂freeMeasure D)≤K*(r*defect D+r^20) :=
    hF b hb d hf hN hρ hs hR hDef
  have hD : 0≤defect D := (integral_nonneg (evenReplicaCharge_nonneg D 1)).trans h₂
  have hR₀ : 0≤Real.sqrt r*defect D+r^19 := by positivity
  obtain ⟨h₅,h₆⟩ := threeMoment_caps hr (radius_le hn) hD hK.le hH.le h₂ h₄
  refine ⟨?_,h₆.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith only [hK.le]) hR₀)⟩
  unfold cubicYoungCharge
  have hI₂ : Integrable (fun q => (Real.sqrt r/2)*evenReplicaCharge D 1 q) (freeMeasure D) :=
    (centered_replicaMoment_integrable D hρ' 2).const_mul _
  have hI₄ : Integrable (fun q => (1/(2*Real.sqrt r))*evenReplicaCharge D 2 q) (freeMeasure D) :=
    (centered_replicaMoment_integrable D hρ' 4).const_mul _
  rw [integral_add hI₂ hI₄,integral_const_mul,integral_const_mul]
  exact h₅.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith only [hH.le,Real.sqrt_nonneg K]) hR₀)

end
end SKSharp.Heat.Sites
