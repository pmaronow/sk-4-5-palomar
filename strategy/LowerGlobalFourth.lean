module
public import LowerGlobal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper

namespace SKSharp
noncomputable section

theorem signed_replica_fourth {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (b : ℝ), 1 ≤ b →
      ∀ {D : Trial} {i : ℕ} {l : Fin i → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {v : Fin i → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ v →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        R ≤ radius n → defect D ≤ A*(radius n)^2 →
        (∫ q, ∫ z, centeredOverlap D q z^4 ∂replicaLaw D q ∂freeMeasure D) ≤
          C*(radius n*defect D+radius n^20) := by
  obtain ⟨H,hH,hG⟩ := signed_global_truncation hβ J
  let C := max (H^2) 16
  have hC : 0 < C := (by norm_num : (0:ℝ) < 16).trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro A
  filter_upwards [hG A 20,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro b hb D i l B M L δ R d v hf hN hρ hs hR hD
  let r := radius n
  have hr : 0 < r := radius_pos hn'
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hh : (H*Real.sqrt r)^2 = H^2*r := by rw [mul_pow,Real.sq_sqrt hr.le]
  have hS : ∀ᵐ (q : Level) ∂freeMeasure D, (q:ℝ) ≤ J.q :=
    (show ∀ᵐ (q : Level) ∂freeMeasure D, q ∈ freeSupport D from Measure.support_mem_ae).mono
      (fun _ hq => LowerDensity.signed_support_top d hf hq)
  have htail : ∀ᵐ q ∂freeMeasure D,
      (replicaLaw D q).real {z | H*Real.sqrt r < |centeredOverlap D q z|} ≤ r^20 :=
    hS.mono fun q hq => (hn b hb d hf hN hρ hs hR hD q hq).2.2
  have h := replica_fourth_integral_le D hρ' (pow_nonneg hr.le 20) htail
  have hD₀ : 0 ≤ defect D :=
    (integral_nonneg (replicaVariance_nonneg D)).trans (replicaVariance_integral_le_defect D hρ')
  rw [hh,mul_assoc] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hr.le hD₀))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le 20))).trans_eq (by ring))

end
end SKSharp
