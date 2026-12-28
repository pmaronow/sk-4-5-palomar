module
public import LowerChainShape
public import LowerPathBasics

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section

structure WindowSupply (D : Trial) (a b C K : ℝ) : Prop where
  supply : ∀ {l h : ℝ}, 0 < h → a ≤ l → l+h ≤ b →
    ∃ π : ProbabilityMeasure Level,
      (∀ q ∈ (π : Measure Level).support, (q:ℝ) ∈ Icc l (l+h)) ∧
      (π : Measure Level) ≤ ENNReal.ofReal (K/h) • freeMeasure D ∧
      (π : Measure Level).map (Subtype.val : Level → ℝ) ≤
        ENNReal.ofReal (C/h) • volume.restrict (Ioc l (l+h))

theorem signed_supply {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ κ C K : ℝ, 0 < κ ∧ 0 < C ∧ 0 < K ∧
      ∀ {i : ℕ} {l : Fin i → ℝ} {D : Trial} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin i → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        (∀ z ∈ Icc (0:ℝ) 1, κ*z ≤ cdf D z) ∧
        ∀ {a b : ℝ}, 0 < a → D.s/(2*κ) ≤ a → b ≤ J.q-R → WindowSupply D a b C K := by
  obtain ⟨k,K,hk,hK,hW⟩ := LowerDensity.signed_windows hβ J
  refine ⟨k/2,8*K/k,8/k,half_pos hk,by positivity,by positivity,?_⟩
  intro i l D B M L δ R d s hs
  have h := hW d s hs
  refine ⟨h.1,?_⟩
  intro a b ha hra hrb
  have he : 2*(k/2) = k := by ring
  rw [he] at hra
  refine ⟨?_⟩
  intro l' h' hh hl hr
  obtain ⟨hm,_,_,hLeb,hFree,_⟩ := h.2 (ha.trans_le hl) hh (hra.trans hl) (hr.trans hrb)
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  exact ⟨LowerDensity.windowProb (freeMeasure D) hh hm,
    fun _ hz => LowerDensity.windowLaw_support _ hz,hFree,hLeb⟩

theorem windowSupply_between {D : Trial} {u W C K : ℝ} (hW : 0 < W)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1)
    (F : WindowSupply D (u-2*W) (u+2*W) C K) (i : ℕ) :
    (∃ π : ProbabilityMeasure Level,
      (∀ q ∈ (π : Measure Level).support,
        (q:ℝ) ∈ Icc ((leftLevel u W (i+1):ℝ)+gap W i) ((leftLevel u W i:ℝ)-gap W i)) ∧
      (π : Measure Level) ≤ ENNReal.ofReal (K/width W i) • freeMeasure D ∧
      (π : Measure Level).map (Subtype.val : Level → ℝ) ≤
        ENNReal.ofReal (C/width W i) • volume.restrict (Icc (u-2*W) (u+2*W)) ∧
      (π : Measure Level).map (Subtype.val : Level → ℝ) ≤
        ENNReal.ofReal (C/width W i) • volume.restrict
          (Icc (leftLevel u W (i+1):ℝ) (rightLevel u W (i+1):ℝ))) ∧
    (∃ π : ProbabilityMeasure Level,
      (∀ q ∈ (π : Measure Level).support,
        (q:ℝ) ∈ Icc ((rightLevel u W i:ℝ)+gap W i) ((rightLevel u W (i+1):ℝ)-gap W i)) ∧
      (π : Measure Level) ≤ ENNReal.ofReal (K/width W i) • freeMeasure D ∧
      (π : Measure Level).map (Subtype.val : Level → ℝ) ≤
        ENNReal.ofReal (C/width W i) • volume.restrict (Icc (u-2*W) (u+2*W)) ∧
      (π : Measure Level).map (Subtype.val : Level → ℝ) ≤
        ENNReal.ofReal (C/width W i) • volume.restrict
          (Icc (leftLevel u W (i+1):ℝ) (rightLevel u W (i+1):ℝ))) := by
  have hw := width_pos hW i
  have hg := gap_pos hW i
  obtain ⟨hiL,hiR,_⟩ := chain_interval hW hu₀ hu₁ i
  obtain ⟨hnL,hnR,_⟩ := chain_interval hW hu₀ hu₁ (i+1)
  have hsub := flanks_between hW hu₀ hu₁ i
  let A := leftStart u W i
  let B := rightStart u W i
  have hA : A ∈ Icc (A:ℝ) (A+width W i) := left_mem_Icc.mpr (le_add_of_nonneg_right hw.le)
  have hA' : A+width W i ∈ Icc (A:ℝ) (A+width W i) := right_mem_Icc.mpr (le_add_of_nonneg_right hw.le)
  have hB : B ∈ Icc (B:ℝ) (B+width W i) := left_mem_Icc.mpr (le_add_of_nonneg_right hw.le)
  have hB' : B+width W i ∈ Icc (B:ℝ) (B+width W i) := right_mem_Icc.mpr (le_add_of_nonneg_right hw.le)
  have hl : (leftLevel u W (i+1):ℝ) ≤ A := by linarith only [(hsub.1 hA).1,hg]
  have hr : A+width W i ≤ (rightLevel u W (i+1):ℝ) :=
    by linarith only [(hsub.1 hA').2,hiL.2,hnR.1,hW,hg]
  have hl' : (leftLevel u W (i+1):ℝ) ≤ B :=
    by linarith only [(hsub.2 hB).1,hiR.1,hnL.2,hW,hg]
  have hr' : B+width W i ≤ (rightLevel u W (i+1):ℝ) := by linarith only [(hsub.2 hB').2,hg]
  obtain ⟨π,hπ,hFree,hLeb⟩ := F.supply hw (hnL.1.trans hl) (hr.trans hnR.2)
  obtain ⟨σ,hσ,hFree',hLeb'⟩ := F.supply hw (hnL.1.trans hl') (hr'.trans hnR.2)
  have hull {a b : ℝ} (ha : (leftLevel u W (i+1):ℝ) ≤ a) (hb : b ≤ (rightLevel u W (i+1):ℝ)) :
      volume.restrict (Ioc a b) ≤ volume.restrict (Icc (u-2*W) (u+2*W)) :=
    Measure.restrict_mono ((Ioc_subset_Icc_self).trans (Icc_subset_Icc (hnL.1.trans ha) (hb.trans hnR.2)))
      le_rfl
  have hm {a b : ℝ} (ha : (leftLevel u W (i+1):ℝ) ≤ a) (hb : b ≤ (rightLevel u W (i+1):ℝ)) :
      volume.restrict (Ioc a b) ≤ volume.restrict
        (Icc (leftLevel u W (i+1):ℝ) (rightLevel u W (i+1):ℝ)) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)) le_rfl
  have hs {μ ν : Measure ℝ} (hh : μ ≤ ν) :
      ENNReal.ofReal (C/width W i) • μ ≤ ENNReal.ofReal (C/width W i) • ν := by
    intro S
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (hh S) _
  exact ⟨⟨π,fun q hq => hsub.1 (hπ q hq),hFree,hLeb.trans (hs (hull hl hr)),
      hLeb.trans (hs (hm hl hr))⟩,
    ⟨σ,fun q hq => hsub.2 (hσ q hq),hFree',hLeb'.trans (hs (hull hl' hr')),
      hLeb'.trans (hs (hm hl' hr'))⟩⟩

end
end SKSharp.LowerChain
