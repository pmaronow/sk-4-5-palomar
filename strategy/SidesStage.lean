module
public import SidesGrowth
public import LowerTranslatedBudget

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open LowerFork BudgetScale LowerChain
variable {D : Trial} {ι d n j k : ℕ} {r u W v C η β L : ℝ} {J : Core β}
  {l : Fin ι → ℝ} {χ : Measure ℝ} [IsFiniteMeasure χ] {f : ℝ → Point D → ℝ}

def Stage (r : ℝ) (d : ℕ) (u W : ℝ) :=
  (u = 0 ∧ W = r) ∨
    ∃ i ≤ d, u ∈ Icc (0:ℝ) (2*shift r i) ∧ W = LowerFork.width r i

def Fits (r : ℝ) (d : ℕ) (η : ℝ) :=
  2*r ≤ η ∧ ∀ i ≤ d, 2*shift r i+2*LowerFork.width r i ≤ η

theorem fits_eventually (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ d, (∀ i<d, radius n^10 < 1/(2:ℝ)^(i^3)) → Fits (radius n) d η := by
  filter_upwards [eventually_gt_atTop (0:ℕ),depth_windows_eventually (D := 5) hη] with n hn hd
  intro d hp
  obtain ⟨h₀,h₁⟩ := hd d (degree_of_depth hn hp)
  exact ⟨h₀,fun i hi => (h₁ i hi).1⟩

lemma Stage.admissible (h : Stage r d u W) (hr : 0 < r) (hη : Fits r d η) :
    r ≤ W ∧ 0 ≤ u ∧ u+2*W ≤ η ∧ u+2*W ≤ 4096*(W^2/r) := by
  rcases h with ⟨rfl,rfl⟩|⟨i,hi,hu,rfl⟩
  · simpa only [zero_add,sub_self,abs_zero] using
      And.intro le_rfl (And.intro (le_refl (0:ℝ))
        (initial_admissible (x := 0) hr hη.1).2)
  have hd := stage_admissible (x := 0) (u := u) hr i
    ⟨hu.1,hu.2.trans_eq (zero_add _).symm⟩ (hη.2 i hi)
  simp only [sub_zero,abs_of_nonneg hu.1] at hd
  exact ⟨hd.1,hu.1,hd.2⟩

lemma Stage.top (h : Stage r d u W) (hr : 0 < r) : W ≤ r*price d 16 := by
  rcases h with ⟨_,rfl⟩|⟨i,hi,_,rfl⟩
  · exact le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hi) 2))) hr.le

lemma Stage.support (h : Stage r d u W) (hr : 0 < r) (hη : 0 < η)
    (hd : Fits r d η) {x : ℝ} (hx : x ∈ retainedRegion D J l L r η) :
    x+u ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨hW,hu,hw,_⟩ := h.admissible hr hd
  have hs := translatedMark_support hη hx hu (hr.trans_le hW) hw
  exact ⟨by linarith only [hs.1,J.start,hη],
    by linarith only [hs.2,J.interior,J.top.2,hη]⟩

omit [IsFiniteMeasure χ] in
lemma Stage.marginal (h : Stage r d u W) (hr : 0 < r) (hη : 0 < η)
    (hd : Fits r d η) (hχ : χ ≤ volume)
    (hs : ∀ᵐ x ∂χ, x ∈ retainedRegion D J l L r η) :
    Delay.Marginal χ (fun x => (translatedMark u x:ℝ)) 1 := by
  refine ⟨(measurable_subtype_coe.comp (translatedMark_measurable u)).aemeasurable,
    retainedMeasure_mass hη.le hχ hs,zero_le_one,?_⟩
  rw [ENNReal.ofReal_one,one_smul]
  exact translatedMark_length hχ le_rfl le_rfl (hs.mono fun _ hx => h.support hr hη hd hx)

end
end SKSharp.Sides
