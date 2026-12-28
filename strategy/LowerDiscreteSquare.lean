module
public import Prefix
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

open MeasureTheory Set Finset
open scoped InnerProductSpace

namespace SKSharp.DiscreteSquare
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℕ (inferInstance : MeasurableSpace Ω)} {X : ℕ → Ω → E}

def energy (X : ℕ → Ω → E) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range j, ‖X (i+1) ω-X i ω‖^2

omit [MeasurableSpace Ω] [InnerProductSpace ℝ E] [CompleteSpace E] in
@[simp] theorem energy_zero (X : ℕ → Ω → E) (ω : Ω) : energy X 0 ω = 0 := by
  simp [energy]

omit [MeasurableSpace Ω] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem energy_succ (X : ℕ → Ω → E) (j : ℕ) (ω : Ω) :
    energy X (j+1) ω = energy X j ω + ‖X (j+1) ω-X j ω‖^2 := by
  simp only [energy, sum_range_succ]

omit [MeasurableSpace Ω] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem energy_nonneg (X : ℕ → Ω → E) (j : ℕ) (ω : Ω) : 0 ≤ energy X j ω :=
  sum_nonneg (fun _ _ => sq_nonneg _)

omit [MeasurableSpace Ω] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem energy_mono (X : ℕ → Ω → E) (ω : Ω) : Monotone (fun j => energy X j ω) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem energy_measurable (hX : StronglyAdapted F X) (j : ℕ) :
    Measurable[F j] (energy X j) := by
  unfold energy
  refine Finset.measurable_sum _ (fun i hi => ?_)
  have h : i < j := mem_range.mp hi
  have h₁ := (hX (i+1)).mono (F.mono h)
  have h₂ := (hX i).mono (F.mono h.le)
  exact (h₁.sub h₂).norm.measurable.pow_const _

omit [MeasurableSpace Ω] [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem energy_le {B : ℝ} (hX : ∀ i ω, ‖X i ω‖ ≤ B) (j : ℕ) (ω : Ω) :
    energy X j ω ≤ (j:ℝ)*(2*B)^2 := by
  unfold energy
  calc
    _ ≤ ∑ i ∈ range j, (2*B)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith only [hX (i+1) ω,hX i ω])) _
    _ = _ := by simp [nsmul_eq_mul]

private theorem bounded_integrable {g : Ω → ℝ} (hg : Measurable g) (c : ℝ)
    (h : ∀ ω, |g ω| ≤ c) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable c (.of_forall fun ω =>
    by simpa only [Real.norm_eq_abs] using h ω)

private theorem orthogonal (hX : Martingale X F P) {j : ℕ} {V : Ω → E}
    (hV : StronglyMeasurable[F j] V) {C : ℝ} (hC : ∀ ω, ‖V ω‖ ≤ C) :
    (∫ ω, ⟪V ω,X (j+1) ω-X j ω⟫_ℝ ∂P) = 0 := by
  let Z := X (j+1)-X j
  have hZ : Integrable Z P := (hX.integrable (j+1)).sub (hX.integrable j)
  have hi : Integrable (fun ω => ⟪V ω,Z ω⟫_ℝ) P := by
    refine (hZ.norm.const_mul C).mono'
      ((hV.mono (F.le j)).aestronglyMeasurable.inner hZ.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _))
  have hzero : P[Z | F j] =ᵐ[P] (fun _ => (0:E)) := by
    filter_upwards [condExp_sub (hX.integrable (j+1)) (hX.integrable j) (F j),
      hX.condExp_ae_eq (Nat.le_succ j), hX.condExp_ae_eq (le_refl j)] with ω h h₁ h₂
    simpa only [Pi.sub_apply,h₁,h₂,sub_self] using h
  refine (integral_condExp (F.le j)).symm.trans ?_
  have hcond : P[(fun ω => ⟪V ω,Z ω⟫_ℝ) | F j] =ᵐ[P] fun _ => 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hV hi hZ,hzero]
      with ω hw hz
    rw [hz,map_zero] at hw
    exact hw
  exact (integral_congr_ae hcond).trans (integral_zero _ _)

private theorem tested_displacement_step (hX : Martingale X F P)
    {B C : ℝ} (hXBound : ∀ i ω, ‖X i ω‖ ≤ B) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {l j : ℕ} (h : l ≤ j) {w : Ω → ℝ}
    (hw : Measurable[F l] w) (hwBound : ∀ ω, |w ω| ≤ C) :
    (∫ ω, w ω*‖X (j+1) ω-X l ω‖^2 ∂P) =
      (∫ ω, w ω*‖X j ω-X l ω‖^2 ∂P) +
      ∫ ω, w ω*‖X (j+1) ω-X j ω‖^2 ∂P := by
  let A (ω : Ω) := X j ω-X l ω
  let U (ω : Ω) := X (j+1) ω-X j ω
  let V (ω : Ω) := w ω • A ω
  have hwg : Measurable w := hw.mono (F.le l) le_rfl
  have hmₓ (i : ℕ) : StronglyMeasurable (X i) := (hX.stronglyAdapted i).mono (F.le i)
  have hAB (ω : Ω) : ‖A ω‖ ≤ 2*B :=
    (norm_sub_le _ _).trans (by linarith only [hXBound j ω,hXBound l ω])
  have hUB (ω : Ω) : ‖U ω‖ ≤ 2*B :=
    (norm_sub_le _ _).trans (by linarith only [hXBound (j+1) ω,hXBound j ω])
  have hmV : StronglyMeasurable[F j] V :=
    (hw.mono (F.mono h) le_rfl).stronglyMeasurable.smul
      ((hX.stronglyAdapted j).sub ((hX.stronglyAdapted l).mono (F.mono h)))
  have hVB (ω : Ω) : ‖V ω‖ ≤ C*(2*B) := by
    change ‖w ω • A ω‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hwBound ω) (hAB ω) (norm_nonneg _) hC
  have h0 := orthogonal hX hmV hVB
  change (∫ ω, ⟪V ω,U ω⟫_ℝ ∂P) = 0 at h0
  have hAm : StronglyMeasurable A := (hmₓ j).sub (hmₓ l)
  have hUm : StronglyMeasurable U := (hmₓ (j+1)).sub (hmₓ j)
  have hA : Integrable (fun ω => w ω*‖A ω‖^2) P :=
    bounded_integrable (hwg.mul (hAm.norm.measurable.pow_const _)) _ (fun ω =>
      by
        rw [abs_mul,abs_of_nonneg (sq_nonneg ‖A ω‖)]
        exact mul_le_mul (hwBound ω) (pow_le_pow_left₀ (norm_nonneg _) (hAB ω) 2)
          (sq_nonneg _) hC)
  have hU : Integrable (fun ω => w ω*‖U ω‖^2) P :=
    bounded_integrable (hwg.mul (hUm.norm.measurable.pow_const _)) _ (fun ω =>
      by
        rw [abs_mul,abs_of_nonneg (sq_nonneg ‖U ω‖)]
        exact mul_le_mul (hwBound ω) (pow_le_pow_left₀ (norm_nonneg _) (hUB ω) 2)
          (sq_nonneg _) hC)
  have hV : Integrable (fun ω => ⟪V ω,U ω⟫_ℝ) P :=
    bounded_integrable (((hmV.mono (F.le j)).inner (𝕜 := ℝ) hUm).measurable) _
      (fun ω => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hVB ω) (hUB ω) (norm_nonneg _) (by positivity)))
  have he (ω : Ω) : w ω*‖X (j+1) ω-X l ω‖^2 =
      (w ω*‖A ω‖^2+w ω*‖U ω‖^2)+2*⟪V ω,U ω⟫_ℝ := by
    rw [show X (j+1) ω-X l ω = A ω+U ω by unfold A U; abel, norm_add_sq_real]
    simp only [V,real_inner_smul_left]
    ring
  calc
    _ = ∫ ω, (w ω*‖A ω‖^2+w ω*‖U ω‖^2)+2*⟪V ω,U ω⟫_ℝ ∂P :=
      integral_congr_ae (.of_forall he)
    _ = (∫ ω, w ω*‖A ω‖^2+w ω*‖U ω‖^2 ∂P)+(∫ ω, 2*⟪V ω,U ω⟫_ℝ ∂P) :=
      integral_add (hA.add hU) (hV.const_mul 2)
    _ = _ := by rw [integral_add hA hU,integral_const_mul,h0,mul_zero,add_zero]

theorem tested_remaining (hX : Martingale X F P)
    {B C : ℝ} (hXBound : ∀ i ω, ‖X i ω‖ ≤ B) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {l n : ℕ} (hl : l ≤ n) {w : Ω → ℝ}
    (hw : Measurable[F l] w) (hwBound : ∀ ω, |w ω| ≤ C) :
    (∫ ω, w ω*(energy X n ω-energy X l ω) ∂P) =
      ∫ ω, w ω*‖X n ω-X l ω‖^2 ∂P := by
  have hwg := hw.mono (F.le l) le_rfl
  have hXm (i : ℕ) : StronglyMeasurable (X i) := (hX.stronglyAdapted i).mono (F.le i)
  have hE (j : ℕ) (hj : l ≤ j) : Integrable (fun ω => w ω*(energy X j ω-energy X l ω)) P :=
    bounded_integrable (hwg.mul (((energy_measurable hX.stronglyAdapted j).mono (F.le j) le_rfl).sub
      ((energy_measurable hX.stronglyAdapted l).mono (F.le l) le_rfl))) _
      (fun ω => by
        have h := sub_nonneg.mpr (energy_mono X ω hj)
        rw [abs_mul,abs_of_nonneg h]
        exact mul_le_mul (hwBound ω) ((sub_le_self _ (energy_nonneg X l ω)).trans
          (energy_le hXBound j ω)) h hC)
  have hD (j : ℕ) : Integrable (fun ω => w ω*‖X (j+1) ω-X j ω‖^2) P :=
    bounded_integrable (hwg.mul (((hXm (j+1)).sub (hXm j)).norm.measurable.pow_const _)) _
      (fun ω => by
        rw [abs_mul,abs_of_nonneg (sq_nonneg ‖X (j+1) ω-X j ω‖)]
        have hu := (norm_sub_le (X (j+1) ω) (X j ω)).trans
          (show ‖X (j+1) ω‖+‖X j ω‖ ≤ 2*B by linarith only [hXBound (j+1) ω,hXBound j ω])
        exact mul_le_mul (hwBound ω) (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) hC)
  induction n, hl using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    simp_rw [energy_succ X j,show ∀ ω, w ω*(energy X j ω+‖X (j+1) ω-X j ω‖^2-energy X l ω) =
      w ω*(energy X j ω-energy X l ω)+w ω*‖X (j+1) ω-X j ω‖^2 from fun _ => by ring,
      integral_add (hE j hj) (hD j),ih]
    exact (tested_displacement_step hX hXBound hB hC hj hw hwBound).symm

end
end SKSharp.DiscreteSquare
