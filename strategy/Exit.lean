module
public import Mathlib

@[expose] public section

open MeasureTheory Set Finset
open scoped InnerProductSpace

namespace SKSharp.Exit
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def keep (W : ℝ) (x : ℕ → E) : ℕ → E
  | 0 => x 0
  | i+1 => if W ≤ ‖x (i+1) - keep W x i‖ then x (i+1) else keep W x i

def hit (W : ℝ) (x : ℕ → E) (i : ℕ) : ℝ :=
  if W ≤ ‖x (i+1) - keep W x i‖ then 1 else 0

def gain (W : ℝ) (x : ℕ → E) (i : ℕ) : ℝ :=
  ⟪x (i+1) - x i,keep W x i⟫_ℝ

def value (W : ℝ) (x : ℕ → E) (i : ℕ) : ℝ :=
  ‖x i‖^2 - ‖x i - keep W x i‖^2

theorem payment {W : ℝ} (hW : 0 ≤ W) (x : ℕ → E) (i : ℕ) :
    W^2 * hit W x i + 2*gain W x i ≤ value W x (i+1) - value W x i := by
  have h :
      W^2 * hit W x i ≤ ‖x (i+1) - keep W x i‖^2 - ‖x (i+1) - keep W x (i+1)‖^2 := by
    unfold hit
    rw [keep.eq_2]
    split
    · rename_i hh
      simpa using pow_le_pow_left₀ hW hh 2
    · simp
  unfold value gain
  rw [inner_sub_left]
  rw [norm_sub_sq_real (x i)]
  rw [norm_sub_sq_real (x (i+1)) (keep W x i)] at h
  linarith only [h]

theorem count {W : ℝ} (hW : 0 ≤ W) (x : ℕ → E) {n : ℕ} (hb : ‖x n‖ ≤ 1) :
    W^2 * (∑ i ∈ range n, hit W x i) + 2 * (∑ i ∈ range n, gain W x i) ≤ 1 := by
  have h := sum_le_sum (s := range n) (fun i _ => payment hW x i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub] at h
  refine h.trans ?_
  unfold value
  rw [keep.eq_1,sub_self,norm_zero]
  linarith only [sq_nonneg ‖x 0‖,sq_nonneg ‖x n - keep W x n‖,
    pow_le_one₀ (norm_nonneg _) hb (n := 2)]

def proj (u R : E) := (|⟪u,R⟫_ℝ| / ‖u‖)^2

def paid (W : ℝ) (x : ℕ → E) (R : E) (k i : ℕ) :=
  hit W x i * proj (x (i+1)-x 0) R ^ k

theorem projBound (u R : E) : 2*|⟪u,R⟫_ℝ| ≤ ‖u‖^2 + proj u R := by
  by_cases h : u = 0
  · simp [h,proj]
  have hn := norm_ne_zero_iff.mpr h
  have he : ‖u‖ * (|⟪u,R⟫_ℝ| / ‖u‖) = |⟪u,R⟫_ℝ| := by field_simp
  unfold proj
  linarith only [he,sq_nonneg (‖u‖ - |⟪u,R⟫_ℝ|/‖u‖)]

omit [InnerProductSpace ℝ E] in
theorem latest (W : ℝ) (x : ℕ → E) (i : ℕ) :
    keep W x i = x 0 ∨ ∃ j < i, hit W x j = 1 ∧ keep W x i = x (j+1) := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
    rw [keep.eq_2]
    split
    · rename_i h
      exact .inr ⟨i,by omega,ite_eq_left h,rfl⟩
    rcases ih with h|⟨j,hj,hx,hp⟩
    · exact .inl h
    exact .inr ⟨j,by omega,hx,hp⟩

theorem cover {W : ℝ} (hW : 0 ≤ W) (x : ℕ → E) {n k : ℕ} (hk : 0 < k)
    {D : ℝ} (hd : ∀ i ≤ n, ‖x i - x 0‖^2 ≤ D) {R : E} (hR : ‖R‖ ≤ 2)
    {i : ℕ} (hi : i ≤ n) :
    (max (2*|⟪x i - x 0,R⟫_ℝ| - 4*W - D) 0)^k ≤ ∑ j ∈ range n, paid W x R k j := by
  have hp (j : ℕ) (_ : j ∈ range n) : 0 ≤ paid W x R k j := by
    unfold paid hit proj
    split <;> positivity
  have he : ‖x i - keep W x i‖ ≤ W := by
    cases i with
    | zero => simpa [keep] using hW
    | succ j =>
      rw [keep.eq_2]
      split
      · simpa using hW
      · rename_i h
        exact le_of_not_ge h
  have hu : |⟪x i-x 0,R⟫_ℝ| ≤ 2*W + |⟪keep W x i - x 0,R⟫_ℝ| := by
    rw [show x i - x 0 = (x i-keep W x i)+(keep W x i-x 0) by abel,inner_add_left]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans ((mul_le_mul he hR (norm_nonneg _) hW).trans_eq
        (mul_comm _ _))) le_rfl)
  rcases latest W x i with h|⟨j,hj,h₁,h₂⟩
  · simp only [h,sub_self,inner_zero_left,abs_zero,add_zero] at hu
    rw [max_eq_right (by linarith only [hu,hd i hi,sq_nonneg ‖x i-x 0‖]),zero_pow hk.ne']
    exact sum_nonneg hp
  rw [h₂] at hu
  refine le_trans ?_ (single_le_sum hp (mem_range.mpr (hj.trans_le hi)))
  rw [paid,h₁,one_mul]
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le (by linarith only [hu,projBound (x (j+1) - x 0) R, hd (j+1) (by omega)])
    (sq_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem expectedCount {W : ℝ} (hW : 0 ≤ W) (X : Ω → ℕ → E) {n : ℕ}
    (hb : ∀ᵐ ω ∂P, ‖X ω n‖ ≤ 1)
    (hi : ∀ i < n, Integrable (fun ω => hit W (X ω) i) P)
    (hg : ∀ i < n, Integrable (fun ω => gain W (X ω) i) P ∧
      (∫ ω, gain W (X ω) i ∂P) = 0) :
    W^2 * (∑ i ∈ range n, ∫ ω, hit W (X ω) i ∂P) ≤ 1 := by
  have hh (i : ℕ) (h : i ∈ range n) := hi i (mem_range.mp h)
  have hu (i : ℕ) (h : i ∈ range n) := (hg i (mem_range.mp h)).1
  have ha : ∀ᵐ ω ∂P, W^2 * (∑ i ∈ range n, hit W (X ω) i) +
      2 * (∑ i ∈ range n, gain W (X ω) i) ≤ 1 :=
    hb.mono (fun ω h => count hW (X ω) h)
  have h := integral_mono_ae (((integrable_finsetSum _ hh).const_mul (W^2)).add
    ((integrable_finsetSum _ hu).const_mul 2)) (integrable_const 1) ha
  simp only [Pi.add_apply] at h
  rw [integral_add ((integrable_finsetSum _ hh).const_mul _)
    ((integrable_finsetSum _ hu).const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ hh,integral_finsetSum _ hu,
    sum_eq_zero (fun i h => (hg i (mem_range.mp h)).2),
    mul_zero,add_zero,integral_const,probReal_univ,one_smul] at h
  exact h

theorem uniform {W L : ℝ} (hW : 0 < W) (hW' : W ≤ 1) (hL : 0 ≤ L)
    (X : Ω → ℕ → E) (R : Ω → E) {n k : ℕ} (hk : 2 ≤ k)
    (hb : ∀ᵐ ω ∂P, ‖X ω n‖ ≤ 1) (hr : ∀ᵐ ω ∂P, ‖R ω‖ ≤ 2)
    (hi : ∀ i < n, Integrable (fun ω => hit W (X ω) i) P)
    (hg : ∀ i < n, Integrable (fun ω => gain W (X ω) i) P ∧
      (∫ ω, gain W (X ω) i ∂P) = 0)
    (hp : ∀ i < n, Integrable (fun ω => paid W (X ω) (R ω) k i) P ∧
      (∫ ω, paid W (X ω) (R ω) k i ∂P) ≤
        (L*W^2)^k * ∫ ω, hit W (X ω) i ∂P)
    (D : Ω → ℝ) (hd : ∀ᵐ ω ∂P, ∀ i ≤ n, ‖X ω i - X ω 0‖^2 ≤ D ω)
    (t : Ω → ℕ) (ht : ∀ᵐ ω ∂P, t ω ≤ n) :
    (∫ ω, (max (2*|⟪X ω (t ω) - X ω 0,R ω⟫_ℝ| - 4*W - D ω) 0)^k ∂P) ≤ (L*W)^k := by
  have hu (i : ℕ) (h : i ∈ range n) := (hp i (mem_range.mp h)).1
  refine (integral_mono_of_nonneg (.of_forall (fun ω => pow_nonneg (le_max_right _ _) k))
    (integrable_finsetSum _ hu) ?_).trans ?_
  · filter_upwards [hd,hr,ht] with ω h₁ h₂ h₃
    exact cover hW.le (X ω) (by omega) h₁ h₂ h₃
  rw [integral_finsetSum _ hu]
  refine (sum_le_sum fun i h => (hp i (mem_range.mp h)).2).trans ?_
  rw [← mul_sum,show (L*W^2)^k = (L*W)^k*W^k by rw [← mul_pow]; ring,mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  have hm : 0 ≤ ∑ i ∈ range n, ∫ ω, hit W (X ω) i ∂P :=
    sum_nonneg fun i _ => integral_nonneg fun _ => by unfold hit; split <;> simp
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hW.le hW' hk) hm).trans
    (expectedCount hW.le X hb hi hg)

variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → E}

omit [InnerProductSpace ℝ E] in
theorem adapted (W : ℝ) (hX : StronglyAdapted ℱ X) (i : ℕ) :
    StronglyMeasurable[ℱ i] (fun ω => keep W (fun j => X j ω) i) := by
  induction i with
  | zero => exact hX 0
  | succ i ih =>
    have h := ih.mono (ℱ.mono (Nat.le_succ i))
    have he := measurableSet_le (measurable_const (a := W))
      (((hX (i+1)).sub h).norm.measurable)
    simp only [keep.eq_2]
    exact StronglyMeasurable.ite he (hX (i+1)) h

variable [CompleteSpace E]

theorem martingaleGain (W : ℝ) (hX : Martingale X ℱ P)
    (hb : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1) (i : ℕ) :
    Integrable (fun ω => gain W (fun j => X j ω) i) P ∧
    (∫ ω, gain W (fun j => X j ω) i ∂P) = 0 := by
  let C := fun ω => keep W (fun j => X j ω) i
  let Z := X (i+1) - X i
  have hC : StronglyMeasurable[ℱ i] C := adapted W hX.stronglyAdapted i
  have hB : ∀ᵐ ω ∂P, ‖C ω‖ ≤ 1 := by
    filter_upwards [ae_all_iff.mpr hb] with ω hw
    unfold C
    rcases latest W (fun j => X j ω) i with h|⟨j,_,_,h⟩ <;> rw [h] <;> exact hw _
  have hZ : Integrable Z P := (hX.integrable _).sub (hX.integrable _)
  have hz : P[Z|ℱ i] =ᵐ[P] (fun _ => (0:E)) := by
    filter_upwards [condExp_sub (hX.integrable (i+1)) (hX.integrable i) (ℱ i),
      hX.condExp_ae_eq (Nat.le_succ i), hX.condExp_ae_eq (le_refl i)] with ω h h₁ h₂
    simpa only [Pi.sub_apply,h₁,h₂,sub_self] using h
  have he : Integrable (fun ω => ⟪C ω,Z ω⟫_ℝ) P := by
    refine hZ.norm.mono' ((hC.mono (ℱ.le i)).aestronglyMeasurable.inner
      hZ.aestronglyMeasurable) ?_
    filter_upwards [hB] with ω hw
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)
  have h : (∫ ω, ⟪C ω,Z ω⟫_ℝ ∂P) = 0 := by
    refine (integral_condExp (ℱ.le i)).symm.trans ?_
    suffices P[fun ω => ⟪C ω,Z ω⟫_ℝ|ℱ i] =ᵐ[P] fun _ => 0 from
      (integral_congr_ae this).trans (integral_zero _ _)
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hC he hZ,hz]
      with ω hw hv
    rw [hv,map_zero] at hw
    exact hw
  have hf : (fun ω => gain W (fun j => X j ω) i) = fun ω => ⟪C ω,Z ω⟫_ℝ := by
    funext ω
    exact real_inner_comm _ _
  rw [hf]
  exact ⟨he,h⟩

end
end SKSharp.Exit
