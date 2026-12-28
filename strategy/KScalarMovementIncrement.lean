module
public import KScalarMovementAlgebra

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativeFollowup
open scoped Classical BigOperators NNReal

namespace SKSharp.Scalar
noncomputable section

theorem retainedCrossing_jetBound (n : ℕ) (B : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin n → ℝ → ℝ) (j : ∀ i, BoundedPayoffJet (F i)),
      (∀ i, (j i).bound ≤ B ∧ (j i).firstBound ≤ B ∧ (j i).secondBound ≤ B) →
      ∀ x, ‖retainedCrossing (fun i => F i x) (fun i => (j i).first x) (fun i => (j i).first x)‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    simp [retainedCrossing]
  | succ n ih =>
    obtain ⟨C,hC₀,hC⟩ := ih
    obtain ⟨D,hD⟩ := indexedPayoffJet_uniform n B
    refine ⟨2*(B:ℝ)*D+(B:ℝ)*C,by positivity,?_⟩
    intro F j hj x
    let Fb (i : Fin n) := F i.succ
    let jb (i : Fin n) := j i.succ
    let J := indexedPayoffJet Fb jb
    have hNot (i : Fin n) : (jb i).bound ≤ B ∧ (jb i).firstBound ≤ B ∧ (jb i).secondBound ≤ B := hj i.succ
    have hJ : ‖J.first x‖ ≤ D := (J.firstBounded x).trans (NNReal.coe_le_coe.mpr (hD Fb jb hNot).2.1)
    have h₁ : ‖(j 0).first x‖ ≤ B := ((j 0).firstBounded x).trans (NNReal.coe_le_coe.mpr (hj 0).2.1)
    have h₀ : ‖F 0 x‖ ≤ B := ((j 0).bounded x).trans (NNReal.coe_le_coe.mpr (hj 0).1)
    rw [retainedCrossing_succ,←indexedPayoffJet_first Fb jb]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(2:ℝ)‖ = 2 := by norm_num
    simp only [norm_mul,h2]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (2:ℝ))) hJ
      (norm_nonneg _) (mul_nonneg (by norm_num) B.coe_nonneg))
      (mul_le_mul h₀ (hC Fb jb hNot x) (norm_nonneg _) B.coe_nonneg)

def indexedContinuationDefect {n : ℕ} (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (F : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  compactTransition β μ a b (fun y => ∏ i,F i y) x - ∏ i,compactTransition β μ a b (F i) x

set_option maxHeartbeats 1200000 in

theorem indexedContinuationDefect_approx (β : ℝ) (hβ : β ≠ 0) (n : ℕ) (B : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) (a b : Paper.Overlap), a ≤ b →
      ∀ (F : Fin n → ℝ → ℝ) (j : ∀ i, BoundedPayoffJet (F i)),
      (∀ i, (j i).bound ≤ B ∧ (j i).firstBound ≤ B ∧ (j i).secondBound ≤ B) → ∀ x,
      let δ := (b:ℝ)-a
      |indexedContinuationDefect β μ a b F x -
        β^2*δ/2*retainedCrossing (fun i => F i x) (fun i => (j i).first x) (fun i => (j i).first x)|
        ≤ K*δ*Real.sqrt δ := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro μ a b _ F j _ x
    simp [indexedContinuationDefect,retainedCrossing]
  | succ n ih =>
    obtain ⟨K,hK₀,hK⟩ := ih
    obtain ⟨D,hD⟩ := indexedPayoffJet_uniform n B
    obtain ⟨C,hC₀,hC⟩ := retainedCrossing_jetBound n B
    obtain ⟨L,hL₀,hL⟩ := transition_covariance_C1_quadratic β hβ (max B D) (max B D)
    let E := Real.sqrt (2*β^2+2*β^4)
    refine ⟨L+(B:ℝ)*K+(B:ℝ)*E*(β^2/2)*C,by positivity,?_⟩
    intro μ a b hab F j hj x
    let Fb (i : Fin n) := F i.succ
    let jb (i : Fin n) := j i.succ
    let G (y : ℝ) := ∏ i,Fb i y
    let J := indexedPayoffJet Fb jb
    have hNot (i : Fin n) : (jb i).bound ≤ B ∧ (jb i).firstBound ≤ B ∧ (jb i).secondBound ≤ B := hj i.succ
    obtain ⟨hJ₀,hJ₁,hJ₂⟩ := hD Fb jb hNot
    have hj₀ := hj 0
    let δ := (b:ℝ)-a
    have hδ : 0 ≤ δ := sub_nonneg.mpr hab
    let P := retainedCrossing (fun i => Fb i x) (fun i => (jb i).first x) (fun i => (jb i).first x)
    let T := compactTransition β μ a b (F 0) x
    let E₀ := compactTransition β μ a b (F 0 * G) x-T*compactTransition β μ a b G x-
      β^2*δ*(j 0).first x*J.first x
    let E₁ := indexedContinuationDefect β μ a b Fb x-β^2*δ/2*P
    let E₂ := (T-F 0 x)*(β^2*δ/2*P)
    have hE₀ : |E₀| ≤ L*δ*Real.sqrt δ := by
      simp only [E₀,T,compactTransition_of_le β μ hab,δ]
      exact hL μ a b hab (F 0) (j 0).first G J.first (j 0).hasFirst J.hasFirst
        ((j 0).firstLipschitz.weaken (hj₀.2.2.trans (le_max_left _ _)))
        (J.firstLipschitz.weaken (hJ₂.trans (le_max_right _ _)))
        (fun y => ((j 0).firstBounded y).trans (NNReal.coe_le_coe.mpr (hj₀.2.1.trans (le_max_left _ _))))
        (fun y => (J.firstBounded y).trans (NNReal.coe_le_coe.mpr (hJ₁.trans (le_max_right _ _))))
        _ _ (j 0).bounded J.bounded x
    have hE₁ : |E₁| ≤ K*δ*Real.sqrt δ := hK μ a b hab Fb jb hNot x
    have hT : |T| ≤ B := (Real.norm_eq_abs _).symm ▸
      (compactTransition_bound β μ a b (j 0).bounded x).trans (NNReal.coe_le_coe.mpr hj₀.1)
    have hTF : |T-F 0 x| ≤ (B:ℝ)*E*Real.sqrt δ :=
      (compactTransition_displacement β hβ μ a b hab (j 0) x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hj₀.2.1)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hP : |P| ≤ C := by simpa only [P,Real.norm_eq_abs] using hC Fb jb hNot x
    have hE₂ : |E₂| ≤ ((B:ℝ)*E*(β^2/2)*C)*δ*Real.sqrt δ := by
      have hN : 0 ≤ β^2*δ/2 := by positivity
      rw [show E₂ = (T-F 0 x)*((β^2*δ/2)*P) from rfl,abs_mul,abs_mul,abs_of_nonneg hN]
      exact (mul_le_mul hTF (mul_le_mul_of_nonneg_left hP hN) (by positivity) (by positivity)).trans_eq (by ring)
    have hEq : indexedContinuationDefect β μ a b F x -
        β^2*δ/2*retainedCrossing (fun i => F i x) (fun i => (j i).first x) (fun i => (j i).first x) =
        E₀+T*E₁+E₂ := by
      have hF : (fun y => ∏ i,F i y) = F 0*G := by
        funext y
        exact Fin.prod_univ_succ _
      have hcross : retainedCrossing (fun i => F i x) (fun i => (j i).first x) (fun i => (j i).first x) =
          2*(j 0).first x*J.first x+F 0 x*P := by
        rw [retainedCrossing_succ,indexedPayoffJet_first Fb jb]
      rw [indexedContinuationDefect,hF]
      simp only [Fin.prod_univ_succ,hcross,E₀,E₁,E₂,indexedContinuationDefect,Fb,G,T]
      ring
    change |indexedContinuationDefect β μ a b F x -
      β^2*δ/2*retainedCrossing (fun i => F i x) (fun i => (j i).first x) (fun i => (j i).first x)| ≤ _
    rw [hEq]
    have hTE₁ : |T*E₁| ≤ (B:ℝ)*(K*δ*Real.sqrt δ) := by
      rw [abs_mul]
      exact mul_le_mul hT hE₁ (abs_nonneg _) B.coe_nonneg
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hE₀ hTE₁)) hE₂)).trans_eq (by ring)

end
end SKSharp.Scalar
