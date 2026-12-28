module
public import LowerWindowGeometry
public import LowerWindowScale

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.Path
noncomputable section
open SKSharp.LowerTruncation

theorem shifted_window_moments {β κ C K B : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) (z : ℕ) (hz : z ≤ 32) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {D : Trial} (_hN : 2 ≤ D.N) (_hρ : 0 < D.ρ) (_hβD : D.β = β)
      {v t : ℝ} (_hv : v ≤ 1) (_ht : 0 < t) (_ht₁ : t ≤ 1)
      (_hM : clockMass D.N D.β D.ρ = β^2/t^192)
      (_F : WindowGeometry D v (t^32) κ C K) (d : ℝ) (_hd : t^32 ≤ d) (_hd' : d+t^32 ≤ v-t^32)
      (_hA : ∀ s ∈ Icc (0:ℝ) (d+t^32), (∫ ω, (‖realPath D s ω‖^2)^(k+2) ∂law D) ≤ (B*d/t^z)^(k+2)),
      (∫ ω : Point D, |windowScore D (LowerDensity.windowLaw (freeMeasure D) d (t^32)) ω|^(2*(k+2)) ∂law D) ≤
        A*t^((93-z)*(k+2)) := by
  let p := k+2
  let m := 128*p
  let L := 1728*(max (C*16*((k:ℝ)+2)) 8)*B/(β^2*κ^2)
  let E := 2^p*(L^p+16^p*(10*m.factorial))
  let G := 16^p*β^2
  let W := 1+E+G
  let J := 1024*((k:ℝ)+2)+2
  let U := 4*K*(1+((k:ℝ)+2)^2)
  let W' := 3^(k+3)*J^(2*p)*W
  have hL : 0 ≤ L := by
    dsimp [L]
    have hA : 0 ≤ max (C*16*((k:ℝ)+2)) (8:ℝ) :=
      (by norm_num : (0:ℝ) ≤ 8).trans (le_max_right _ _)
    positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hW' : 0 < W' := by dsimp [W']; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨2^(2*p)*(U^p+2^(2*p))*W',by positivity,?_⟩
  intro D hN hρ hβD v t hv ht ht₁ hM F d hd hd' hA
  let h := t^32
  let e := 127-z
  let f := 125-z
  let g := 93-z
  let j := meshDepth p t
  let a := (B*d/t^z)^p
  have hh : 0 < h := pow_pos ht _
  have hdu : d ≤ 1 := by linarith only [hd',hv,hh]
  have hM' : clockMass D.N D.β D.ρ = D.β^2/t^192 :=
    hM.trans (congrArg (fun y : ℝ => y^2/t^192) hβD.symm)
  have hD₁ := direction_at_scale hρ ht ht₁ hd hκ hC hB hM' z e k
    (show e+z ≤ 127 by dsimp [e]; omega) (le_rfl : a ≤ (B*d/t^z)^(k+2))
  have hD : directionalBudget D d h κ (C/h) a t⁻¹ m k ≤ W*t^(e*p) := by
    dsimp only at hD₁
    rw [hβD] at hD₁
    exact hD₁.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith only [hG]) (by positivity))
  have hD₂ := smallTail_at_scale ht ht₁ hdu hM' e k (show e ≤ 127 by omega)
  have hT : smallTailBudget D d j k ≤ W*t^(e*p) := by
    rw [hβD] at hD₂
    exact hD₂.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith only [hE]) (by positivity))
  have hDir := direction_sum_at_scale ht ht₁ (show f+2 ≤ e by dsimp [e,f]; omega) hW.le hD hT
  have hDir' : roughDirectionBudget D d h κ (C/h) a t⁻¹ m k j ≤ W'*t^(f*p) := hDir
  have hSum := score_from_direction_at_scale ht ht₁ (show g+32 ≤ f by dsimp [f,g]; omega) hK hW'.le hDir'
  obtain ⟨hMass,hLeb,_hDom,hκb⟩ := F.window d hd hd'
  have hR : 0 < t⁻¹ := inv_pos.mpr ht
  have hm : 0 < m := by dsimp [m,p]; omega
  have hScore := rough_window_score D hN hρ (hh.trans_le hd) hh hd hκ
    (div_nonneg hC hh.le) (div_nonneg hK hh.le) hR hMass hκb hLeb F.cdf_lower m k j hm hA
  exact hScore.trans hSum

end
end SKSharp.Path
