module
public import EnergyAbsorb
public import FlankRadius

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem disp_bounds (D : Trial) {a b : Level} (hab : a ≤ b) (ω : Path.Point D) :
    Path.disp D a b ω ∈ Icc (0:ℝ) 4 := by
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  let _ : Nonempty (Icc a b) := ⟨i⟩
  have h0 : 0 ≤ Path.disp D a b ω := (sq_nonneg _).trans (Path.leDisp D ω i)
  refine ⟨h0,ciSup_le fun j => ?_⟩
  have hd : ‖Path.x D j.1 ω-Path.x D a ω‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (Path.meanNorm D j.1 ω) (Path.meanNorm D a ω)).trans_eq (by norm_num))
  exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by norm_num)

theorem disp_right_mono (D : Trial) {a b t : Level} (hab : a ≤ b) (hbt : b ≤ t)
    (ω : Path.Point D) : Path.disp D a b ω ≤ Path.disp D a t ω := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  exact ciSup_le fun i => Path.leDisp D ω (⟨i.val,i.2.1,i.2.2.trans hbt⟩ : Icc a t)

theorem disp_norm_right_mono (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b t : Level}
    (hab : a ≤ b) (hbt : b ≤ t) (k : ℕ) :
    lpNorm (Path.disp D a b) (k:ENNReal) (Path.law D) ≤ lpNorm (Path.disp D a t) (k:ENNReal) (Path.law D) := by
  have hd : MemLp (Path.disp D a t) (k:ENNReal) (Path.law D) :=
    MemLp.of_bound (Path.dispMeas hN hρ (hab.trans hbt)).aestronglyMeasurable 4 (.of_forall fun ω =>
      (Real.norm_of_nonneg (disp_bounds D (hab.trans hbt) ω).1).trans_le (disp_bounds D (hab.trans hbt) ω).2)
  exact lpNorm_mono_real hd fun ω => (Real.norm_of_nonneg (disp_bounds D hab ω).1).trans_le (disp_right_mono D hab hbt ω)

def radiusEnergyPrice (D : Trial) (v P C ξ : ℝ) (n : ℕ) : ℝ :=
  let k := (n:ℝ)+2
  k/(v*clockMass D.N D.β D.ρ)*(14+4*k+8640*k/ξ+8640*k^2*P^2*C/v)

theorem windowInnovation_radius (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η v P C W ξ : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hP : 0 ≤ P) (hC : 0 ≤ C) (hw : W ∈ Ioc (0:ℝ) 1) (hξ : 0 < ξ)
    (a b t : Level) (hab : a ≤ b) (hbt : b<t) (hCDF : v ≤ cdf D a) (n : ℕ)
    (hNear : (D.profile.val : Measure Level).real (nearSupport η a b) ≤ v/(20*((n:ℝ)+2)))
    (hTail : ∀ q ∈ Icc a b, tailClock D η q ≤ P) (hWidth : (b:ℝ)-a ≤ C*W)
    (hClock : ξ ≤ elapsedClock D b t*W^2) :
    MomentBound (Path.law D) (n+2) (fun ω => ∫ x in (a:ℝ)..(b:ℝ), Path.innovation D (realLevel x) ω)
      (radiusEnergyPrice D v P C ξ n * Flank.radius D W (n+2) a t) := by
  let k := (n:ℝ)+2
  let p := n+2
  let O := lpNorm (scoreOscillation D a b) (p:ENNReal) (Path.law D)
  let T := lpNorm (traceIntegral D a b) (p:ENNReal) (Path.law D)
  let L := lpNorm (Path.disp D a t) (p:ENNReal) (Path.law D)
  let F := 8640*k^2*P^2*((b:ℝ)-a)/v
  let B := Flank.radius D W p a t
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 ≤ L := lpNorm_nonneg
  have hT : T ≤ 4*k*L := (traceMoment D hN hρ hab n).trans
    (mul_le_mul_of_nonneg_left (disp_norm_right_mono D hN hρ hab hbt.le p) (by positivity))
  have hD : 0 < elapsedClock D b t*W := mul_pos (Path.positive hρ hbt) hw.1
  have hO₀ := scoreOscillation_moment D hN hρ hab hbt hw p (by unfold p; omega)
  have hpK : (p:ℝ) = k := by simp [p,k]
  rw [hpK] at hO₀
  have hClockPrice : 8640*k/(elapsedClock D b t*W) ≤ (8640*k/ξ)*W := by
    rw [div_mul_eq_mul_div]
    refine (div_le_div_iff₀ hD hξ).mpr ?_
    calc
      8640*k*ξ ≤ 8640*k*(elapsedClock D b t*W^2) := mul_le_mul_of_nonneg_left hClock (by positivity)
      _ = _ := by ring
  have hO : O ≤ 8*W+6*L+(8640*k/ξ)*W := by
    refine hO₀.trans ?_
    change 8*W+6*L+2*(4320*k/(elapsedClock D b t*W)) ≤ _
    rw [show 2*(4320*k/(elapsedClock D b t*W)) = 8640*k/(elapsedClock D b t*W) by ring]
    exact add_le_add le_rfl hClockPrice
  have hF : F ≤ (8640*k^2*P^2*C/v)*W := by
    have h := mul_le_mul_of_nonneg_left hWidth (show 0 ≤ 8640*k^2*P^2/v by positivity)
    unfold F
    convert h using 1 <;> ring
  have hB₁ : W ≤ B := Flank.le_radius D W p a t
  have hB₂ : L ≤ B := by
    unfold B Flank.radius
    exact (le_add_of_nonneg_left hw.1.le).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hBound : O+T+F ≤ (14+4*k+8640*k/ξ+8640*k^2*P^2*C/v)*B := by
    calc
      _ ≤ (8+8640*k/ξ+8640*k^2*P^2*C/v)*W + (6+4*k)*L := by linarith only [hO,hT,hF]
      _ ≤ (8+8640*k/ξ+8640*k^2*P^2*C/v)*B + (6+4*k)*B :=
        add_le_add (mul_le_mul_of_nonneg_left hB₁ (by positivity)) (mul_le_mul_of_nonneg_left hB₂ (by positivity))
      _ = _ := by ring
  apply (windowInnovation_moment D hN hρ hη hv hP a b hab hCDF n hNear hTail).enlarge
  unfold radiusEnergyPrice
  change k/(v*clockMass D.N D.β D.ρ)*(O+T+F) ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hBound (by positivity [clockMass_pos D hρ])

end
end SKSharp.Energy
