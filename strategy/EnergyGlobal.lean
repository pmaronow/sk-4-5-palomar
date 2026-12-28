module
public import EnergyRadius
public import EnergySubdivision

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 675000
set_option backward.isDefEq.respectTransparency false

def smallWindowEnergyPrice (η v : ℝ) (n : ℕ) : ℝ :=
  let k := (n:ℝ)+2
  k/v*(6+16*k+8640*k^2/(v^3*η))

theorem smallWindowEnergy_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η v : ℝ}
    (hη : 0 < η) (hv : 0 < v) (a b : Level) (hab : a ≤ b) (hCDF : v ≤ cdf D a) (n : ℕ)
    (hNear : (D.profile.val : Measure Level).real (nearSupport η a b) ≤ v/(20*((n:ℝ)+2))) :
    MomentBound (Path.law D) (n+2) (energyIntegral D a b) (smallWindowEnergyPrice η v n) := by
  let k := (n:ℝ)+2
  let p := n+2
  let P := Real.sqrt (1/(v^2*η))
  let O := lpNorm (scoreOscillation D a b) (p:ENNReal) (Path.law D)
  let T := lpNorm (traceIntegral D a b) (p:ENNReal) (Path.law D)
  have hp : 0 < p := by unfold p; omega
  have hk : 0 < k := by unfold k; positivity
  have hh : 0 ≤ v^2*η := by positivity
  have hU : ∀ q ∈ Icc a b, tailClock D η q ≤ P := fun q hq =>
    tailClock_bound D hρ hη hv q (hCDF.trans (Paper.parisiCDF_monotone _ hq.1))
  have hNrm := windowEnergy_norm D hN hρ hη hv (Real.sqrt_nonneg _) a b hab hCDF n hNear hU
  have hO : O ≤ 6 := by
    have hc := MomentBound.const (Path.law D) p (6:ℝ)
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤6)] at hc
    have ho := hc.mono (measurable_scoreOscillation D hN hρ hab).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [abs_of_nonneg (scoreOscillation_bounds D hab ω).1,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
        exact (scoreOscillation_bounds D hab ω).2)
    exact ho.norm hp
  have hT : T ≤ 16*k := (traceMoment D hN hρ hab n).trans
    ((mul_le_mul_of_nonneg_left ((Flank.trivial_disp hN hρ hab p).norm hp) (by positivity)).trans_eq (by ring))
  have hF : 8640*k^2*P^2*((b:ℝ)-a)/v ≤ 8640*k^2/(v^3*η) := by
    have hp2 : P^2 = 1/(v^2*η) := Real.sq_sqrt (div_nonneg zero_le_one hh)
    rw [hp2]
    calc
      _ ≤ 8640*k^2*(1/(v^2*η))*1/v := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (level_length_le_one a b) (by positivity)) hv.le
      _ = _ := by field_simp [hv.ne',hη.ne']
  have hFull : 0 ≤ smallWindowEnergyPrice η v n := by unfold smallWindowEnergyPrice; positivity
  apply (MomentBound.iff_norm hp (energyIntegral_bounded D (show (a:ℝ) ≤ b from hab)) hFull).mpr
  refine hNrm.trans ?_
  change k/v*(O+T+8640*k^2*P^2*((b:ℝ)-a)/v) ≤ k/v*(6+16*k+8640*k^2/(v^3*η))
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hO hT) hF) (by positivity)

def globalEnergyPrice (η v : ℝ) (n : ℕ) : ℝ := (1/η+1)*smallWindowEnergyPrice η v n

theorem globalEnergy_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η v : ℝ}
    (hη : 0 < η) (hv : 0 < v) (a b : Level) (hab : a ≤ b) (hCDF : v ≤ cdf D a) (n : ℕ)
    (hNear : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → (y:ℝ)-x ≤ η →
      (D.profile.val : Measure Level).real (nearSupport η x y) ≤ v/(20*((n:ℝ)+2))) :
    MomentBound (Path.law D) (n+2) (energyIntegral D a b) (globalEnergyPrice η v n) := by
  let N : ℕ := Nat.ceil (1/η)
  let q := uniformMesh a b N
  have hN₀ : 0 < N := Nat.ceil_pos.mpr (one_div_pos.mpr hη)
  have hN₁ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN₀
  have hN₂ : (N:ℝ) ≤ 1/η+1 := (Nat.ceil_lt_add_one (one_div_nonneg.mpr hη.le)).le
  have hStep : 1/(N:ℝ) ≤ η := by
    have h := Nat.le_ceil (1/η)
    have he : 1 ≤ (N:ℝ)*η := (div_le_iff₀ hη).mp h
    exact (div_le_iff₀ hN₁).mpr (he.trans_eq (mul_comm _ _))
  have hMono := uniformMesh_mono hab N
  have hp : 0 < n+2 := by omega
  have hB : 0 ≤ smallWindowEnergyPrice η v n := by unfold smallWindowEnergyPrice; positivity
  have h (i : ℕ) (hi : i<N) : MomentBound (Path.law D) (n+2) (energyIntegral D (q i) (q (i+1)))
      (smallWindowEnergyPrice η v n) := by
    have hq := uniformMesh_mem hab hN₀ hi.le
    have hr := uniformMesh_mem hab hN₀ (Nat.succ_le_of_lt hi)
    have hqr := hMono i.le_succ
    exact smallWindowEnergy_moment D hN hρ hη hv (q i) (q (i+1)) hqr
      (hCDF.trans (Paper.parisiCDF_monotone _ hq.1)) n
      (hNear _ hq _ hr hqr ((uniformMesh_length hab hN₀ hi).trans hStep))
  have m := meshEnergy_moment D q N (n+2) hp h
  change MomentBound (Path.law D) (n+2) (energyIntegral D (uniformMesh a b N 0) (uniformMesh a b N N)) _ at m
  rw [uniformMesh_zero,uniformMesh_end a b hN₀] at m
  exact m.enlarge (mul_le_mul_of_nonneg_right hN₂ hB)

theorem globalInnovation_density (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {v L : ℝ}
    (hv : 0 < v) (hL : 0 < L) (a b : Level) (hab : a ≤ b) (hCDF : v ≤ cdf D a) (n : ℕ)
    (hDensity : ∀ η : ℝ, 0 < η → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D.profile.val : Measure Level).real (nearSupport η x y) ≤ L*((y:ℝ)-x+η)) :
    MomentBound (Path.law D) (n+2) (fun ω => ∫ x in (a:ℝ)..(b:ℝ),Path.innovation D (realLevel x) ω)
      ((clockMass D.N D.β D.ρ)⁻¹*globalEnergyPrice (v/(40*((n:ℝ)+2)*L)) v n) := by
  let M := clockMass D.N D.β D.ρ
  let k := (n:ℝ)+2
  let η := v/(40*k*L)
  have hM : 0 < M := clockMass_pos D hρ
  have hk : 0 < k := by unfold k; positivity
  have hη : 0 < η := by unfold η; positivity
  have hh : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → (y:ℝ)-x ≤ η →
      (D.profile.val : Measure Level).real (nearSupport η x y) ≤ v/(20*k) := by
    intro x hx y hy hxy hdist
    refine (hDensity η hη x hx y hy hxy).trans ?_
    calc
      _ ≤ L*(η+η) := mul_le_mul_of_nonneg_left (add_le_add hdist le_rfl) hL.le
      _ = _ := by unfold η; field_simp [hk.ne',hL.ne']; ring
  have h := (globalEnergy_moment D hN hρ hη hv a b hab hCDF n hh).scale M⁻¹
  have he : (fun ω => M⁻¹*energyIntegral D a b ω) =
      (fun ω => ∫ x in (a:ℝ)..(b:ℝ),Path.innovation D (realLevel x) ω) := by
    funext ω
    rw [energyIntegral_scale,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
  rw [abs_of_nonneg (inv_nonneg.mpr hM.le),he] at h
  exact h

end
end SKSharp.Energy
