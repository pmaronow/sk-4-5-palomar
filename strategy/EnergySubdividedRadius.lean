module
public import EnergyRadius
public import EnergySubdivision
public import LowerChainRadius

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

theorem radiusEnergyPrice_nonneg (D : Trial) (hρ : 0 < D.ρ) {v P C ξ : ℝ}
    (hv : 0 < v) (hC : 0 ≤ C) (hξ : 0 < ξ) (n : ℕ) : 0 ≤ radiusEnergyPrice D v P C ξ n := by
  have hM := clockMass_pos D hρ
  unfold radiusEnergyPrice
  positivity

theorem elapsedClock_left_le (D : Trial) {a b t : Level} (hab : a ≤ b) (hbt : b ≤ t) :
    elapsedClock D b t ≤ elapsedClock D a t := by
  unfold elapsedClock
  apply mul_le_mul_of_nonneg_left _ (clockMass_nonneg D)
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun _ _ h => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ _) (Paper.parisiCDF_monotone _ h) 2
  exact intervalIntegral.integral_mono_interval hab hbt le_rfl (.of_forall fun _ => sq_nonneg _) hm.intervalIntegrable

theorem innovation_moment_scale (D : Trial) (a b : Level) {k : ℕ} {B : ℝ}
    (h : MomentBound (Path.law D) k (Flank.mass D a b) B) :
    MomentBound (Path.law D) k (energyIntegral D a b) (clockMass D.N D.β D.ρ*B) := by
  have h' := h.scale (clockMass D.N D.β D.ρ)
  have he : (fun ω => clockMass D.N D.β D.ρ*Flank.mass D a b ω) = energyIntegral D a b :=
    funext fun ω => (energyIntegral_scale D a b ω).symm
  rw [he,abs_of_nonneg (clockMass_nonneg D)] at h'
  exact h'

theorem innovation_moment_unscale (D : Trial) (hρ : 0 < D.ρ) (a b : Level) {k : ℕ} {B : ℝ}
    (h : MomentBound (Path.law D) k (energyIntegral D a b) (clockMass D.N D.β D.ρ*B)) :
    MomentBound (Path.law D) k (Flank.mass D a b) B := by
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := clockMass_pos D hρ
  have h' := h.scale M⁻¹
  have he : (fun ω => M⁻¹*energyIntegral D a b ω) = Flank.mass D a b := by
    funext ω
    rw [energyIntegral_scale,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
    rfl
  rw [he,abs_of_nonneg (inv_nonneg.mpr hM.le),← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul] at h'
  exact h'

theorem windowInnovation_radius_subdivision (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η v P C W ξ : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hP : 0 ≤ P) (hC : 0 ≤ C) (hw : W ∈ Ioc (0:ℝ) 1) (hξ : 0 < ξ)
    (a b t : Level) (hab : a ≤ b) (hbt : b<t) (hCDF : v ≤ cdf D a) (n : ℕ)
    (hNear : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x≤y → (y:ℝ)-x≤η →
       (D.profile.val : Measure Level).real (nearSupport η x y) ≤ v/(20*((n:ℝ)+2)))
    (hTail : ∀ q ∈ Icc a b, tailClock D η q ≤ P) (hWidth : (b:ℝ)-a ≤ C*W)
    (hClock : ξ ≤ elapsedClock D b t*W^2) :
    MomentBound (Path.law D) (n+2) (Flank.mass D a b)
      (4*(1/η+1)*radiusEnergyPrice D v P C ξ n*Flank.radius D W (n+2) a t) := by
  let N : ℕ := Nat.ceil (1/η)
  let q := uniformMesh a b N
  let E := radiusEnergyPrice D v P C ξ n
  let B := Flank.radius D W (n+2) a t
  let M := clockMass D.N D.β D.ρ
  have hN₀ : 0 < N := Nat.ceil_pos.mpr (one_div_pos.mpr hη)
  have hN₁ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN₀
  have hN₂ : (N:ℝ) ≤ 1/η+1 := (Nat.ceil_lt_add_one (one_div_nonneg.mpr hη.le)).le
  have hStep : 1/(N:ℝ) ≤ η := by
    have h := Nat.le_ceil (1/η)
    exact (div_le_iff₀ hN₁).mpr (((div_le_iff₀ hη).mp h).trans_eq (mul_comm _ _))
  have hE : 0 ≤ E := radiusEnergyPrice_nonneg D hρ hv hC hξ n
  have hB : 0 ≤ B := hw.1.le.trans (Flank.le_radius D W (n+2) a t)
  have hM : 0 ≤ M := clockMass_nonneg D
  have hp : 0 < n+2 := by omega
  have h (i : ℕ) (hi : i<N) : MomentBound (Path.law D) (n+2) (energyIntegral D (q i) (q (i+1))) (M*(4*E*B)) := by
    have hq := uniformMesh_mem hab hN₀ hi.le
    have hr := uniformMesh_mem hab hN₀ (Nat.succ_le_of_lt hi)
    have hqr := uniformMesh_mono hab N i.le_succ
    have hrt := hr.2.trans_lt hbt
    have hV := hCDF.trans (Paper.parisiCDF_monotone _ hq.1)
    have hNear' := hNear _ hq _ hr hqr ((uniformMesh_length hab hN₀ hi).trans hStep)
    have hTail' (s : Level) (hs : s ∈ Icc (q i) (q (i+1))) := hTail s ⟨hq.1.trans hs.1,hs.2.trans hr.2⟩
    have hWidth' : (q (i+1):ℝ)-q i ≤ C*W :=
      (sub_le_sub (show (q (i+1):ℝ)≤b from hr.2) (show (a:ℝ)≤q i from hq.1)).trans hWidth
    have hClock' : ξ ≤ elapsedClock D (q (i+1)) t*W^2 :=
      hClock.trans (mul_le_mul_of_nonneg_right (elapsedClock_left_le D hr.2 hbt.le) (sq_nonneg _))
    have hL := windowInnovation_radius D hN hρ hη hv hP hC hw hξ (q i) (q (i+1)) t
      hqr hrt hV n hNear' hTail' hWidth' hClock'
    have hR := LowerChain.radius_left_le D hN hρ hw.1.le hq.1 (hqr.trans hrt.le) hp
    refine innovation_moment_scale D _ _ (hL.enlarge ?_)
    change E*Flank.radius D W (n+2) (q i) t ≤ 4*E*B
    exact (mul_le_mul_of_nonneg_left hR hE).trans_eq (by unfold B; ring)
  have hSum := meshEnergy_moment D q N (n+2) hp h
  change MomentBound (Path.law D) (n+2) (energyIntegral D (uniformMesh a b N 0) (uniformMesh a b N N)) _ at hSum
  rw [uniformMesh_zero,uniformMesh_end a b hN₀] at hSum
  apply innovation_moment_unscale D hρ a b
  refine hSum.enlarge ?_
  have he := mul_le_mul_of_nonneg_right hN₂ (show 0 ≤ M*(4*E*B) from mul_nonneg hM (by positivity))
  exact he.trans_eq (by unfold M E B; ring)

end
end SKSharp.Energy
