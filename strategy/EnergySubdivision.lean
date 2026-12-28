module
public import EnergyBudget
public import PathLp

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def uniformMesh (a b : Level) (N i : ℕ) : Level :=
  realLevel ((a:ℝ)+((b:ℝ)-a)*((i:ℝ)/(N:ℝ)))

theorem uniformMesh_mono {a b : Level} (hab : a ≤ b) (N : ℕ) : Monotone (uniformMesh a b N) := by
  intro i j hij
  apply realLevel_mono
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _))
    (sub_nonneg.mpr hab)

theorem uniformMesh_zero (a b : Level) (N : ℕ) : uniformMesh a b N 0 = a := by
  simp only [uniformMesh,Nat.cast_zero,zero_div,mul_zero,add_zero,realLevel_endpoint]

theorem uniformMesh_end (a b : Level) {N : ℕ} (hN : 0 < N) : uniformMesh a b N N = b := by
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [uniformMesh,div_self hn,mul_one,add_sub_cancel,realLevel_endpoint]

theorem uniformMesh_mem {a b : Level} (hab : a ≤ b) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    uniformMesh a b N i ∈ Icc a b := by
  have hm := uniformMesh_mono hab N
  exact ⟨(uniformMesh_zero a b N).symm.trans_le (hm (Nat.zero_le _)),(hm hi).trans_eq (uniformMesh_end a b hN)⟩

theorem uniformMesh_coe {a b : Level} (hab : a ≤ b) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    (uniformMesh a b N i : ℝ) = (a:ℝ)+((b:ℝ)-a)*((i:ℝ)/(N:ℝ)) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hi₀ : 0 ≤ (i:ℝ)/(N:ℝ) := by positivity
  have hi₁ : (i:ℝ)/(N:ℝ) ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hi)
  have hba : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr hab
  have ha : 0 ≤ (a:ℝ)+((b:ℝ)-a)*((i:ℝ)/(N:ℝ)) := add_nonneg a.2.1 (mul_nonneg hba hi₀)
  have hb : (a:ℝ)+((b:ℝ)-a)*((i:ℝ)/(N:ℝ)) ≤ 1 := by
    calc
      _ ≤ (a:ℝ)+((b:ℝ)-a)*1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hi₁ hba)
      _ = (b:ℝ) := by ring
      _ ≤ 1 := b.2.2
  unfold uniformMesh realLevel
  rw [projIcc_of_mem zero_le_one ⟨ha,hb⟩]

theorem level_length_le_one (a b : Level) : (b:ℝ)-a ≤ 1 :=
  (sub_le_self (b:ℝ) a.2.1).trans b.2.2

theorem uniformMesh_length {a b : Level} (hab : a ≤ b) {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    (uniformMesh a b N (i+1):ℝ) - (uniformMesh a b N i:ℝ) ≤ 1/(N:ℝ) := by
  rw [uniformMesh_coe hab hN hi,uniformMesh_coe hab hN hi.le,Nat.cast_succ]
  calc
    _ = ((b:ℝ)-a)/(N:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (level_length_le_one a b) (Nat.cast_nonneg _)

theorem energyIntegral_add (D : Trial) (a b c : ℝ) (ω : Path.Point D) :
    energyIntegral D a b ω+energyIntegral D b c ω = energyIntegral D a c ω :=
  intervalIntegral.integral_add_adjacent_intervals ((energyRate_cont D ω).intervalIntegrable _ _)
    ((energyRate_cont D ω).intervalIntegrable _ _)

theorem meshEnergy_moment (D : Trial) (q : ℕ → Level) (N p : ℕ) (hp : 0 < p) {B : ℝ}
    (h : ∀ i<N, MomentBound (Path.law D) p (energyIntegral D (q i) (q (i+1))) B) :
    MomentBound (Path.law D) p (energyIntegral D (q 0) (q N)) (N*B) := by
  induction N with
  | zero =>
    have e : energyIntegral D (q 0) (q 0) = (fun _ => 0) := by
      funext ω
      exact intervalIntegral.integral_same
    rw [e,Nat.cast_zero,zero_mul]
    refine ⟨memLp_const (μ:=Path.law D) (p:=⊤) (0:ℝ),le_rfl,?_⟩
    simp [zero_pow hp.ne']
  | succ N ih =>
    have h₁ := ih (fun i hi => h i (hi.trans N.lt_succ_self))
    have h₂ := h N N.lt_succ_self
    have he : energyIntegral D (q 0) (q N) + energyIntegral D (q N) (q (N+1)) =
        energyIntegral D (q 0) (q (N+1)) := by
      funext ω
      exact energyIntegral_add D (q 0) (q N) (q (N+1)) ω
    have hm := h₁.add h₂ hp
    rw [he] at hm
    exact hm.enlarge (le_of_eq (by rw [Nat.cast_succ]; ring))

end
end SKSharp.Energy
