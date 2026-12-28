module
public import WeakClock
public import SitesResidual

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (a : Fin 4 → O) (T : CompactTree (Name O)) (H : (O → Configuration n) → ℝ)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)

open SKSharp.Moving

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
  {s t : Y → Level} {w J₀ T₀ J₁ T₁ P : ℝ} {m : ℕ}

variable {A B C E G L : ℝ} (hν : ∀ z, freeMeasure D {z} = 0)

theorem root_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a+b) ≤ √a + √b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

theorem heat_affine (l : ℕ) {r c j : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hj : 0 ≤ j) (b : ℝ) :
    heatRoot D l (r+c*j) b ≤ heatRoot D l r b + heatRoot D l c b * √j := by
  have hmass : 0 ≤ jointRowMass 1 l := by unfold jointRowMass; positivity
  have hf : 0 ≤ jointRemainderFactor (scalarSpeed D) 1 l := by
    unfold jointRemainderFactor partitionLoss
    positivity
  unfold heatRoot
  rw [mul_add,← mul_assoc (jointRowMass ..) c j]
  have hs := root_subadd (mul_nonneg hmass hr) (mul_nonneg (mul_nonneg hmass hc) hj)
  rw [Real.sqrt_mul (mul_nonneg hmass hc)] at hs
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg b)) hf).trans_eq (by ring)

def unitError (D : Trial) (n : ℕ) (T m G : ℝ) :=
  fourError D n T 0 m G
def unitSlope (D : Trial) (m G : ℝ) :=
  heatRoot D 4 8 (20480000 * unweightedPaid D G * m)

theorem four_affine (n : ℕ) {T J M : ℝ} (hT : 0 ≤ T) (hJ : 0 ≤ J) (hM : 0 ≤ M) (G : ℝ) :
    fourError D n T J M G ≤ unitError D n T M G + unitSlope D M G * √J := by
  let c := 4*(2*(T+0) + squareOffset n*M)
  have hc : 0 ≤ c := by unfold c squareOffset; positivity
  unfold unitError fourError unitSlope
  rw [show 4*(2*(T+J)+squareOffset n*M) = c+8*J by unfold c; ring,add_right_comm]
  exact add_le_add_left (heat_affine D 4 hc (by norm_num : (0:ℝ) ≤ 8) hJ _) _

def pairError (D : Trial) (n : ℕ) (b : Budget) (u mass T₀ J₀ T₁ R P G A : ℝ) :=
  sixError D n b u mass T₀ J₀ T₁ 0 R P G A 0
def pairSlope (D : Trial) (n : ℕ) (b : Budget) (u mass P G K : ℝ) :=
  heatRoot D 6 (2*firstFactor n b.w (b.j+1)) (weightedThermalCharge D b u P G mass) +
    2*incidentVariance D * (2*(16*K*√mass))

theorem six_affine (n : ℕ) {b : Budget} (hw : 0 < b.w) (u : ℝ)
    {mass T₀ J₀ T₁ J₁ R : ℝ} (hm : 0 ≤ mass) (ht : 0 ≤ T₀) (hj : 0 ≤ J₀)
    (hv : 0 ≤ T₁) (hk : 0 ≤ J₁) (hr : 0 ≤ R) (P G A K : ℝ) :
    sixError D n b u mass T₀ J₀ T₁ J₁ R P G A (K*√J₁*√mass) ≤
      pairError D n b u mass T₀ J₀ T₁ R P G A + pairSlope D n b u mass P G K * √J₁ := by
  let c := firstFactor n b.w (b.j+1)
  have hc : 0 ≤ c := firstFactor_nonneg hw _
  let x := c * (2*(T₀+J₀) + 2*(T₁+0) + squareOffset n*(mass+R))
  have hx : 0 ≤ x := by unfold x squareOffset; positivity
  let z := weightedThermalCharge D b u P G mass
  have h := heat_affine D 6 hx (show 0 ≤ 2*c by positivity) hk z
  have e : c * (2*(T₀+J₀) + 2*(T₁+J₁) + squareOffset n*(mass+R)) = x+2*c*J₁ := by
    unfold x
    ring
  unfold pairError pairSlope sixError
  rw [e]
  exact (add_le_add_left (add_le_add_left h _) _).trans_eq (by unfold x c z; ring)

end
end SKSharp.Heat.Sites
