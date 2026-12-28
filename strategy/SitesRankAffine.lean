module
public import WeakClock
public import SitesRankResidual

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

theorem rank_heat_affine {L : ℝ} (hL : 0 ≤ L) (l : ℕ) {r c j : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hj : 0 ≤ j) (b : ℝ) :
    rankRoot D l L (r+c*j) b ≤ rankRoot D l L r b + rankRoot D l L c b * √j := by
  have hmass : 0 ≤ rankMassBudget L := by unfold rankMassBudget; positivity
  have hf : 0 ≤ jointRemainderFactor (scalarSpeed D) 1 l := by
    unfold jointRemainderFactor partitionLoss
    positivity
  unfold rankRoot
  rw [mul_add,← mul_assoc (rankMassBudget L) c j]
  have hs := root_subadd (mul_nonneg hmass hr) (mul_nonneg (mul_nonneg hmass hc) hj)
  rw [Real.sqrt_mul (mul_nonneg hmass hc)] at hs
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg b)) hf).trans_eq (by ring)

def rankUnitError (D : Trial) (n : ℕ) (L T m G : ℝ) :=
  rankFourError D n L T 0 m G
def rankUnitSlope (D : Trial) (L G : ℝ) :=
  rankRoot D 4 L 8 G

theorem rank_four_affine (n : ℕ) {L T J M : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hJ : 0 ≤ J) (hM : 0 ≤ M) (G : ℝ) :
    rankFourError D n L T J M G ≤ rankUnitError D n L T M G + rankUnitSlope D L G * √J := by
  let c := 4*(2*(T+0) + squareOffset n*M)
  have hc : 0 ≤ c := by unfold c squareOffset; positivity
  unfold rankUnitError rankFourError rankUnitSlope
  rw [show 4*(2*(T+J)+squareOffset n*M) = c+8*J by unfold c; ring,add_right_comm]
  exact add_le_add_left (rank_heat_affine D hL 4 hc (by norm_num : (0:ℝ) ≤ 8) hJ _) _

def rankPairError (D : Trial) (n : ℕ) (b : Budget) (L mass T₀ J₀ T₁ R G A : ℝ) :=
  rankSixError D n b L mass T₀ J₀ T₁ 0 R G A 0
def rankPairSlope (D : Trial) (n : ℕ) (b : Budget) (L mass G K : ℝ) :=
  rankRoot D 6 L (2*firstFactor n b.w (b.j+1)) G +
    2*incidentVariance D * (2*(16*K*√mass))

theorem rank_six_affine (n : ℕ) {b : Budget} (hw : 0 < b.w) {L : ℝ} (hL : 0 ≤ L)
    {mass T₀ J₀ T₁ J₁ R : ℝ} (hm : 0 ≤ mass) (ht : 0 ≤ T₀) (hj : 0 ≤ J₀)
    (hv : 0 ≤ T₁) (hk : 0 ≤ J₁) (hr : 0 ≤ R) (G A K : ℝ) :
    rankSixError D n b L mass T₀ J₀ T₁ J₁ R G A (K*√J₁*√mass) ≤
      rankPairError D n b L mass T₀ J₀ T₁ R G A + rankPairSlope D n b L mass G K * √J₁ := by
  let c := firstFactor n b.w (b.j+1)
  have hc : 0 ≤ c := firstFactor_nonneg hw _
  let x := c * (2*(T₀+J₀) + 2*(T₁+0) + squareOffset n*(mass+R))
  have hx : 0 ≤ x := by unfold x squareOffset; positivity
  have h := rank_heat_affine D hL 6 hx (show 0 ≤ 2*c by positivity) hk G
  have e : c * (2*(T₀+J₀) + 2*(T₁+J₁) + squareOffset n*(mass+R)) = x+2*c*J₁ := by
    unfold x
    ring
  unfold rankPairError rankPairSlope rankSixError
  rw [e]
  exact (add_le_add_left (add_le_add_left h _) _).trans_eq (by unfold x c; ring)

end
end SKSharp.Heat.Sites
