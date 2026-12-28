module
public import SitesPaid
public import HeatNamedCharge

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

lemma thermal_read :
    Q.originalThermal μ H (delta a) T =
      original Q μ (fun z => H (SKRow.restConfiguration ∘ z)*
        (delta a (SKRow.restConfiguration ∘ z))^2) T := by
  unfold originalThermal CompactRow.W original endpointValue
  dsimp only
  apply integral_congr_ae
  filter_upwards [] with z
  unfold fullObservable compactRestPart SKRow.Schedule.lastPart
  simp only [Finset.prod_empty,Bool.false_eq_true,ite_false,mul_one]
  rfl

lemma original_linear (F G : (O → Configuration (n+1)) → ℝ) (B C : ℝ) :
    original Q μ (fun z => B*F z + C*G z) T = B*original Q μ F T + C*original Q μ G T := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration (n+1)) t
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  unfold original endpointValue
  dsimp only
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul]

lemma original_one :
    original Q μ (fun _ : O → Configuration (n+1) => 1) T = 1 := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  unfold original endpointValue
  simp only [integral_const,probReal_univ,one_smul]

def squareOffset (n : ℕ) := (4/(n+1:ℝ))^2

lemma thermal_le (G : (O → Configuration (n+1)) → ℝ) (hH : ∀ z, 0 ≤ H z)
    (hG : ∀ z, H (SKRow.restConfiguration ∘ z) ≤ G z) :
    Q.originalThermal μ H (delta a) T ≤
      4*original Q μ (fun z => G z * (delta a z)^2) T +
      4*squareOffset n*original Q μ G T := by
  rw [thermal_read,← original_linear]
  apply original_mono
  intro z
  have hh := SKRow.restOverlap_difference_square Q.n_pos (z (a 0)) (z (a 3)) (z (a 2))
  exact (mul_le_mul (hG z) hh (sq_nonneg _) ((hH _).trans (hG z))).trans_eq
    (by unfold delta squareOffset; ring)

include Q in
lemma power_upper (x y : O) (g : ℝ) {w : ℝ} (hw : 0<w) (he : siteStep n w ≤ 1)
    (j : ℕ) (z : O → Configuration (n+1)) :
    onSide x y g w j (SKRow.restConfiguration ∘ z) ≤
      (1+powerLoss j (siteStep n w))*(1+onSide x y g w j z) := by
  have ht : onSide x y g w j (SKRow.restConfiguration ∘ z) - onSide x y g w j z ≤
      powerLoss j (siteStep n w)*(1+onSide x y g w j z) :=
    (le_abs_self _).trans (overlapPower_diff Q.n_pos (z x) (z y) g hw he j)
  linarith

end
end SKSharp.Heat.Sites
