module
public import WeakClock
public import SitesRankAffine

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

variable {c g : Level → ℝ} {K : ℝ}

def integratedRankPaid (D : Trial) (c : Level → ℝ) (mass M : ℝ) :=
  20480000 * (restMultiplier D 0 * (1+(freeMeasure D).real univ)^2 * M +
    unweightedRankPaid D 0 (fun q => (c q)⁻¹) * mass)

include hn hN hν in
set_option maxHeartbeats 1400000 in
theorem rank_four_integral (R : RankTest D c g K L) (hBase : ∀ᵐ z ∂χ, g (s z)=0)
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀)
    (hdata : ∀ᵐ z ∂χ, s z ∈ freeSupport D)
    (h4 : Majorant χ (fun z => fourthReplica D (s z)) G) :
    Majorant χ (fun z => |SKUpper.longitudinal D (s z) -
      incidentVariance D/2 * ordinaryRun D clock hρ.1 (s z)|)
      (rankFourError D n L T₀ J₀ (χ.real univ)
        (integratedRankPaid D c (χ.real univ) G)) := by
  refine rank_four_residual D hn hN hρ clock hν R hBase hT hJ ?_
  let Q := ofTrial D hn hρ clock
  have hD : 2≤D.N := by rw [hN]; omega
  let r (q : Level) := (c q)⁻¹
  have hr : Measurable r := R.cont.measurable.inv
  have hr₀ (q : Level) : 0≤r q := inv_nonneg.mpr (zero_le_one.trans (R.one_le D q))
  have hr₁ (q : Level) : r q≤1 := inv_le_one_of_one_le₀ (R.one_le D q)
  have hP := rankedPaid_nonneg D hD hρ.1 (0:Level) 0 (show 0<(1:ℝ) by norm_num) 0 zero_le_one 0 hr hr₀ hr₁
  rw [rankedPaid_zero D hD hρ.1] at hP
  have hW : 0 ≤ restMultiplier D 0 * (1+(freeMeasure D).real univ)^2 := by unfold restMultiplier; positivity
  refine (((h4.scale hW).add ((mass_majorant χ).scale hP)).scale (show (0:ℝ) ≤ 20480000 by norm_num)).mono ?_
  filter_upwards [hdata] with z hz
  obtain ⟨hs,ht,hL,hLive⟩ := nativeStarGeometry (s z)
  let _ : IsProbabilityMeasure (replicaLaw D (s z)) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have h4₀ : 0 ≤ fourthReplica D (s z) := integral_nonneg (fun _ => by positivity)
  have h4q : replicaMoment D (s z) 1 4 ≤ Real.sqrt (fourthReplica D (s z)^2) := by
    rw [Real.sqrt_sq h4₀]
    refine le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))
    change |centeredOverlap D (s z) ω / 1|^4 = centeredOverlap D (s z) ω ^ 4
    rw [div_one,←abs_pow,abs_of_nonneg (by positivity)]
  have H := jointThermal_ranked_price D hn hN hρ clock hν _ (four_names (s z)) (star_ordered id (s z)) hLive
    (by decide : 5≤8) (by decide : 4≤6) (by decide : (0:Fin 4)≠1) hs ht hL hz hz R.cont (R.one_le D)
      (show 0<(1:ℝ) by norm_num) 0 (show replicaMoment D (s z) 1 (2*0)≤1 by
        unfold replicaMoment
        simp only [mul_zero,pow_zero,integral_const,probReal_univ,one_smul,le_refl])
      (J := fourthReplica D (s z)^2) (by
        intro x hx
        have hx' : x=s z := by simpa using hx
        exact Or.inr ⟨rfl,hx'.symm ▸ h4q⟩)
  rw [rankedPaid_zero D hD hρ.1] at H
  have he : localOldRestPower Q (s z) 1 0 (0:Fin 4) 1=(fun _ => 1) := funext fun _ => pow_zero _
  change Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) (localOldRestPower Q (s z) 1 0 (0:Fin 4) 1) c
    (starTree id (s z))≤20480000*unweightedRankPaid D (fourthReplica D (s z)^2) r at H
  rw [he] at H
  refine H.trans_eq ?_
  simp only [Pi.add_apply,unweightedRankPaid,localBirthBudget,Real.sqrt_sq h4₀,Real.sqrt_one,Real.sqrt_zero]
  ring

end
end SKSharp.Heat.Sites
