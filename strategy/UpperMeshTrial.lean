module
public import UpperMeshRates
public import UpperMeshFlanks

import all UFineCDF
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerTruncation
open private scalarPrimitiveForUpper from UFineCDF

theorem mesh_trial {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ parameter n^32 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
        MeshGeometry (atProfile O μ) J.q (parameter n) := by
  obtain ⟨B,hB,hW⟩ := pressureWidth_sq_over_floor hβ
  obtain ⟨K,hK,hPrim⟩ := scalarPrimitiveForUpper β hβ
  obtain ⟨C,hC,hEx⟩ := trialCenterBothExcesses hβ
  filter_upwards [eventually_ge_atTop 2,mesh_intervals hβ J,hW,
    parameter_small_multiple (A := 2) (p := 32) (by decide),
    parameter_small_multiple (A := 2/J.q) (p := 2) (by decide),
    parameter_small_multiple (A := 2) (p := 17) (by decide),
    parameter_small_multiple (A := 432) (p := 151) (by decide),
    parameter_small_multiple (A := B) (p := 2) (by decide),
    parameter_small_multiple (A := K*C) (p := 15) (by decide)] with
      n hn hI hwidth h₁ h₂ h₃ h₄ h₅ h₆
  intro ρ hρ hρ' O hO ho μ hp
  let D := atProfile O μ
  let t := parameter n
  have hn' : 0 < n := by omega
  have ht : 0 < t := parameter_pos hn'
  have hρ₁ : ρ ≤ 1/2 := by linarith only [hρ',h₁]
  have hN : D.N = n := hO.1
  have hs : D.s = scheduledFloor n β := hO.2.2.2
  have hD : D.ρ = ρ := hO.2.2.1
  have hβD : 1 < D.β := (show D.β = β from hO.2.1).symm ▸ hβ
  have hρD : hardStart D.N ≤ D.ρ := by rwa [hN,hD]
  have hw := hwidth ρ hρ (by linarith only [hρ₁]) O hO ho μ hp
  obtain ⟨hP,hcost⟩ := mesh_width hβ hn' D hN hs hp.1 hB hw h₅
  rw [hD] at hP
  have hE : scalarReferencePrimitiveEnergy β D.profile.val ≤ (t^20)^5 := by
    refine (hPrim D.profile.val).trans ((mul_le_mul_of_nonneg_left
      (hEx n hn ρ hρ hρ₁ O hO ho μ hp).1 hK.le).trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hC.le) hK.le).trans ?_
    change K*(C*t^115) ≤ _
    rw [← mul_assoc,show (115:ℕ) = 15+20*5 by decide,pow_add,← mul_assoc,pow_mul t 20 5]
    exact mul_le_of_le_one_left (by positivity) h₆
  obtain ⟨hl,hu⟩ := hI D hE
  have hWide : 2*t^2 ≤ J.q := by
    rw [div_mul_eq_mul_div,div_le_iff₀ J.top.1,one_mul] at h₂
    exact h₂
  have hsmall : t^19 ≤ t^2/2 := by
    rw [show (19:ℕ) = 17+2 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (parameter n))]
  have hM := mesh_clock_mass hn' hN hβD (hD.symm ▸ hρ) h₄
  exact ⟨hsmall,hWide,J.top.2.le,hM,⟨2/rampWeight O.N,by unfold rampWeight; positivity,
    trialCenterDensity O D hρD hp⟩,hcost,hl,hu⟩

end
end SKSharp.Path
