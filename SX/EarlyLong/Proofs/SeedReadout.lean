module
public import SX.EarlyLong.Statements.Seed
public import ShortThermalPath
public import EnergySpineTrial
public import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.EarlyLong.Proofs

noncomputable section

private theorem markov_integral_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ] (a : α) :
    ∫ _, (1 : ℝ) ∂κ a = 1 := by
  simp

private theorem seedSideOne (D : Trial) (j : ℕ) (x : SKSharp.JointTimes j)
    (ω : SKSharp.Path.Point D) :
    SKSharp.jointSideAverage D x (fun _ => 1) ω = 1 := by
  unfold SKSharp.jointSideAverage
  have hk := SKSharp.Heat.Spine.trialSideKernel_markov (D := D)
    (S := SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1))
  exact markov_integral_one _ _

private theorem seedPathOne (D : Trial) :
    ∫ _ : SKSharp.Path.Point D, (1 : ℝ) ∂SKSharp.Path.law D = 1 := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  exact (SKSharp.Thermal.integralCompletion (physicalLaw D)
    (f := fun _ : Sample D => (1 : ℝ)) measurable_const).trans (by simp)

private theorem seedCentered (D : Trial) (q : Level) :
    ∫ ω : SKSharp.Path.Point D, centeredSelf D q ω ∂SKSharp.Path.law D = 0 :=
  (SKSharp.Thermal.integralCompletion (physicalLaw D)
    (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.mcq D q)).trans
    (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.c_mean D q)

public theorem SeedReadout : SKSharp.EL.SeedReadoutStatement := by
  intro h s q hq
  obtain ⟨⟨hl, hu⟩, hf⟩ := hq
  have hq0 : (0 : Level) < q := Subtype.coe_lt_coe.mp hl
  have hq1 : q < (1 : Level) := Subtype.coe_lt_coe.mp hu
  have hN : 2 ≤ s.D.N := by
    have h1 := s.size
    have h2 := s.hm
    omega
  have hdom : SKSharp.EL.emptyTimes q ∈ SKSharp.jointDomain s.D 0 (· ≤ ·) := by
    unfold SKSharp.jointDomain
    refine ⟨?_, ?_⟩
    · simp [SKSharp.EL.emptyTimes]
    · intro p hp
      simp [SKSharp.EL.emptyTimes] at hp
      subst hp
      exact ⟨⟨hq0, hq1⟩, hf⟩
  have key := h s.D s.time hN (WeakClock.of_upper s.clock) s.transport 0
    (SKSharp.EL.emptyTimes q) hdom (fun _ => 1) (by intro z z' _; rfl)
  obtain ⟨-, hY, hX⟩ := key
  have hH : ∀ ω : SKSharp.Path.Point s.D,
      SKSharp.jointSideAverage s.D (SKSharp.EL.emptyTimes q) (fun _ => 1) ω = 1 :=
    fun ω => seedSideOne s.D 0 _ ω
  simp only [hH] at hY
  simp only [hH, one_mul] at hX
  have hYe : SKSharp.jointExpect s.D s.time.1
      (SKSharp.jointTree (SKSharp.EL.emptyTimes q)) (fun _ => 1) = 1 :=
    hY.trans (seedPathOne s.D)
  have hc : ∫ ω : SKSharp.Path.Point s.D,
      centeredSelf s.D (SKSharp.EL.emptyTimes q).2 ω ∂SKSharp.Path.law s.D = 0 :=
    seedCentered s.D q
  have he : (SKSharp.EL.emptyTimes q).2 = q := rfl
  rw [hc, hYe] at hX
  rw [he] at hX
  simp only [SKSharp.EL.SeedConstant]
  refine ⟨hYe, ?_⟩
  linarith

end

end SKSharp.EarlyLong.Proofs
