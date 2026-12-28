module
public import SX.EarlyLong.Statements.Seed
public import EnergyDrawThermalLaw
public import EnergySpineTrial
public import ShortThermalPath
public import PlacementComb

open MeasureTheory Set SKUpper

namespace SKSharp.EarlyLong.Proofs

private theorem integral_const_markov {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ] (a : α) (c : ℝ) :
    ∫ _, c ∂(κ a) = c := by
  simp

private theorem avg_const {j : ℕ} (D : Trial) (x : SKSharp.JointTimes j)
    (ω : SKSharp.Path.Point D) :
    SKSharp.jointSideAverage D x (fun _ => (1:ℝ)) ω = 1 := by
  have := SKSharp.Heat.Spine.trialSideKernel_markov D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1))
  unfold SKSharp.jointSideAverage
  exact integral_const_markov (SKSharp.Heat.Spine.trialSideKernel D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1))) ω 1

private theorem avg_abs {j : ℕ} (D : Trial) (x : SKSharp.JointTimes j)
    (ω : SKSharp.Path.Point D) :
    SKSharp.jointSideAverage D x (fun _ => |(1:ℝ)|) ω = 1 := by
  have := SKSharp.Heat.Spine.trialSideKernel_markov D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1))
  unfold SKSharp.jointSideAverage
  simp only [abs_one]
  exact integral_const_markov (SKSharp.Heat.Spine.trialSideKernel D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1))) ω 1

private theorem mem_Ioo_level (q : Level) (h : 0 < (q:ℝ) ∧ (q:ℝ) < 1) :
    q ∈ Ioo (0:Level) 1 :=
  ⟨h.1, h.2⟩

private theorem variance_law (s : SKSharp.EL.Site) (p : Level) :
    ∫ ω, (centeredSelf s.D p ω)^2 ∂SKSharp.Path.law s.D = s.variance p := by
  have hs : Measurable (fun z : Sample s.D => selfOverlap s.D p z) :=
    QuantitativeFollowup.measurable_vectorSelfOverlap s.D.profile.val s.D.β
      (oldTime s.D) (oldTimeBound s.D) p
  have hf : Measurable (fun z : Sample s.D => (centeredSelf s.D p z)^2) :=
    (hs.sub measurable_const).pow_const 2
  exact SKSharp.Thermal.integralCompletion (physicalLaw s.D) hf

private theorem thermal_law (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    ∫ ω, (SKSharp.Energy.V D p ω + 2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω)
      ∂SKSharp.Path.law D = physicalThermalSquare D p := by
  rw [← SKSharp.Energy.drawThermal_integral_eq D p]
  exact integral_congr_ae (SKSharp.Energy.drawThermal_eq D hN hρ p).symm

public theorem SeedBinary : SKSharp.EL.SeedBinaryStatement := by
  intro hpar β hβ
  obtain ⟨C, hC⟩ := hpar β hβ
  refine ⟨(2:ℝ)^(C*(0+1)^2), by positivity, ?_⟩
  intro s hβs q hq
  have hq' : q ∈ physicalInterior ∩ freeSupport s.D := hq
  have hN : 2 ≤ s.D.N := by
    have h1 := s.size
    have h2 := s.hm
    omega
  have hρ : 0 < s.D.ρ := s.time.1
  have hI : q ∈ Ioo (0:Level) 1 := mem_Ioo_level q hq'.1
  have hdom : SKSharp.EL.emptyTimes q ∈ SKSharp.jointDomain s.D 0 (· < ·) := by
    simp only [SKSharp.jointDomain, Set.mem_ofPred_eq, SKSharp.EL.emptyTimes, List.ofFn_zero,
      List.nil_append, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
    exact ⟨hI, hq'.2⟩
  have hkey := hC s.D s.m s.hm s.size hβs s.time (SKSharp.WeakClock.of_upper s.clock)
    s.transport 0 (by norm_num) SKSharp.EL.pool (by simp [SKSharp.EL.pool])
    (SKSharp.EL.emptyTimes q) hdom (fun _ => 1) (fun _ _ _ => rfl)
  dsimp only at hkey
  simp only [avg_const, avg_abs, one_mul] at hkey
  rw [variance_law s, thermal_law s.D hN hρ] at hkey
  exact hkey

end SKSharp.EarlyLong.Proofs
