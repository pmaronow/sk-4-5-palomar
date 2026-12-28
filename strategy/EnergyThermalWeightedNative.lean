module
public import WeakClock
public import EnergyThermalWeightedArm
public import EnergyPairProjection
public import ShortThermalPrefixExact

@[expose] public section

open Paper Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal SKSharp.Scalar SKSharp.Heat.Spine SKSharp.Path
set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false

def weightedRetainedTrace (D : Trial) (p : Level) (H : Sample D → ℝ) : ℝ :=
  let ν := (freeMeasure D).restrict (Ioi p)
  signedArm ν (fun U => (retainedC₁ D p U-retainedC₀ D p)*signedArm ν (retainedTrace D p H U))

theorem retainedLocalPrice_weighted (D : Trial) (clock : WeakClock D)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) {H : Sample D → ℝ}
    (hH : Measurable[brownianPast D p] H) {K : ℝ} (hK : 0 ≤ K)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ K) :
    retainedLocalPrice D p H =
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D p) (cdf D p)*
        diagonalWeighted D p p H +
      (∫ u in Ioi p, coefficientSameFuture (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u)*
        diagonalWeighted D p u H ∂freeMeasure D) +
      weightedRetainedTrace D p H := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let ν := (freeMeasure D).restrict (Ioi p)
  let j := diagonalWeighted D p p H
  let β := thermalBeta D
  let μ := imageProfile D
  let q := varianceMap D p
  let C := retainedScalarLong D p
  let L := retainedLong D p H
  let T := retainedTrace D p H
  let e := retainedC₁ D p
  let k := retainedC₀ D p
  have hm : Measurable H := hH.mono (vectorSpinPast_le _ _) le_rfl
  have hL := retainedLong_section D hN ht p hm hK hHb
  have hT := retainedTrace_section D hN ht p hm hK hHb
  have hC := retainedScalarLong_section D clock p
  have he := retainedC₁_section D clock p
  have hc : ∀ c : ℝ, SectionBounded (fun _ : Option Level => c) := fun c => ⟨measurable_const,‖c‖,fun _ => le_rfl⟩
  have hT₀ (U : Option Level) := retainedTrace_signed D hN ht p U hm hK hHb
  unfold retainedLocalPrice
  simp_rw [← retainedTraceCoeff_native D clock p,← hT₀]
  change signedArm ν (fun U => C U*L U+(e U-k)*signedArm ν (T U)) = _
  rw [signedArm_add_section ν (hC.mul hL) ((he.sub (hc k)).mul (hT.signedSection ν))]
  change signedArm ν (fun U => C U*L U)+weightedRetainedTrace D p H = _
  congr 1
  have hl (u : Level) (hu : p < u) : L (some u) = j-diagonalWeighted D p u H :=
    retainedLong_weighted_read D hN ht p (some u) (fun _ hv => (Option.some.inj hv) ▸ hu.le) hH hHb
  have hj : L none = j := by
    simpa only [sub_zero] using retainedLong_weighted_read D hN ht p none (by simp) hH hHb
  let R := fun U : Option Level => j-L U
  have hR := (hc j).sub hL
  have hEq : (fun U => C U*L U) = fun U => C U*j-C U*R U := funext fun U => by unfold R; ring
  rw [hEq,signedArm_sub_section ν (hC.mul (hc j)) (hC.mul hR),signedArm_mul_const]
  have hBal : signedArm ν C = scalarDiagonalCoefficient β μ q (cdf D p) := by
    unfold signedArm C
    simp only [retainedScalarLong_read D clock p none,retainedScalarLong_read D clock p (some _)]
    exact sameLevel_scalar_balance D (CompactRow.trialVarianceClock_properties D clock).2.1 β
      (thermalBeta_pos D clock).ne' p
  rw [hBal]
  have hRes : signedArm ν (fun U => C U*R U) =
      -(∫ u in Ioi p, coefficientSameFuture β μ q (varianceMap D u)*diagonalWeighted D p u H ∂freeMeasure D) := by
    unfold signedArm
    dsimp only
    rw [show R none = 0 by simp only [R,hj,sub_self],mul_zero,zero_sub]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [C,retainedScalarLong_read D clock p (some u),R,hl u hu]
    ring
  rw [hRes]
  ring

def rawThermalWeight (D : Trial) (p q : Level) (w : ℝ) (j : ℕ) : Sample D → ℝ :=
  rawSidePair D p q (localPower D q w j)

theorem rawThermalWeight_eq_cut (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level)
    (w : ℝ) (j : ℕ) :
    (fun ω : Path.Point D => rawThermalWeight D p q w j ω) =ᵐ[Path.law D]
      (Path.law D)[Path.sidePair D q w j|Path.past D (min p q)] :=
  (show rawThermalWeight D p q w j =ᵐ[Path.law D] Sites.pairProjection D p q w j from
    rawSidePair_projected D hN ht p q (localPower D q w j)).trans (pairProjection_eq_cut D hN ht p q w j)

theorem rawThermalWeight_bounded (D : Trial) (p q : Level) (w : ℝ) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂physicalLaw D, ‖rawThermalWeight D p q w j z‖ ≤ K := by
  let K := ∑ τ : PairSpin D, ‖localPower D q w j τ‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨K,hK,rawSidePair_bound_ae D p q _ ?_⟩
  intro τ
  exact Finset.single_le_sum (f:=fun x : PairSpin D => ‖localPower D q w j x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)

theorem rawThermalWeight_adapted (D : Trial) (p q : Level) (w : ℝ) (j : ℕ) :
    Measurable[brownianPast D p] (rawThermalWeight D p q w j) :=
  rawSidePair_adapted D p q (localPower D q w j)

theorem diagonalWeighted_raw_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level)
    (w : ℝ) (j : ℕ) :
    diagonalWeighted D p p (rawThermalWeight D p q w j) = Sites.weightedJ D p q w j := by
  unfold diagonalWeighted Sites.weightedJ
  exact integral_congr_ae
    ((show rawThermalWeight D p q w j =ᵐ[Path.law D] Sites.pairProjection D p q w j from
      rawSidePair_projected D hN ht p q (localPower D q w j)).mono fun ω hω => congrArg (fun a : ℝ =>
        a*Path.covarianceForm D p (Path.x D p ω) ω) hω)

def weightedRetainedFuture (D : Trial) (p : Level) (H : Sample D → ℝ) : ℝ :=
  ∫ u in Ioi p, coefficientSameFuture (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u)*
    diagonalWeighted D p u H ∂freeMeasure D

theorem prefixRun_div_two_eq (D : Trial) (clock : WeakClock D)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1)
    (q : Level) (w : ℝ) (j : ℕ) :
    let H := rawThermalWeight D p q w j
    Sites.prefixRun D clock ht p q w j/2 =
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D p) (cdf D p)*
        Sites.weightedJ D p q w j +
      (weightedRetainedFuture D p H+weightedRetainedTrace D p H+thermalLaterWeighted D p H/2) := by
  intro H
  have hH : Measurable[brownianPast D p] H := rawThermalWeight_adapted D p q w j
  obtain ⟨K,hK,hK'⟩ := rawThermalWeight_bounded D p q w j
  have h := prefixWeighted_run_exact D clock hN ht hAtom hp hH hK hK'
  change (observedFour p).run (.ofFree D.s (freeMeasure D)) p [4,5]
    (prefixSixNameThermalCharge D clock ht p (H ∘ standardSKMarkedCompression))/2 = _
  rw [h,
    retainedLocalPrice_weighted D clock hN ht p hH hK hK',diagonalWeighted_raw_eq D hN ht p q w j]
  unfold weightedRetainedFuture
  ring

end
end SKSharp.Energy
