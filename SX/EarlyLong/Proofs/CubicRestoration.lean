module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter
open SKUpper SKSharp.Heat CompactShape
open scoped Classical

private theorem incidentVariance_bounds (D : Trial) (hN : 1 ≤ D.N) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) :
    0 ≤ incidentVariance D ∧ incidentVariance D ≤ D.β ^ 2 := by
  have h1 : (1:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hkey : incidentVariance D = (D.β ^ 2 * (1 - D.ρ)) * (((D.N:ℝ) - 1) / (D.N:ℝ)) := by
    unfold incidentVariance oldTime
    ring
  have hA : 0 ≤ ((D.N:ℝ) - 1) / (D.N:ℝ) := div_nonneg (by linarith) (by linarith)
  have hB : ((D.N:ℝ) - 1) / (D.N:ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hC : 0 ≤ 1 - D.ρ := by linarith [hρ.2]
  have hD : 1 - D.ρ ≤ 1 := by linarith [hρ.1]
  have hb : 0 ≤ D.β ^ 2 := sq_nonneg _
  have hE : 0 ≤ D.β ^ 2 * (1 - D.ρ) := mul_nonneg hb hC
  have hF : D.β ^ 2 * (1 - D.ρ) ≤ D.β ^ 2 := mul_le_of_le_one_right hb hD
  rw [hkey]
  exact ⟨mul_nonneg hE hA, (mul_le_of_le_one_right hE hB).trans hF⟩

private theorem scalarSpeed_le_two (D : Trial) (hN : 1 ≤ D.N) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) :
    scalarSpeed D ≤ 2 * D.β ^ 2 := by
  obtain ⟨-, h2⟩ := incidentVariance_bounds D hN hρ
  have h3 : fieldSpeed D.β D.ρ ≤ D.β ^ 2 := by
    unfold fieldSpeed
    exact mul_le_of_le_one_right (sq_nonneg _) hρ.2.le
  unfold scalarSpeed
  linarith

private theorem wR_le (β d H K1 : ℝ)
    (hK1 : K1 = 5 * 2 ^ 25 * 30 ^ 8 * (4 * Real.exp (1152 * β ^ 2)))
    (hH : 0 ≤ H) (hd : d ≤ 2 * β ^ 2) :
    CompactRow.weightedRemainder 3 (2 * (0 + 1))
      (CompactRow.momentConstant d 1 3 (2 * (0 + 1))) H ≤ K1 * H := by
  have e : CompactRow.weightedRemainder 3 (2 * (0 + 1))
      (CompactRow.momentConstant d 1 3 (2 * (0 + 1))) H
      = 5 * 2 ^ 25 * 30 ^ 8 * (4 * Real.exp (d * 576)) * H := by
    unfold CompactRow.weightedRemainder CompactRow.momentConstant
      SKRow.Schedule.partitionLoss
    norm_num
    ring_nf
  rw [e, hK1]
  have hexp : Real.exp (d * 576) ≤ Real.exp (1152 * β ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ hH
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

private theorem charge_joint_zero (f : ClockLevel → ℝ) (p : Level) :
    (jointTree (SKSharp.EL.emptyTimes p)).charge f = f p := by
  simp [jointTree, SKSharp.EL.emptyTimes, jointPast, Placement.combTree, Placement.comb,
    Spine.pairChart, Spine.plug, Scalar.scalarPairTree, CompactTree.twig,
    CompactTree.charge, CompactForest.charge, CompactForest.length]
  norm_num

private theorem original_const {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure) {O : Type}
    (c : ℝ) (T : CompactTree (MarkedNames.Name O)) :
    Sites.original Q μ (fun _ => c) T = c := by
  unfold Sites.original endpointValue
  have := spinLaw_probability Q.physicalModel μ Q.floor (shapeOf T).1
    (CompactShape.mapClocks id (shapeOf T).1
      (CompactShape.clip 0 (shapeOf T).1 (shapeOf T).2))
  simp only [integral_const, probReal_univ, one_smul]

private theorem siteError_const {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure) {O : Type}
    (T : CompactTree (MarkedNames.Name O)) :
    Sites.siteError Q μ (fun _ => 1) (fun _ => 1) T = Q.alpha / ((n:ℝ) + 1) := by
  have he : Sites.errorTest (O := O) Q (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      = fun _ => Q.alpha / ((n:ℝ) + 1) := by
    funext w
    simp [Sites.errorTest]
  unfold Sites.siteError
  rw [he]
  exact original_const Q μ _ T

public theorem CubicRestoration : SKSharp.EL.CubicRestorationStatement := by
  unfold SKSharp.EL.CubicRestorationStatement
  intro hJ β hβ
  obtain ⟨Cn, hCn⟩ := hJ β hβ 3 le_rfl
  have hβpos : 0 < β := by linarith
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 5 * 2 ^ 25 * 30 ^ 8 * (4 * Real.exp (1152 * β ^ 2)) :=
    ⟨_, rfl⟩
  have hK1pos : 0 < K1 := by rw [hK1]; positivity
  have hP : 0 ≤ (2:ℝ) ^ (Cn * (0 + 1) ^ 2) * β ^ 2 := by positivity
  refine ⟨5 * (K1 * β ^ 8) + (2:ℝ) ^ (Cn * (0 + 1) ^ 2) * β ^ 2, ?_, ?_⟩
  · have h8 : 0 < K1 * β ^ 8 := mul_pos hK1pos (pow_pos hβpos 8)
    linarith
  intro s hsβ B hB hfour _ p hp
  obtain ⟨hfi, hfb⟩ := hfour
  obtain ⟨-, hpF⟩ := hp
  have hsz := s.size
  have hm1 := s.hm
  have hN2n : 2 ≤ s.D.N := by omega
  have hN1n : 1 ≤ s.D.N := by omega
  have hNr : (2:ℝ) ≤ (s.D.N:ℝ) := by exact_mod_cast hN2n
  have hNpos : (0:ℝ) < (s.D.N:ℝ) := by linarith
  have hinv0 : 0 ≤ ((s.D.N:ℝ))⁻¹ := inv_nonneg.mpr hNpos.le
  have hB0 : 0 ≤ B := hinv0.trans hB

  obtain ⟨hα0, hαD⟩ := incidentVariance_bounds s.D hN1n s.time
  have hαβ : incidentVariance s.D ≤ β ^ 2 := by
    rw [hsβ] at hαD
    exact hαD
  have hA4 : (incidentVariance s.D) ^ 4 ≤ β ^ 8 := by
    calc (incidentVariance s.D) ^ 4 ≤ (β ^ 2) ^ 4 := pow_le_pow_left₀ hα0 hαβ 4
      _ = β ^ 8 := by ring

  have hm4 : 0 ≤ SKSharp.EL.cubeFourth s p := by
    have e4 : SKSharp.EL.cubeFourth s p = ∫ z, centeredOverlap s.D p z ^ 4 ∂replicaLaw s.D p :=
      (SKSharp.Heat.Sites.fourthReplica_eq_momentPower s.D p).symm
    rw [e4]
    exact integral_nonneg fun z => by positivity

  have hpc : s.Q.pairCost s.D.profile.val 4 p ≤
      (incidentVariance s.D) ^ 4 * (SKSharp.EL.cubeFourth s p + (2 / (s.D.N:ℝ)) ^ 4) :=
    CompactRow.trial_pairCost_support_le s.D s.hm s.size s.time
      (SKSharp.WeakClock.of_upper s.clock) 4 p hpF
  have hint : ∫ q, s.Q.pairCost s.D.profile.val 4 q ∂freeMeasure s.D ≤
      (incidentVariance s.D) ^ 4 *
        (∫ q, SKSharp.EL.cubeFourth s q ∂freeMeasure s.D + (2 / (s.D.N:ℝ)) ^ 4) := by
    have h := CompactRow.trial_pairCost_integral_le_fourth s.D s.hm s.size s.time
      (SKSharp.WeakClock.of_upper s.clock) (le_refl 4)
    have e : (∫ q, ∫ z, centeredOverlap s.D q z ^ 4 ∂replicaLaw s.D q ∂freeMeasure s.D)
        = ∫ q, SKSharp.EL.cubeFourth s q ∂freeMeasure s.D := by
      congr 1
      funext q
      exact SKSharp.Heat.Sites.fourthReplica_eq_momentPower s.D q
    rw [e] at h
    refine h.trans (le_of_eq ?_)
    norm_num
  have hI : ∫ q, SKSharp.EL.cubeFourth s q ∂freeMeasure s.D ≤ B :=
    (integral_mono hfi hfi.abs (fun q => le_abs_self _)).trans hfb
  have hsmall : (2 / (s.D.N:ℝ)) ^ 4 ≤ 2 * B := by
    have h0 : 0 ≤ 2 / (s.D.N:ℝ) := by positivity
    have h1 : 2 / (s.D.N:ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      linarith
    have h2 : (2 / (s.D.N:ℝ)) ^ 4 ≤ 2 / (s.D.N:ℝ) := pow_le_of_le_one h0 h1 (by norm_num)
    have h3 : 2 / (s.D.N:ℝ) = 2 * ((s.D.N:ℝ))⁻¹ := by rw [div_eq_mul_inv]
    linarith
  have hfp : s.Q.pairCost s.D.profile.val 4 p ≤ β ^ 8 * (SKSharp.EL.cubeFourth s p + 2 * B) := by
    calc s.Q.pairCost s.D.profile.val 4 p
        ≤ (incidentVariance s.D) ^ 4 * (SKSharp.EL.cubeFourth s p + (2 / (s.D.N:ℝ)) ^ 4) := hpc
      _ ≤ (incidentVariance s.D) ^ 4 * (SKSharp.EL.cubeFourth s p + 2 * B) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hα0 4)
      _ ≤ β ^ 8 * (SKSharp.EL.cubeFourth s p + 2 * B) :=
          mul_le_mul_of_nonneg_right hA4 (by linarith)
  have hintB : ∫ q, s.Q.pairCost s.D.profile.val 4 q ∂freeMeasure s.D ≤ β ^ 8 * (3 * B) := by
    calc _ ≤ (incidentVariance s.D) ^ 4 *
          (∫ q, SKSharp.EL.cubeFourth s q ∂freeMeasure s.D + (2 / (s.D.N:ℝ)) ^ 4) := hint
      _ ≤ (incidentVariance s.D) ^ 4 * (B + 2 * B) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hα0 4)
      _ ≤ β ^ 8 * (B + 2 * B) := mul_le_mul_of_nonneg_right hA4 (by linarith)
      _ = β ^ 8 * (3 * B) := by ring
  have hfp0 : 0 ≤ s.Q.pairCost s.D.profile.val 4 p := s.Q.pairCost_nonneg s.D.profile.val 4 p
  have hint0 : 0 ≤ ∫ q, s.Q.pairCost s.D.profile.val 4 q ∂freeMeasure s.D :=
    integral_nonneg fun q => s.Q.pairCost_nonneg s.D.profile.val 4 q
  have hH0 : 0 ≤ s.Q.pairCost s.D.profile.val 4 p +
      ∫ q, s.Q.pairCost s.D.profile.val 4 q ∂freeMeasure s.D := add_nonneg hfp0 hint0
  have hHb : s.Q.pairCost s.D.profile.val 4 p +
      ∫ q, s.Q.pairCost s.D.profile.val 4 q ∂freeMeasure s.D
      ≤ β ^ 8 * (SKSharp.EL.cubeFourth s p + 5 * B) := by
    calc _ ≤ β ^ 8 * (SKSharp.EL.cubeFourth s p + 2 * B) + β ^ 8 * (3 * B) :=
          add_le_add hfp hintB
      _ = β ^ 8 * (SKSharp.EL.cubeFourth s p + 5 * B) := by ring

  have hE_eq : Sites.siteError s.Q s.D.profile.val (fun _ => 1) (fun _ => 1)
      (jointTree (SKSharp.EL.emptyTimes p)) = incidentVariance s.D / (s.D.N:ℝ) := by
    rw [siteError_const]
    have hα : s.Q.alpha = incidentVariance s.D :=
      CompactRow.ofTrial_alpha s.D s.hm s.size s.time (SKSharp.WeakClock.of_upper s.clock)
    have hcast : ((s.m:ℝ) + 1) = (s.D.N:ℝ) := by exact_mod_cast hsz.symm
    rw [hα, hcast]
  have hEnn : 0 ≤ incidentVariance s.D / (s.D.N:ℝ) := div_nonneg hα0 hNpos.le
  have hEle : incidentVariance s.D / (s.D.N:ℝ) ≤ β ^ 2 * B := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hαβ hB hinv0 (sq_nonneg β)
  have hd : SKUpper.scalarSpeed s.D ≤ 2 * β ^ 2 := by
    have h := scalarSpeed_le_two s.D hN1n s.time
    rw [hsβ] at h
    exact h
  have hJ0 := hCn s.D s.m s.hm s.size hsβ s.time (SKSharp.WeakClock.of_upper s.clock) 0
    (SKSharp.EL.emptyTimes p)
  obtain ⟨hleaf, -, -, hbud⟩ := hJ0
  have hS := hbud (Sites.siteError s.Q s.D.profile.val (fun _ => 1) (fun _ => 1)
    (jointTree (SKSharp.EL.emptyTimes p))) (by rw [hE_eq]; exact hEnn)
  rw [hE_eq] at hS

  unfold SKSharp.EL.cubeTaylorCost
  dsimp only
  rw [hleaf, charge_joint_zero, hE_eq]
  have hWR := wR_le β (SKUpper.scalarSpeed s.D)
    (s.Q.pairCost s.D.profile.val 4 p + ∫ q, s.Q.pairCost s.D.profile.val 4 q ∂freeMeasure s.D)
    K1 hK1 hH0 hd
  have hKH := mul_le_mul_of_nonneg_left hHb hK1pos.le
  have hSE := mul_le_mul_of_nonneg_left hEle (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (Cn * (0 + 1) ^ 2))
  have hm4' : 0 ≤ SKSharp.EL.cubeFourth s p := hm4
  have hX : 0 ≤ K1 * β ^ 8 := mul_nonneg hK1pos.le (pow_nonneg hβpos.le 8)
  calc _ ≤ K1 * (s.Q.pairCost s.D.profile.val 4 p +
          ∫ q, s.Q.pairCost s.D.profile.val 4 q ∂freeMeasure s.D) +
          (2:ℝ) ^ (Cn * (0 + 1) ^ 2) * (incidentVariance s.D / (s.D.N:ℝ)) :=
        add_le_add hWR hS
    _ ≤ K1 * (β ^ 8 * (SKSharp.EL.cubeFourth s p + 5 * B)) +
          (2:ℝ) ^ (Cn * (0 + 1) ^ 2) * (β ^ 2 * B) := add_le_add hKH hSE
    _ ≤ (5 * (K1 * β ^ 8) + (2:ℝ) ^ (Cn * (0 + 1) ^ 2) * β ^ 2) *
          (B + SKSharp.EL.cubeFourth s p) := by
        nlinarith [mul_nonneg hX hm4', mul_nonneg hP hm4']

end SKSharp.EarlyLong.Proofs
