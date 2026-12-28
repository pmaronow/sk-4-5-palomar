module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open MeasureTheory

set_option maxHeartbeats 1000000 in

private theorem mixJoint_integrable {D : SKUpper.Trial} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    {path : Ω → SKUpper.Sample D}
    (hp : MeasurePreserving path P (SKUpper.physicalLaw D))
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {f : SKUpper.Level → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K) (hF : ∀ q, |f q| ≤ K)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun z : SKUpper.Level × Ω =>
      Z z.2 * (f z.1 * SKSharp.Moving.fluctuation D z.1 (path z.2))) (ν.prod P) := by
  have hpathJ : Measurable (fun p : SKUpper.Level × Ω => (p.1, path p.2)) :=
    measurable_fst.prodMk (hp.measurable.comp measurable_snd)
  have hfl : Measurable (fun p : SKUpper.Level × SKUpper.Sample D =>
      SKSharp.Moving.fluctuation D p.1 p.2) :=
    SKSharp.Moving.fluctuation_measurable_physical hN ht
  have hflJ : Measurable (fun p : SKUpper.Level × Ω =>
      SKSharp.Moving.fluctuation D p.1 (path p.2)) :=
    Measurable.comp (g := fun p : SKUpper.Level × SKUpper.Sample D =>
      SKSharp.Moving.fluctuation D p.1 p.2) (f := fun p : SKUpper.Level × Ω => (p.1, path p.2))
      hfl hpathJ
  have hmeasF : Measurable (fun z : SKUpper.Level × Ω =>
      f z.1 * SKSharp.Moving.fluctuation D z.1 (path z.2)) :=
    (hf.comp measurable_fst).mul hflJ
  have hZm : AEStronglyMeasurable (fun p : SKUpper.Level × Ω => Z p.2) (ν.prod P) :=
    hZ.aestronglyMeasurable.comp_snd
  have hmeas : AEStronglyMeasurable (fun z : SKUpper.Level × Ω =>
      Z z.2 * (f z.1 * SKSharp.Moving.fluctuation D z.1 (path z.2))) (ν.prod P) :=
    hZm.mul hmeasF.aestronglyMeasurable
  have hZ1 : Integrable (fun w => ‖Z w‖) P := (hZ.integrable one_le_two).norm
  have hg : Integrable (fun z : SKUpper.Level × Ω => K * ‖Z z.2‖) (ν.prod P) :=
    Integrable.mul_prod (integrable_const K) hZ1
  refine hg.mono' hmeas (ae_of_all _ fun z => ?_)
  have h1 : |f z.1 * SKSharp.Moving.fluctuation D z.1 (path z.2)| ≤ K := by
    rw [abs_mul]
    calc |f z.1| * |SKSharp.Moving.fluctuation D z.1 (path z.2)| ≤ K * 1 :=
          mul_le_mul (hF z.1) (SKSharp.Moving.fluctuation_bound D z.1 (path z.2))
            (abs_nonneg _) hK
      _ = K := mul_one K
  have h2 : ‖f z.1 * SKSharp.Moving.fluctuation D z.1 (path z.2)‖ ≤ K := by
    rw [Real.norm_eq_abs]; exact h1
  rw [norm_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

public theorem MixedPath : SKSharp.Low.MixedPathStatement := by
  intro P g X hB hR hS s B C σ F _hLate f K hf hK hF
  have hN : 2 ≤ X.D.N := by
    have h1 := X.hN
    have h2 := X.hn
    omega
  have ht : 0 < X.D.ρ := (Set.mem_Ioo.mp X.ht).1
  have hprob : IsProbabilityMeasure
      (SKSharp.Heat.Sites.anchoredLaw X.D ht F.stem) :=
    SKSharp.Heat.Sites.anchoredLaw_probability X.D ht F.stem
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure X.D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  have hmixFin : IsFiniteMeasure X.mixTail := by
    unfold SKSharp.Low.Sample.mixTail
    infer_instance
  have hν : X.mixTail ≤ SKUpper.freeMeasure X.D := Measure.restrict_le_self
  have hp := SKSharp.Heat.Sites.anchoredLaw_path_preserving X.D ht F.stem
  have hZ : MemLp F.H 2 (SKSharp.Heat.Sites.anchoredLaw X.D ht F.stem) :=
    ((hR s B C σ).2 F).1
  have hSq : (∫ w, (F.H w)^2 ∂(SKSharp.Heat.Sites.anchoredLaw X.D ht F.stem)) = B.A :=
    hS s B C σ F
  have hjoint := mixJoint_integrable (ν := X.mixTail) hp hN ht hf hK hF hZ

  have hint : Integrable (fun z => f z * F.bridge z) X.mixTail := by
    refine (Integrable.integral_prod_left hjoint).congr (ae_of_all _ fun z => ?_)
    dsimp only
    unfold SKSharp.Low.MixFocus.bridge
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)

  have hlongInt : (∫ q, SKSharp.Moving.longitudinal X.D q ∂X.mixTail) =
      ∫ q, SKUpper.longitudinal X.D q ∂X.mixTail :=
    integral_congr_ae (ae_of_all _ fun q => SKSharp.Thermal.longitudinal_eq_native X.D q)
  have hpair := SKSharp.Moving.signedConditionalOverlap_pair_price hp hN ht hν hf hK hF
    hZ hjoint
  have hbound : |∫ z, f z * F.bridge z ∂X.mixTail| ≤
      (2*K) * Real.sqrt B.A * Real.sqrt (16 * (∫ q, SKSharp.Moving.meanEnergy X.D q ∂X.mixTail)
        + 8 * (∫ q, SKUpper.longitudinal X.D q ∂X.mixTail)) := by
    have h := hpair
    rw [hSq, hlongInt] at h
    exact h
  have hA : 0 ≤ B.A := by
    rw [← hSq]
    exact integral_nonneg fun w => sq_nonneg _
  have hpt : ∀ z, 0 ≤ SKUpper.physicalThermalSquare X.D z := fun z => by
    unfold SKUpper.physicalThermalSquare
    exact integral_nonneg fun _ => sq_nonneg _
  have hR0 : 0 ≤ X.mixReserve g := le_trans (integral_nonneg fun z => hpt z) hB.tail
  have hEle : 16 * (∫ z, SKSharp.Moving.meanEnergy X.D z ∂X.mixTail) +
      8 * (∫ z, SKUpper.longitudinal X.D z ∂X.mixTail) ≤ X.mixReserve g := hB.score
  have hsq := Real.sqrt_le_sqrt hEle
  have hamgm : 2 * Real.sqrt B.A * Real.sqrt (X.mixReserve g) ≤ B.A + X.mixReserve g := by
    nlinarith [sq_nonneg (Real.sqrt B.A - Real.sqrt (X.mixReserve g)),
      Real.sq_sqrt hA, Real.sq_sqrt hR0]
  have h2K : 0 ≤ (2*K) * Real.sqrt B.A :=
    mul_nonneg (mul_nonneg (by norm_num) hK) (Real.sqrt_nonneg _)
  refine ⟨hint, ?_⟩
  calc |∫ z, f z * F.bridge z ∂X.mixTail|
      ≤ (2*K) * Real.sqrt B.A * Real.sqrt (16 * (∫ q, SKSharp.Moving.meanEnergy X.D q ∂X.mixTail)
        + 8 * (∫ q, SKUpper.longitudinal X.D q ∂X.mixTail)) := hbound
    _ ≤ (2*K) * Real.sqrt B.A * Real.sqrt (X.mixReserve g) :=
        mul_le_mul_of_nonneg_left hsq h2K
    _ = K * (2 * Real.sqrt B.A * Real.sqrt (X.mixReserve g)) := by ring
    _ ≤ K * (B.A + X.mixReserve g) := mul_le_mul_of_nonneg_left hamgm hK

end SKSharp.Lower.Proofs
