module
public import UOrderedReplace
public import UOrderedGroups
public import PathDensity
public import SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.Main

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb (cs_bound)

def pinCarrier (D : Trial) (v : ℝ) : Set Level :=
  freeSupport D ∩ (physicalInterior ∩ {q | v ≤ cdf D q})

theorem pinCarrier_measurable (D : Trial) (v : ℝ) : MeasurableSet (pinCarrier D v) := by
  have hSupport : MeasurableSet (freeSupport D) := Measure.isClosed_support.measurableSet
  have hInterior : MeasurableSet physicalInterior := measurable_subtype_coe measurableSet_Ioo
  exact hSupport.inter (hInterior.inter (measurableSet_le measurable_const
    ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe)))

set_option maxHeartbeats 1200000 in
theorem planted_submeasure_pin (D : Trial) (hD : MomentTrial D) {v W : ℝ} (hv : 0 < v) (hW : 0 ≤ W)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (hS : ∀ᵐ q ∂η, q ∈ pinCarrier D v)
    {w : Level → ℝ} (hw : Measurable w) (hB : ∀ q, |w q| ≤ W) :
    (∫ z, (∫ q, w q*rawPlanted D q z ∂η)^2 ∂physicalLaw D) ≤
      16/(clockMass D.N D.β D.ρ*v)*(W^2*η.real univ) := by
  let ν := freeMeasure D
  let I := pinCarrier D v
  let Y := rawPlanted D
  have hν : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  have hEta : IsFiniteMeasure η := isFiniteMeasure_of_le ν hη
  obtain ⟨f,d⟩ := Path.Density.of_map (χ:=η) (ν:=ν) measurable_id (zero_le_one' ℝ) (by simpa using hη)
  let a : Level → ℝ := I.indicator w
  let w' : Level → ℝ := fun q => f q*a q
  have hI : MeasurableSet I := pinCarrier_measurable D v
  have ha : Measurable a := hw.indicator hI
  have haB : ∀ q, |a q| ≤ W := fun q => by
    by_cases hq : q ∈ I
    · simpa only [a,indicator_of_mem hq] using hB q
    · simp only [a,indicator_of_notMem hq,abs_zero]; exact hW
  have hw' : Measurable w' := d.measurable.mul ha
  have hB' (q : Level) : |w' q| ≤ W := by
    unfold w'
    rw [abs_mul,abs_of_nonneg (d.bounds q).1]
    exact (mul_le_mul (d.bounds q).2 (haB q) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hSupport : ∀ᵐ q ∂ν, w' q ≠ 0 → q ∈ freeSupport D ∧ q ∈ physicalInterior ∧ v ≤ cdf D q :=
    .of_forall fun q hq => by
      by_contra hx
      exact hq (by simp [w',a,indicator_of_notMem (show q ∉ I from hx)])
  have hYjoint : Measurable (Function.uncurry Y) := rawPlanted_joint D
  have hEq (z : Sample D) : (∫ q,w q*Y q z ∂η) = ∫ q,w' q*Y q z ∂ν := by
    have hY : Measurable (fun q : Level => Y q z) :=
      @Measurable.of_uncurry_right Level (Sample D) ℝ _ _ _ Y hYjoint z
    calc
      _ = ∫ q,a q*Y q z ∂η := integral_congr_ae (hS.mono fun q hq => by
        change w q*Y q z = I.indicator w q*Y q z
        rw [indicator_of_mem (show q ∈ I from hq)])
      _ = ∫ q, f q*(a q*Y q z) ∂ν := d.move _ (ha.mul hY)
      _ = _ := by simp only [w',mul_assoc]
  have hMass : (∫ q, f q ∂ν) = η.real univ := by
    simpa only [mul_one,integral_const,smul_eq_mul] using (d.move (fun _ => (1:ℝ)) measurable_const).symm
  have hSQ : (∫ q,w' q^2 ∂ν) ≤ W^2*η.real univ := by
    rw [← hMass,← integral_const_mul]
    have hfI : Integrable f ν := Integrable.of_bound d.measurable.aestronglyMeasurable 1
      (.of_forall fun q => by rw [Real.norm_of_nonneg (d.bounds q).1]; exact (d.bounds q).2)
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hfI.const_mul _) (.of_forall fun q => ?_)
    change w' q^2 ≤ W^2*f q
    unfold w'
    rw [mul_pow]
    have hS : f q^2 ≤ f q := by
      rw [pow_two]
      exact mul_le_of_le_one_right (d.bounds q).1 (d.bounds q).2
    have hAS : a q^2 ≤ W^2 := by rw [← sq_abs (a q)]; exact pow_le_pow_left₀ (abs_nonneg _) (haB q) _
    exact (mul_le_mul hS hAS (sq_nonneg _) (d.bounds q).1).trans_eq (mul_comm _ _)
  change (∫ z, (∫ q,w q*Y q z ∂η)^2 ∂physicalLaw D) ≤ _
  simp_rw [hEq]
  exact (rawPlanted_band_square D hD hv hw' hW hB' hSupport).trans
    (mul_le_mul_of_nonneg_left hSQ (div_nonneg (by norm_num) (mul_pos (Energy.clockMass_pos D hD.2.2.1) hv).le))

theorem planted_weightedAverage_bdd (D : Trial) (η : Measure Level) [IsFiniteMeasure η]
    {W : ℝ} {w : Level → ℝ} (hw : Measurable w) (hW : 0 ≤ W) (hB : ∀ q, |w q| ≤ W) :
    MemLp (fun z => ∫ q,w q*rawPlanted D q z ∂η) ⊤ (physicalLaw D) := by
  let f : Level × Sample D → ℝ := fun p => w p.1*rawPlanted D p.1 p.2
  have hf : Measurable f := (hw.comp measurable_fst).mul (rawPlanted_joint D)
  apply MemLp.of_bound (hf.stronglyMeasurable.integral_prod_left' (μ:=η)).aestronglyMeasurable (W*4*η.real univ)
  exact .of_forall fun z => norm_integral_le_of_norm_le_const (.of_forall fun q => by
    change |w q * rawPlanted D q z| ≤ W*4
    rw [abs_mul]
    exact mul_le_mul (hB q) (rawPlanted_bound D q z) (abs_nonneg _) hW)

theorem covariance_product {L Ω : Type*} [MeasurableSpace L] [MeasurableSpace Ω]
    (a b : Measure L) (P : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure P]
    (Y Z : L → Ω → ℝ) (hY : Measurable (Function.uncurry Y)) (hZ : Measurable (Function.uncurry Z))
    {A B : ℝ} (hA : 0 ≤ A) (hAY : ∀ q z, |Y q z| ≤ A) (hBZ : ∀ q z, |Z q z| ≤ B) :
    (∫ z, pairedCovariance P Y Z z.1 z.2 ∂a.prod b) =
      ∫ ω, (∫ q,Y q ω ∂a)*(∫ q,Z q ω ∂b) ∂P := by
  let F (z : (L×L)×Ω) := Y z.1.1 z.2 * Z z.1.2 z.2
  let p : (L×L)×Ω → L×Ω := fun x => (x.1.1,x.2)
  let q : (L×L)×Ω → L×Ω := fun x => (x.1.2,x.2)
  have hp : Measurable p := measurable_fst.fst.prodMk measurable_snd
  have hq : Measurable q := measurable_fst.snd.prodMk measurable_snd
  have hF : Measurable F := (hY.comp hp).mul (hZ.comp hq)
  have hFI : Integrable F ((a.prod b).prod P) := Integrable.of_bound hF.aestronglyMeasurable (A*B)
    (.of_forall fun z => by
      change |Y z.1.1 z.2 * Z z.1.2 z.2| ≤ A*B
      rw [abs_mul]
      exact mul_le_mul (hAY z.1.1 z.2) (hBZ z.1.2 z.2) (abs_nonneg _) hA)
  change (∫ z,∫ ω,F (z,ω) ∂P ∂a.prod b) = _
  rw [integral_integral_swap hFI]
  apply integral_congr_ae
  exact .of_forall fun ω => integral_prod_mul (fun q => Y q ω) (fun q => Z q ω)

set_option backward.isDefEq.respectTransparency true in
theorem planted_covariance_product (D : Trial) (a b : Measure Level) [IsFiniteMeasure a] [IsFiniteMeasure b]
    {W : ℝ} {w : Level → ℝ} (hw : Measurable w) (hW : 0 ≤ W) (hB : ∀ q, |w q| ≤ W) :
    (∫ z, plantedOrderedCovariance D w z ∂a.prod b) =
      ∫ ω, (∫ q,w q*rawPlanted D q ω ∂a)*(∫ q,rawPlanted D q ω ∂b) ∂physicalLaw D := by
  let P := physicalLaw D
  let Y := rawPlanted D
  let Z : Level → Sample D → ℝ := fun q ω => w q*Y q ω
  let _ : IsProbabilityMeasure P := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hY : Measurable (Function.uncurry Y) := rawPlanted_joint D
  have hZ : Measurable (Function.uncurry Z) := (hw.comp measurable_fst).mul hY
  have hZB (q : Level) (ω : Sample D) : |Z q ω| ≤ W*4 := by
    unfold Z
    rw [abs_mul]
    exact mul_le_mul (hB q) (rawPlanted_bound D q ω) (abs_nonneg _) hW
  have hEq (q : Level×Level) : plantedOrderedCovariance D w q = pairedCovariance P Z Y q.1 q.2 := by
    unfold plantedOrderedCovariance pairedCovariance
    change w q.1*(∫ ω,Y q.1 ω*Y q.2 ω ∂P) = ∫ ω,Z q.1 ω*Y q.2 ω ∂P
    rw [← integral_const_mul]
    simp only [Z,mul_assoc]
  simp_rw [hEq]
  exact covariance_product a b P Z Y hZ hY (by positivity) hZB (rawPlanted_bound D)

end
end SKSharp.UpperFlank
