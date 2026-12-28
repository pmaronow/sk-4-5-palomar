module
public import UQCutoffKernel
public import UQPhysicalPrices
public import UQExteriorReplacement

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Thermal CompactShape
open scoped Classical InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

variable {X : Type}

def exteriorTreeKernel (D : Trial) (q : Level) (T : CompactShape X) (t : clocks T) :
    Kernel (Sample D) (Outcome (Configuration D.N) T) :=
  (trialTreeKernel D q T t).comap
    (vectorTrialObservation D q ∘ Prod.fst) ((vectorTrialObservation_measurable D q).comp measurable_fst)

instance exteriorTreeKernel_markov (D : Trial) (q : Level) (T : CompactShape X) (t : clocks T) :
    IsMarkovKernel (exteriorTreeKernel D q T t) := by
  let _ := trialTreeKernel_markov D q T t
  unfold exteriorTreeKernel
  infer_instance

abbrev exteriorTreeLaw (D : Trial) (q : Level) (T : CompactShape X) (t : clocks T) :=
  physicalLaw D ⊗ₘ exteriorTreeKernel D q T t

abbrev exteriorCutoffTreeLaw (D : Trial) (q b : Level) (T : CompactShape X) (t : clocks T) :=
  physicalLaw D ⊗ₘ physical_cutoff_kernel D q b T t

abbrev ExteriorCutoffSample (D : Trial) (T : CompactShape X) :=
  Sample D × (VectorState D.N × Outcome (Configuration D.N) T)

def cutoffName (D : Trial) (T : CompactShape X) (x : X)
    (z : ExteriorCutoffSample D T) : ExteriorSample D :=
  (z.1,z.2.1,readName T z.2.2 x)

theorem cutoffName_measurable (D : Trial) (T : CompactShape X) (x : X) :
    Measurable (cutoffName D T x) := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  exact measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_of_finite (fun z => readName T z x)).comp measurable_snd.snd))

theorem exteriorCutoffTreeLaw_map_terminal (D : Trial) (hρ : 0 < D.ρ)
    {q b : Level} (hqb : q ≤ b) (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t) :
    (exteriorCutoffTreeLaw D q b T t).map (Prod.map id Prod.snd) = exteriorTreeLaw D q T t := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := physical_cutoff_kernel_markov D q b T t
  rw [← Measure.compProd_map measurable_snd]
  apply congrArg (fun K => physicalLaw D ⊗ₘ K)
  ext z A hA
  rw [Kernel.map_apply _ measurable_snd,physical_cutoff_spin_marginal D hρ hqb T t h,
    exteriorTreeKernel,Kernel.comap_apply]
  rfl

theorem exteriorCutoffTreeLaw_map_name (D : Trial) (hρ : 0 < D.ρ)
    (q b : Level) (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t)
    (x : X) (hx : (shapeLabels T).count x = 1) :
    (exteriorCutoffTreeLaw D q b T t).map (cutoffName D T x) = exteriorLaw D q b := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := physical_cutoff_kernel_markov D q b T t
  let _ := outcomeSingleton (S := Configuration D.N) T
  have hf : Measurable (Prod.map (id : VectorState D.N → VectorState D.N) (fun z : Outcome (Configuration D.N) T => readName T z x)) :=
    measurable_id.prodMap (measurable_of_finite _)
  change (exteriorCutoffTreeLaw D q b T t).map (Prod.map id
    (Prod.map id (fun z : Outcome (Configuration D.N) T => readName T z x))) = _
  rw [← Measure.compProd_map hf]
  apply congrArg (fun K => physicalLaw D ⊗ₘ K)
  ext z A hA
  rw [Kernel.map_apply _ hf,physical_cutoff_named_record D hρ q b T t h x hx]

def rawExteriorPayoff (D : Trial) (q p : Level) (T : CompactShape X) (t : clocks T)
    (old x y : X) (G : Sample D × Configuration D.N → ℝ) : ℝ :=
  ∫ z : Sample D × Outcome (Configuration D.N) T,
    G (z.1,readName T z.2 old) *
      ⟪continuingIncrement D q p z.1,Path.unitSpin D (readName T z.2 x)⟫_ℝ *
      ⟪continuingIncrement D q p z.1,Path.unitSpin D (readName T z.2 y)⟫_ℝ ∂exteriorTreeLaw D q T t

def frozenExteriorPayoff (D : Trial) (q p b : Level)
    (G : Sample D × Configuration D.N → ℝ) : ℝ :=
  ∫ z, G (z.1,z.2.2)*(exteriorMeanIncrement D q p b z)^2 ∂exteriorLaw D q b

private theorem nameTerminalLp (D : Trial) (q p b : Level) (T : CompactShape X) (t : clocks T) (x : X)
    [IsProbabilityMeasure (exteriorCutoffTreeLaw D q b T t)] :
    MemLp (fun z => exteriorTerminalIncrement D q p (cutoffName D T x z)) ⊤
      (exteriorCutoffTreeLaw D q b T t) := by
  have hW := ((raw_mean_measurable D p).sub (raw_mean_measurable D q)).comp
    (measurable_fst : Measurable (Prod.fst : ExteriorSample D → Sample D))
  have hF : Measurable (exteriorTerminalIncrement D q p) :=
    hW.inner ((Path.branchSpin_measurable D).comp measurable_snd)
  refine MemLp.of_bound (hF.comp (cutoffName_measurable D T x)).aestronglyMeasurable 2
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [Path.branchSpin_norm,mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p z.1)
      (Path.meanNorm D q z.1)).trans_eq (by norm_num)))

private theorem nameMeanLp (D : Trial) (q p b : Level) (T : CompactShape X) (t : clocks T) (x : X)
    [IsProbabilityMeasure (exteriorCutoffTreeLaw D q b T t)] :
    MemLp (fun z => exteriorMeanIncrement D q p b (cutoffName D T x z)) ⊤
      (exteriorCutoffTreeLaw D q b T t) := by
  have hW := ((raw_mean_measurable D p).sub (raw_mean_measurable D q)).comp
    (measurable_fst : Measurable (Prod.fst : ExteriorSample D → Sample D))
  have hF : Measurable (exteriorMeanIncrement D q p b) :=
    hW.inner ((Path.branchMean_measurable D b).comp measurable_snd)
  refine MemLp.of_bound (hF.comp (cutoffName_measurable D T x)).aestronglyMeasurable 2
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul ((norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p z.1)
      (Path.meanNorm D q z.1)).trans_eq (by norm_num))) (Path.branchMean_norm D b _)
      (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))

private theorem terminal_mem_meas (D : Trial) (q p : Level) :
    Measurable (exteriorTerminalIncrement D q p) :=
  (((raw_mean_measurable D p).sub (raw_mean_measurable D q)).comp measurable_fst).inner
    ((Path.branchSpin_measurable D).comp measurable_snd)

private theorem mean_mem_meas (D : Trial) (q p b : Level) :
    Measurable (exteriorMeanIncrement D q p b) :=
  (((raw_mean_measurable D p).sub (raw_mean_measurable D q)).comp measurable_fst).inner
    ((Path.branchMean_measurable D b).comp measurable_snd)

private theorem residual_mem_meas (D : Trial) (q p b : Level) :
    Measurable (exteriorResidualIncrement D q p b) :=
  (((raw_mean_measurable D p).sub (raw_mean_measurable D q)).comp measurable_fst).inner
    ((Path.branchResidual_measurable D b).comp measurable_snd)

private theorem weightedClippedMemLp (D : Trial) (q b : Level) (T : CompactShape X) (t : clocks T)
    [IsFiniteMeasure (exteriorCutoffTreeLaw D q b T t)] (old : X) {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G)
    {L : ℝ} (hb : ∀ z, |G z| ≤ L) :
    MemLp (fun z : ExteriorCutoffSample D T => G (z.1,readName T z.2.2 old)) ⊤
      (exteriorCutoffTreeLaw D q b T t) := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  have hmap : Measurable (fun z : ExteriorCutoffSample D T => (z.1,readName T z.2.2 old)) :=
    measurable_fst.prodMk ((measurable_of_finite (fun z => readName T z old)).comp measurable_snd.snd)
  exact MemLp.of_bound (hG.comp hmap).aestronglyMeasurable L
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _)

set_option maxHeartbeats 1000000 in
theorem rawExteriorPayoff_at_cutoff (D : Trial) (hρ : 0 < D.ρ) {q b : Level} (hqb : q ≤ b)
    (p : Level) (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t)
    (old x y : X) {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) :
    rawExteriorPayoff D q p T t old x y G =
      ∫ z : ExteriorCutoffSample D T, G (z.1,readName T z.2.2 old) *
        exteriorTerminalIncrement D q p (cutoffName D T x z) *
        exteriorTerminalIncrement D q p (cutoffName D T y z) ∂exteriorCutoffTreeLaw D q b T t := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  let f : Sample D × Outcome (Configuration D.N) T → ℝ := fun z =>
    G (z.1,readName T z.2 old) *
      ⟪continuingIncrement D q p z.1,Path.unitSpin D (readName T z.2 x)⟫_ℝ *
      ⟪continuingIncrement D q p z.1,Path.unitSpin D (readName T z.2 y)⟫_ℝ
  have hM (j : X) : Measurable (fun z : Sample D × Outcome (Configuration D.N) T =>
      (z.1,readName T z.2 j)) := measurable_fst.prodMk ((measurable_of_finite
      (fun s : Outcome (Configuration D.N) T => readName T s j)).comp measurable_snd)
  have hW := (raw_mean_measurable D p).sub (raw_mean_measurable D q)
  have hF (j : X) : Measurable (fun z : Sample D × Outcome (Configuration D.N) T =>
      ⟪continuingIncrement D q p z.1,Path.unitSpin D (readName T z.2 j)⟫_ℝ) :=
    (hW.comp measurable_fst).inner ((measurable_of_finite (Path.unitSpin D)).comp ((hM j).snd))
  have hf : Measurable f := ((hG.comp (hM old)).mul (hF x)).mul (hF y)
  change (∫ z, f z ∂exteriorTreeLaw D q T t) =
    ∫ z, f (Prod.map id Prod.snd z) ∂exteriorCutoffTreeLaw D q b T t
  rw [← integral_map (measurable_id.prodMap measurable_snd).aemeasurable hf.aestronglyMeasurable,
    exteriorCutoffTreeLaw_map_terminal D hρ hqb T t h]

set_option maxHeartbeats 1150000 in

theorem rawExteriorPayoff_replace (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H)
    (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t)
    (old x y : X) (ho : (shapeLabels T).count old = 1)
    (hx : (shapeLabels T).count x = 1) (hy : (shapeLabels T).count y = 1)
    {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ} (hL : 0 ≤ L)
    (hGb : ∀ z, |G z| ≤ L) :
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    |rawExteriorPayoff D q p T t old x y G-frozenExteriorPayoff D q p b G| ≤
      2*L*Real.sqrt R*Real.sqrt (8*physicalThermalSquare D q+2*R) := by
  intro R
  let P := exteriorCutoffTreeLaw D q b T t
  let F (z : ExteriorCutoffSample D T) := G (z.1,readName T z.2.2 old)
  let A (j : X) (z : ExteriorCutoffSample D T) := exteriorTerminalIncrement D q p (cutoffName D T j z)
  let C (z : ExteriorCutoffSample D T) := exteriorMeanIncrement D q p b (cutoffName D T old z)
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := physical_cutoff_kernel_markov D q b T t
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hM (j : X) (hj : (shapeLabels T).count j=1) (f : ExteriorSample D → ℝ) (hf : Measurable f) :
      (∫ z, f (cutoffName D T j z) ∂P) = ∫ z, f z ∂exteriorLaw D q b := by
    rw [← integral_map (cutoffName_measurable D T j).aemeasurable hf.aestronglyMeasurable]
    rw [show P.map (cutoffName D T j) = _ from exteriorCutoffTreeLaw_map_name D hρ q b T t h j hj]
  have hCut := exterior_mean_thermal_clock D hN hρ hqp hqb hu hv hSince hCDF hWidth
  have hT := exterior_terminal_thermal D hN hρ hqp hqb.le
  have hT₀ : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  have hR₀ : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans hCut.1
  have hA (j : X) (hj : (shapeLabels T).count j=1) :
      (∫ z, (A j z)^2 ∂P) ≤ 8*physicalThermalSquare D q+2*R := by
    change (∫ z, (exteriorTerminalIncrement D q p (cutoffName D T j z))^2 ∂P) ≤ _
    rw [hM j hj _ ((terminal_mem_meas D q p).pow_const 2)]
    exact hT.trans (by linarith only [hT₀,hR₀])
  have hC : (∫ z, (C z)^2 ∂P) ≤ 8*physicalThermalSquare D q+2*R := by
    change (∫ z, (exteriorMeanIncrement D q p b (cutoffName D T old z))^2 ∂P) ≤ _
    rw [hM old ho _ ((mean_mem_meas D q p b).pow_const 2)]
    exact hCut.2
  have diff (j : X) (z : ExteriorCutoffSample D T) :
      A j z-C z=exteriorResidualIncrement D q p b (cutoffName D T j z) := by
    unfold A C exteriorResidualIncrement exteriorTerminalIncrement exteriorMeanIncrement Path.branchResidual
    rw [inner_sub_right]
    rfl
  have hDiff (j : X) (hj : (shapeLabels T).count j=1) :
      (∫ z, (A j z-C z)^2 ∂P) ≤ R := by
    simp_rw [diff]
    rw [hM j hj _ ((residual_mem_meas D q p b).pow_const 2)]
    exact hCut.1
  have hZ : (∫ z, F z*(C z)^2 ∂P) = frozenExteriorPayoff D q p b G := by
    change (∫ z, (fun a : ExteriorSample D => G (a.1,a.2.2)*(exteriorMeanIncrement D q p b a)^2)
      (cutoffName D T old z) ∂P) = _
    exact hM old ho _ ((hG.comp (measurable_fst.prodMk measurable_snd.snd)).mul
      ((mean_mem_meas D q p b).pow_const 2))
  rw [rawExteriorPayoff_at_cutoff D hρ hqb.le p T t h old x y hG,← hZ]
  exact replace_two_exterior_observations hL (weightedClippedMemLp D q b T t old hG hGb)
    (nameTerminalLp D q p b T t x) (nameTerminalLp D q p b T t y) (nameMeanLp D q p b T t old)
    (.of_forall fun z => hGb _) (hA y hy) hC (hDiff x hx) (hDiff y hy)

theorem rawExteriorPayoff_thermal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (T : CompactShape X) (t : clocks T) (h : clockOrdered q T t)
    (old x y : X) (hx : (shapeLabels T).count x = 1) (hy : (shapeLabels T).count y = 1)
    {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ} (hL : 0 ≤ L)
    (hGb : ∀ z, |G z| ≤ L) :
    |rawExteriorPayoff D q p T t old x y G| ≤ L*(4*physicalThermalSquare D q) := by
  let P := exteriorCutoffTreeLaw D q q T t
  let A (j : X) (z : ExteriorCutoffSample D T) := exteriorTerminalIncrement D q p (cutoffName D T j z)
  let F (z : ExteriorCutoffSample D T) := G (z.1,readName T z.2.2 old)
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := physical_cutoff_kernel_markov D q q T t
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hAi (j : X) : Integrable (fun z => (A j z)^2) P :=
    (Power.boundedPow (nameTerminalLp D q p q T t j) 2).integrable le_top
  have hA (j : X) (hj : (shapeLabels T).count j=1) :
      (∫ z, (A j z)^2 ∂P) ≤ 4*physicalThermalSquare D q := by
    change (∫ z, (exteriorTerminalIncrement D q p (cutoffName D T j z))^2 ∂P) ≤ _
    rw [← integral_map (cutoffName_measurable D T j).aemeasurable
      ((terminal_mem_meas D q p).pow_const 2).aestronglyMeasurable]
    rw [show P.map (cutoffName D T j) = _ from exteriorCutoffTreeLaw_map_name D hρ q q T t h j hj]
    exact exterior_terminal_thermal D hN hρ hqp le_rfl
  rw [rawExteriorPayoff_at_cutoff D hρ (le_rfl (a := q)) p T t h old x y hG]
  change |∫ z, F z*A x z*A y z ∂P| ≤ _
  refine abs_integral_le_integral_abs.trans ?_
  have hh := Energy.integral_abs_le_sqrt_mul (f := fun z => F z*A x z*A y z)
    ((hAi x).const_mul (L^2)) (hAi y)
    (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (.of_forall fun _ => sq_nonneg _) ?_
  swap
  · exact .of_forall fun z => by
      rw [abs_mul,abs_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL,
        Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hGb _) (abs_nonneg _)) (abs_nonneg _)
  have hT₀ : 0 ≤ 4*physicalThermalSquare D q := mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL] at hh
  refine hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hA x hx)) hL)
    (Real.sqrt_le_sqrt (hA y hy)) (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_assoc,Real.mul_self_sqrt hT₀]

theorem frozenExteriorPayoff_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H)
    {G : Sample D × Configuration D.N → ℝ} {L : ℝ} (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) :
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    |frozenExteriorPayoff D q p b G| ≤ L*(8*physicalThermalSquare D q+2*R) := by
  intro R
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsMarkovKernel (momentBranchKernel D q b) := (Path.forkEntrance D hN hρ q b hqb.le).1
  let P := exteriorLaw D q b
  let C := exteriorMeanIncrement D q p b
  let F (z : ExteriorSample D) := G (z.1,z.2.2)
  have hCi : Integrable (fun z => (C z)^2) P := by
    refine Integrable.of_bound ((mean_mem_meas D q p b).pow_const 2).aestronglyMeasurable 4 (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    have h : ‖continuingIncrement D q p z.1‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p z.1) (Path.meanNorm D q z.1)).trans_eq (by norm_num))
    have hV : |C z| ≤ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul h (Path.branchMean_norm D b z.2) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    exact (pow_le_pow_left₀ (abs_nonneg _) hV 2).trans_eq (by norm_num)
  change |∫ z, F z*(C z)^2 ∂P| ≤ _
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hCi.const_mul L) ?_).trans ?_)
  · exact .of_forall fun z => by
      change |F z*(C z)^2| ≤ L*(C z)^2
      rw [abs_mul,abs_of_nonneg (sq_nonneg (C z))]
      exact mul_le_mul_of_nonneg_right (hGb _) (sq_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (exterior_mean_thermal_clock D hN hρ hqp hqb hu hv hSince hCDF hWidth).2 hL

end
end SKSharp.UpperFlank
