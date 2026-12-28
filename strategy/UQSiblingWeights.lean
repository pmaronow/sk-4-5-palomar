module
public import UQActualExterior
public import HeatCubicNativeArm
public import HeatCubicSitePayoff

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Thermal CompactShape
open scoped Classical InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

variable {X E : Type} [MeasurableSpace E]

def siblingExteriorWeight (D : Trial) (K : Kernel (Sample D) E)
    (G : (Sample D × Configuration D.N) × E → ℝ) (z : Sample D × Configuration D.N) : ℝ :=
  ∫ s, G (z,s) ∂K z.1

theorem siblingExteriorWeight_measurable (D : Trial) (K : Kernel (Sample D) E) [IsMarkovKernel K]
    {G : (Sample D × Configuration D.N) × E → ℝ} (hG : Measurable G) :
    Measurable (siblingExteriorWeight D K G) :=
  (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)).measurable

theorem siblingExteriorWeight_bound (D : Trial) (K : Kernel (Sample D) E) [IsMarkovKernel K]
    {G : (Sample D × Configuration D.N) × E → ℝ} {H : ℝ} (hG : ∀ z, |G z| ≤ H)
    (z : Sample D × Configuration D.N) :
    |siblingExteriorWeight D K G z| ≤ H := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun s => by simpa only [Real.norm_eq_abs] using hG (z,s))).trans_eq
    (by rw [probReal_univ,mul_one])

theorem siblingExteriorWeight_adapted (D : Trial) (q : Level)
    (K : @Kernel (Sample D) E (brownianPast D q) inferInstance) [IsMarkovKernel K]
    {G : (Sample D × Configuration D.N) × E → ℝ}
    (hG : ∀ σ : Configuration D.N, @Measurable (Sample D × E) ℝ
      (@Prod.instMeasurableSpace (Sample D) E (brownianPast D q) inferInstance) _
      (fun z => G ((z.1,σ),z.2))) (σ : Configuration D.N) :
    Measurable[brownianPast D q] (fun ω =>
      siblingExteriorWeight D (K.comap id (measurable_id'' (vectorSpinPast_le _ _))) G (ω,σ)) := by
  let f (z : Sample D × E) := G ((z.1,σ),z.2)
  exact (hG σ).stronglyMeasurable.integral_kernel_prod_right' (κ := K) |>.measurable

theorem exteriorTreeKernel_adapted (D : Trial) (q : Level) (T : CompactShape X) (t : clocks T) :
    Measurable[brownianPast D q] (fun z => exteriorTreeKernel D q T t z) := by
  unfold exteriorTreeKernel
  simp only [Kernel.comap_apply]
  exact (Kernel.measurable _).comp ((vectorTrialObservation_adapted D q).comp (comap_measurable Prod.fst))

theorem exteriorTreeKernel_cons (D : Trial) (q : Level) (T : CompactShape X) (P : CompactForestShape X)
    (t : clocks T) (u : forestClocks P) :
    trialPathForest D q (.cons T P) (t,u) =
      exteriorTreeKernel D q T t ×ₖ trialPathForest D q P u := by
  let _ : IsMarkovKernel (trialTreeKernel D q T t) := trialTreeKernel_markov D q T t
  let _ : IsMarkovKernel (trialForestKernel D q P u) := trialForestKernel_markov D q P u
  unfold trialPathForest exteriorTreeKernel
  simp only [trialForestKernel]
  rw [Kernel.comap_prod]

set_option maxHeartbeats 1500000 in
theorem rawExteriorPayoff_with_sibling (D : Trial) (q p : Level)
    (T : CompactShape X) (t : clocks T) (old x y : X)
    (K : Kernel (Sample D) E) [IsMarkovKernel K]
    {G : (Sample D × Configuration D.N) × E → ℝ} (hG : Measurable G)
    {L : ℝ} (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) :
    rawExteriorPayoff D q p T t old x y (siblingExteriorWeight D K G) =
      ∫ z : Sample D × (Outcome (Configuration D.N) T × E),
        G ((z.1,readName T z.2.1 old),z.2.2) *
          ⟪continuingIncrement D q p z.1,Path.unitSpin D (readName T z.2.1 x)⟫_ℝ *
          ⟪continuingIncrement D q p z.1,Path.unitSpin D (readName T z.2.1 y)⟫_ℝ
        ∂(physicalLaw D ⊗ₘ (exteriorTreeKernel D q T t ×ₖ K)) := by
  let P := physicalLaw D
  let A := exteriorTreeKernel D q T t
  let W := continuingIncrement D q p
  let g (z : Sample D × Outcome (Configuration D.N) T) := siblingExteriorWeight D K G (z.1,readName T z.2 old)
  let a (j : X) (z : Sample D × Outcome (Configuration D.N) T) := ⟪W z.1,Path.unitSpin D (readName T z.2 j)⟫_ℝ
  let F (z : Sample D × Outcome (Configuration D.N) T) := g z * a x z * a y z
  let F' (z : Sample D × (Outcome (Configuration D.N) T × E)) :=
    G ((z.1,readName T z.2.1 old),z.2.2)*a x (z.1,z.2.1)*a y (z.1,z.2.1)
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := outcomeSingleton (S := Configuration D.N) T
  have hF (j : X) : Measurable (fun z : Sample D × Outcome (Configuration D.N) T => (z.1,readName T z.2 j)) :=
    measurable_fst.prodMk ((measurable_of_finite (fun s : Outcome (Configuration D.N) T => readName T s j)).comp measurable_snd)
  have hW : Measurable W := (raw_mean_measurable D p).sub (raw_mean_measurable D q)
  have ha (j : X) : Measurable (a j) :=
    (hW.comp measurable_fst).inner ((measurable_of_finite (Path.unitSpin D)).comp (hF j).snd)
  have haB (j : X) (z : Sample D × Outcome (Configuration D.N) T) : |a j z| ≤ 2 :=
    (abs_real_inner_le_norm _ _).trans (by
      rw [Path.unitSpin_norm,mul_one]
      exact (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p z.1)
        (Path.meanNorm D q z.1)).trans_eq (by norm_num)))
  have hB (z : Sample D × Outcome (Configuration D.N) T) : ‖F z‖ ≤ 4*L := by
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (siblingExteriorWeight_bound D K hGb _) (haB x z)
      (abs_nonneg _) hL) (haB y z) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hB' (z : Sample D × (Outcome (Configuration D.N) T × E)) : ‖F' z‖ ≤ 4*L := by
    rw [Real.norm_eq_abs]
    unfold F'
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (hGb _) (haB x (z.1,z.2.1))
      (abs_nonneg _) hL) (haB y (z.1,z.2.1)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hm : Measurable F := (((siblingExteriorWeight_measurable D K hG).comp (hF old)).mul (ha x)).mul (ha y)
  let M (z : Sample D × (Outcome (Configuration D.N) T × E)) := (z.1,z.2.1)
  have hM : Measurable M := measurable_fst.prodMk measurable_snd.fst
  have hm' : Measurable F' := ((hG.comp (((hF old).comp hM).prodMk measurable_snd.snd)).mul
    ((ha x).comp hM)).mul ((ha y).comp hM)
  change (∫ z, F z ∂(P ⊗ₘ A)) = ∫ z, F' z ∂(P ⊗ₘ (A ×ₖ K))
  rw [Measure.integral_compProd (Integrable.of_bound hm.aestronglyMeasurable _ (.of_forall hB)),
    Measure.integral_compProd (Integrable.of_bound hm'.aestronglyMeasurable _ (.of_forall hB'))]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Kernel.prod_apply,integral_prod]
  · apply integral_congr_ae
    filter_upwards with σ
    change (∫ s, G ((ω,readName T σ old),s) ∂K ω) * a x (ω,σ) * a y (ω,σ) = _
    rw [← integral_mul_const,← integral_mul_const]
  · exact Integrable.of_bound (hm'.comp measurable_prodMk_left).aestronglyMeasurable _ (.of_forall fun z => hB' (ω,z))

end
end SKSharp.UpperFlank
