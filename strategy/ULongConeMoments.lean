module
public import ULongConeScale
public import ULongWindowLocal

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 2200000 in
theorem centeredSelf_moment_le_replica (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    {w : ℝ} (hw : 0 < w) (k : ℕ) :
    (∫ z, |centeredSelf D q z/w|^k ∂physicalLaw D) ≤ replicaMoment D q w k := by
  let μ := physicalLaw D
  let K := terminalKernel D q ×ₖ terminalKernel D q
  let f (s : PairSpin D) := (overlap D.N s.1 s.2-expectedSelfOverlap D q)/w
  have ht : oldTime D < 1 := by unfold oldTime; linarith only [hρ]
  let : IsProbabilityMeasure μ := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let : IsMarkovKernel (terminalKernel D q) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  let : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (_ ×ₖ _))
  let : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have hfirst : ∀ᵐ z ∂μ, ∀ i : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) ∂terminalKernel D q z) =
        vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1 i := by
    rw [ae_all_iff]
    intro i
    exact vectorConditionalTerminalSpinKernel_first_moment (n := D.N)
      D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht q i
  have hMean : ∀ᵐ z ∂μ, (∫ s, f s ∂K z) = centeredSelf D q z/w := by
    filter_upwards [hfirst] with z hz
    have hM : (∫ s : PairSpin D, overlap D.N s.1 s.2 ∂K z) = selfOverlap D q z := by
      unfold K
      rw [Kernel.prod_apply,QuantitativePaper.integral_overlap_spin_product]
      unfold selfOverlap QuantitativeFollowup.vectorSelfOverlap
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [hz]
      ring
    unfold f centeredSelf
    rw [integral_div,integral_sub Integrable.of_finite (integrable_const _),integral_const,hM]
    simp
  have hM := (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.mcq D q).div_const w
  have hInt : Integrable (fun z => |centeredSelf D q z/w|^k) μ := by
    apply Integrable.of_bound (hM.abs.pow_const k).aestronglyMeasurable ((1/w)^k)
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_div,abs_of_nonneg hw.le]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (actualCenteredSelf_abs_le D q z) hw.le) _
  have hIntK : Integrable (fun z : Sample D × PairSpin D => |f z.2|^k) (μ ⊗ₘ K) := by
    change Integrable _ (replicaLaw D q)
    exact (finiteObservable measurable_snd (fun s => |f s|^k)).integrable le_top
  change _ ≤ ∫ z : Sample D × PairSpin D, |f z.2|^k ∂(μ ⊗ₘ K)
  rw [Measure.integral_compProd hIntK]
  refine integral_mono_ae hInt (MomentBound.integrateKernel hIntK) ?_
  filter_upwards [hMean] with z hz
  change |centeredSelf D q z/w|^k ≤ ∫ s, |f s|^k ∂K z
  rw [← hz]
  refine (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs k).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) k).map_integral_le (by fun_prop) isClosed_Ici
    (.of_forall fun _ => abs_nonneg _) Integrable.of_finite Integrable.of_finite

theorem clipTailAt_le_local_moment (D : Trial) (hρ : 0 < D.ρ) {q : Level} {b w B : ℝ}
    (hb : 0 < b) (hw : 0 < w) (k : ℕ)
    (hMom : replicaMoment D q w k ≤ B^k) :
    clipTailAt D (2*b) q ≤ (w*B/b)^k := by
  let V := centeredSelf D q
  let g (z : Sample D) := |V z/w|^k
  let μ := physicalLaw D
  have hM := (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.mcq D q).div_const w
  have hI : Integrable g μ := by
    apply Integrable.of_bound (hM.abs.pow_const k).aestronglyMeasurable ((1/w)^k)
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_div,abs_of_nonneg hw.le]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (actualCenteredSelf_abs_le D q z) hw.le) _
  have hPoint (z : Sample D) :
      (if b < |V z| then V z^2 else 0) ≤ (w/b)^k*g z := by
    have hEq : (w/b)^k*g z = (|V z|/b)^k := by
      unfold g
      rw [← mul_pow,abs_div,abs_of_nonneg hw.le]
      field_simp
    rw [hEq]
    split
    next hz =>
      have hU := actualCenteredSelf_abs_le D q z
      have h₁ : 1 ≤ (|V z|/b)^k := one_le_pow₀ ((one_le_div hb).2 hz.le)
      exact ((sq_abs (V z)).symm.le.trans (pow_le_one₀ (abs_nonneg _) hU)).trans h₁
    · positivity
  unfold clipTailAt
  rw [show 2*b/2=b by ring]
  calc
    _ ≤ ∫ z, (w/b)^k*g z ∂μ := integral_mono_of_nonneg
      (.of_forall fun _ => by split_ifs <;> positivity) (hI.const_mul _) (.of_forall hPoint)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left ((centeredSelf_moment_le_replica D hρ q hw k).trans hMom)
        (pow_nonneg (div_nonneg hw.le hb.le) _)).trans_eq
          (by rw [← mul_pow]; congr 1; ring)

theorem actualCone_le_local_moments (D : Trial) (hρ : 0 < D.ρ) {b w B : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hB : 0 ≤ B)
    {η : Measure Level} [IsFiniteMeasure η] (hη : η.real univ ≤ 1)
    {π : Measure (Level × Level)} (hπ : π.map Prod.fst ≤ (2:ℝ≥0∞) • η) (k : ℕ)
    (hMom : ∀ᵐ q ∂η, replicaMoment D q w k ≤ B^k)
    (hSpan : w*B/b ≤ 1/2) :
    actualCone D b π ≤ 2*(1/2:ℝ)^k := by
  have hA := actualCone_le_marginal_tail D hb.le hπ
  have hC : ∀ᵐ q ∂η, clipTailAt D (2*b) q ≤ (1/2:ℝ)^k := hMom.mono fun q hq =>
    (clipTailAt_le_local_moment D hρ hb hw k hq).trans
      (pow_le_pow_left₀ (by positivity) hSpan _)
  have hT := integral_mono_ae (clipTailAt_integrable D (2*b) η) (integrable_const _) hC
  rw [integral_const,smul_eq_mul] at hT
  have hT' := (mul_le_of_le_one_left (pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) k) hη)
  exact hA.trans (mul_le_mul_of_nonneg_left (hT.trans hT') (by norm_num))

end
end SKSharp.UpperFlank
