module
public import SKUpper.Statements.III.RetainedStemLaw
public import SKUpper.Definitions.Tree
public import SKUpper.Statements.II.ReceivingRuleThermalParts
public import SKUpper.Statements.III.ReceiveProjectionKernels

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open QuantitativePaper

namespace SKUpper

private theorem overlap_abs_le_one {n : ℕ} (hn : 0 < n) (σ τ : Configuration n) :
    |overlap n σ τ| ≤ 1 := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold overlap
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  calc
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |Paper.spinSign (σ i) * Paper.spinSign (τ i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = 1 := by simp [abs_mul, Paper.abs_spinSign, hnR.ne']

private theorem enteringSelf_eq_norm_sq (D : Trial) (z : Level)
    (g : Couplings D.N) (x : Fin D.N → ℝ) :
    enteringSelf D z g x =
      ‖vectorMeasureGradient D.profile.val D.β (oldTime D) z (g, 0) (WithLp.toLp 2 x)‖ ^ 2 /
        (D.N : ℝ) := by
  rw [enteringSelf, EuclideanSpace.real_norm_sq_eq]

private theorem enteringSelf_abs_le_one (D : Trial) (z : Level)
    (g : Couplings D.N) (x : Fin D.N → ℝ) : |enteringSelf D z g x| ≤ 1 := by
  rw [enteringSelf_eq_norm_sq, abs_of_nonneg (by positivity),
    div_le_one₀ (Nat.cast_pos.mpr D.positiveSize)]
  calc
    _ ≤ (Real.sqrt (D.N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D)
          z (g, 0) (WithLp.toLp 2 x)) 2
    _ = (D.N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)

private theorem measurable_normalized_gradient_norm {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (z : Level) :
    Measurable (fun p : Couplings n × (Fin n → ℝ) =>
      ‖vectorMeasureGradient μ β t z (p.1, 0) (WithLp.toLp 2 p.2)‖ ^ 2 / (n : ℝ)) := by
  let input : Couplings n × (Fin n → ℝ) → Level × VectorParameter n :=
    fun p => (z, ((p.1, 0), WithLp.toLp 2 p.2))
  let grad : Level × VectorParameter n → Field n :=
    fun p => vectorMeasureGradient μ β t p.1 p.2.1 p.2.2
  have hinput : Measurable input :=
    measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp measurable_snd))
  have hgrad : Measurable grad := measurable_vectorMeasureGradient μ β t ht
  change Measurable (fun p => ‖(grad ∘ input) p‖ ^ 2 / (n : ℝ))
  exact ((hgrad.comp hinput).norm.pow_const 2).div_const _

private theorem measurable_enteringSelf (D : Trial) (z : Level) :
    Measurable (fun p : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D z p.1 p.2) := by
  simp only [enteringSelf_eq_norm_sq]
  exact measurable_normalized_gradient_norm D.profile.val D.β (oldTime D) (oldTimeBound D) z

private theorem condExp_overlap {Ω : Type} {H G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (P : ProbabilityMeasure Ω)
    (b y : Ω → Configuration n) (K : Ω → Measure (Configuration n))
    (hb : Measurable[G] b) (hc : @CompatibleContinuation Ω (Configuration n) m _ P H G y K) :
    P.toMeasure[(fun ω => overlap n (b ω) (y ω)) | G] =ᵐ[P.toMeasure]
      fun ω => ∫ a, overlap n (b ω) a ∂(K ω) := by
  classical

  let coeff (a : Configuration n) (ω : Ω) := overlap n (b ω) a
  let hit (a : Configuration n) (ω : Ω) := if y ω = a then (1 : ℝ) else 0
  have hy : Measurable[m] y := hc.2.2.1
  have hcoeff (a : Configuration n) : StronglyMeasurable[G] (coeff a) :=
    ((measurable_of_finite (fun v : Configuration n => overlap n v a)).comp hb).stronglyMeasurable
  have hhit (a : Configuration n) : Measurable[m] (hit a) :=
    Measurable.ite (hy (measurableSet_singleton a)) measurable_const measurable_const
  have hcoeffBound (a : Configuration n) (ω : Ω) : ‖coeff a ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact overlap_abs_le_one hn (b ω) a
  have hhitBound (a : Configuration n) (ω : Ω) : ‖hit a ω‖ ≤ 1 := by
    dsimp only [hit]
    split_ifs <;> simp
  have hatom (a : Configuration n) :
      P.toMeasure[hit a | G] =ᵐ[P.toMeasure] fun ω => (K ω).real {a} := by
    simpa only [hit, Set.mem_singleton_iff] using
      (hc.2.2.2.2.2 {a} (measurableSet_singleton a)).2
  have hsum := FourPapersCommon.condExp_bounded_random_linear (m₀ := m) (P := P.toMeasure)
    G hc.2.1 coeff hit hcoeff hhit 1 zero_le_one hcoeffBound hhitBound
  have hexpand : (fun ω => overlap n (b ω) (y ω)) =ᵐ[P.toMeasure]
      (fun ω => ∑ a, coeff a ω * hit a ω) :=
    ae_of_all _ fun ω => by simp [coeff, hit, mul_ite]
  refine (condExp_congr_ae hexpand).trans (hsum.trans ?_)
  filter_upwards [ae_all_iff.2 hatom] with ω hω
  have : IsProbabilityMeasure (K ω) := hc.2.2.2.2.1 ω
  have hintegrable : Integrable (fun a => overlap n (b ω) a) (K ω) := Integrable.of_finite
  rw [integral_fintype hintegrable]
  simp only [coeff, hω, smul_eq_mul, mul_comm]

section

attribute [local irreducible] enteringSelf receivingSpinKernel

public theorem receiveProjectionEstimatesRetainedThermalReceiver_of_deps :
    RetainedStemContinuationStatement → RowKernelStatement →
      ReceivingRuleUnusedSideStatement → ReceivingRuleEarlierRevealPreservesLawStatement →
      ReceiveProjectionEstimatesRetainedThermalReceiverStatement := by
  intro _ _ _ _ D _ Ω m P F z d _ g x₀ x b y hg hx₀ _ hb hc
  let Q : @Measure Ω m := P.toMeasure
  let O : Ω → ℝ := fun ω => overlap D.N (b ω) (y ω)
  let S : Ω → ℝ := fun ω => enteringSelf D z (g ω) (x₀ ω)
  change Integrable (O - S) Q ∧ (∀ᵐ ω ∂Q, |O ω - S ω| ≤ 2) ∧
    Q[O - S | F.kept] =ᵐ[Q] fun ω => receivingOneChildMean D d (g ω) (x ω) (b ω) - S ω
  have hkept : F.kept ≤ m := hc.2.1
  have hy : Measurable[m] y := hc.2.2.1
  have hS_entering : Measurable[F.entering] S :=
    (measurable_enteringSelf D z).comp (hg.prodMk hx₀)
  have hS : Measurable[F.kept] S := hS_entering.mono hc.1 le_rfl
  have hO : Measurable[m] O :=
    (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
      overlap D.N p.1 p.2)).comp ((hb.mono hkept le_rfl).prodMk hy)
  have hO_bound (ω : Ω) : |O ω| ≤ 1 := overlap_abs_le_one D.positiveSize (b ω) (y ω)
  have hS_bound (ω : Ω) : |S ω| ≤ 1 := enteringSelf_abs_le_one D z (g ω) (x₀ ω)
  have hO_int : Integrable O Q := FourPapersCommon.bounded_real_integrable O hO 1
    (fun ω => by simpa only [Real.norm_eq_abs] using hO_bound ω)
  have hS_int : Integrable S Q :=
    FourPapersCommon.bounded_real_integrable S (hS.mono hkept le_rfl) 1
      (fun ω => by simpa only [Real.norm_eq_abs] using hS_bound ω)
  have hmean : Q[O | F.kept] =ᵐ[Q] fun ω => receivingOneChildMean D d (g ω) (x ω) (b ω) :=
    condExp_overlap (m := m) (H := F.entering) (G := F.kept) D.positiveSize P b y
      (fun ω => receivingSpinKernel D d (g ω) (x ω)) hb hc
  refine ⟨hO_int.sub hS_int, ae_of_all _ (fun ω => ?_), ?_⟩
  · calc
      _ ≤ |O ω| + |S ω| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hO_bound ω) (hS_bound ω)
      _ = 2 := by norm_num
  · have hself : Q[S | F.kept] = S :=
      condExp_of_stronglyMeasurable hkept hS.stronglyMeasurable hS_int
    have hself_ae : Q[S | F.kept] =ᵐ[Q] S := ae_of_all Q (congrFun hself)
    exact (condExp_sub hO_int hS_int F.kept).trans (hmean.sub hself_ae)

end

end SKUpper
