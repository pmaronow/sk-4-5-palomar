module
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.EarlierDirectionCovariance
public import SKUpper.Statements.II.SupportedPairWindows
public import SKUpper.Statements.II.TwoChildResidual
public import SKUpper.Statements.II.MomentForkEntranceReceipt

noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon Set
open scoped BigOperators ENNReal
namespace SKUpper
open scoped Classical

private theorem physical_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem integral_abs_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hb x))

private def endpoint (D : Trial) (r : Level) : Kernel (VectorState D.N) (Configuration D.N) :=
  cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) r

private instance (D : Trial) (r : Level) : IsMarkovKernel (endpoint D r) := by
  unfold endpoint
  infer_instance

private def lateMean (D : Trial) (r : Level) (x : MomentBranch D) (i : Fin D.N) : ℝ :=
  ∫ σ, Paper.spinSign (σ i) ∂endpoint D r x.1

private def lateResidual (D : Trial) (r : Level) (x : MomentBranch D) (i : Fin D.N) : ℝ :=
  Paper.spinSign (x.2 i) - lateMean D r x i

private def lateCov (D : Trial) (r : Level) (x : MomentBranch D) (i j : Fin D.N) : ℝ :=
  ∫ σ, lateResidual D r (x.1, σ) i * lateResidual D r (x.1, σ) j ∂endpoint D r x.1

private theorem measurable_lateMean (D : Trial) (r : Level) (i : Fin D.N) :
    Measurable (fun x => lateMean D r x i) :=
  ((measurable_of_finite (fun σ : Configuration D.N => Paper.spinSign (σ i))).stronglyMeasurable
    |>.integral_kernel (κ := endpoint D r) |>.measurable).comp measurable_fst

private theorem measurable_lateResidual (D : Trial) (r : Level) (i : Fin D.N) :
    Measurable (fun x => lateResidual D r x i) :=
  ((measurable_of_finite (fun σ : Configuration D.N => Paper.spinSign (σ i))).comp
    measurable_snd).sub (measurable_lateMean D r i)

private theorem measurable_lateCov (D : Trial) (r : Level) (i j : Fin D.N) :
    Measurable (fun x => lateCov D r x i j) :=
  ((((measurable_lateResidual D r i).mul (measurable_lateResidual D r j)).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := endpoint D r)).measurable).comp measurable_fst

private theorem abs_lateMean (D : Trial) (r : Level) (x : MomentBranch D) (i : Fin D.N) :
    |lateMean D r x i| ≤ 1 :=
  integral_abs_bound fun σ => (Paper.abs_spinSign (σ i)).le

private theorem abs_lateResidual (D : Trial) (r : Level) (x : MomentBranch D) (i : Fin D.N) :
    |lateResidual D r x i| ≤ 2 :=
  (abs_sub _ _).trans (by rw [Paper.abs_spinSign]; linarith [abs_lateMean D r x i])

private theorem abs_lateCov (D : Trial) (r : Level) (x : MomentBranch D) (i j : Fin D.N) :
    |lateCov D r x i j| ≤ 4 := by
  apply integral_abs_bound
  intro σ
  rw [abs_mul]
  exact (mul_le_mul (abs_lateResidual D r (x.1, σ) i) (abs_lateResidual D r (x.1, σ) j)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem measurable_physicalBranchRecord (D : Trial) (r : Level) :
    Measurable (physicalBranchRecord D r) :=
  (measurable_fst.fst.prodMk ((measurable_vectorMeasureJointState D.profile.val
    D.β (oldTime D) (oldTimeBound D) (r : ℝ).toNNReal).snd.comp measurable_fst)).prodMk
      measurable_snd

private theorem lateMean_physical (D : Trial) (hρ : 0 < D.ρ) (r : Level) :
    ∀ᵐ z ∂physicalLaw D, ∀ i, lateMean D r (physicalBranchRecord D r z) i =
      spinMean D r z.1 i := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hk := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) r
  have hm := ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment
    (n := D.N) D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht r i
  filter_upwards [hk, hm] with z hz hmean i
  simp only [lateMean, endpoint, physicalBranchRecord]
  rw [← hz]
  exact hmean i

private theorem lateCov_formula (D : Trial) (r : Level) (x : MomentBranch D) (i j : Fin D.N) :
    lateCov D r x i j =
      (∫ σ, Paper.spinSign (σ i) * Paper.spinSign (σ j) ∂endpoint D r x.1) -
        lateMean D r x i * lateMean D r x j := by
  let b := lateMean D r x
  let s := fun (k : Fin D.N) (σ : Configuration D.N) => Paper.spinSign (σ k)
  have hi (f : Configuration D.N → ℝ) : Integrable f (endpoint D r x.1) :=
    Integrable.of_finite
  change (∫ σ, (s i σ - b i) * (s j σ - b j) ∂endpoint D r x.1) = _
  simp only [sub_mul, mul_sub]
  rw [integral_sub (hi _) (hi _), integral_sub (hi _) (hi _), integral_sub (hi _) (hi _),
    integral_mul_const, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  have hb (k : Fin D.N) : (∫ σ, s k σ ∂endpoint D r x.1) = b k := rfl
  rw [hb i, hb j]
  change _ = _ - b i * b j
  ring

private theorem lateCov_physical (D : Trial) (hρ : 0 < D.ρ) (r : Level) :
    ∀ᵐ z ∂physicalLaw D, ∀ i j, lateCov D r (physicalBranchRecord D r z) i j =
      spinCovariance D r z.1 i j := by
  filter_upwards [lateMean_physical D hρ r] with z hz i j
  rw [lateCov_formula, hz i, hz j, integral_fintype Integrable.of_finite]
  unfold spinCovariance restartSpinWeight endpoint physicalBranchRecord
  simp only [smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun σ _ => mul_comm _ _)

private theorem observedPast_mono (D : Trial) : Monotone (observedPast D) := by
  intro a b hab
  refine sup_le_sup le_rfl (iSup_le fun i => ?_)
  exact le_iSup_of_le ⟨i.val, i.property.trans hab⟩ le_rfl

private theorem observedPast_le (D : Trial) (q : Level) :
    observedPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) := by
  apply sup_le measurable_fst.fst.comap_le
  exact iSup_le fun i => ((measurable_vectorMeasureJointState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (i.val : ℝ).toNNReal).snd.comp measurable_fst).comap_le

private theorem observed_le_augmented (D : Trial) (q : Level) :
    observedPast D q ≤ augmentedPast (physicalLaw D) (observedPast D) q := by
  unfold augmentedPast
  split
  · exact le_sup_left
  · exact le_iInf fun r => (observedPast_mono D r.property.le).trans le_sup_left

private theorem augmented_le_completion (D : Trial) (q : Level) :
    augmentedPast (physicalLaw D) (observedPast D) q ≤
      NullMeasurableSpace.instMeasurableSpace (μ := physicalLaw D) := by
  have hu (a : Level) : observedPast D a ⊔
      MeasurableSpace.generateFrom {S | physicalLaw D S = 0} ≤
      NullMeasurableSpace.instMeasurableSpace (μ := physicalLaw D) :=
    sup_le ((observedPast_le D a).trans fun _ h => h.nullMeasurableSet)
      (MeasurableSpace.generateFrom_le fun _ h => NullMeasurableSet.of_null h)
  unfold augmentedPast
  split_ifs with hq
  · exact hu q
  · exact iInf_le_of_le ⟨1, lt_of_le_of_ne q.property.2 hq⟩ (hu 1)

private theorem measurable_entrance (D : Trial) (q : Level) :
    Measurable[observedPast D q] (fun z => (physicalBranchRecord D q z).1) := by
  refine (Measurable.of_comap_le le_sup_left).prodMk (Measurable.of_comap_le ?_)
  apply le_trans _ le_sup_right
  exact le_iSup (fun r : {r : Level // r ≤ q} =>
    MeasurableSpace.comap (fun z : Sample D => (physicalBranchRecord D r.val z).1.2)
      inferInstance) ⟨q, le_rfl⟩

private theorem measurable_branchKernel_in_past (D : Trial) (q r : Level) :
    Measurable[augmentedPast (physicalLaw D) (observedPast D) q]
      (fun z => momentBranchKernel D q r z) := by
  unfold momentBranchKernel
  simp only [Kernel.comap_apply]
  exact (Kernel.measurable _).comp ((measurable_entrance D q).mono
    (observed_le_augmented D q) le_rfl)

private theorem kernel_condExp_of_events {Ω B : Type*} {m₀ m : MeasurableSpace Ω}
    [MeasurableSpace B] (μ : @Measure Ω m₀) [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (K : @Kernel Ω B m inferInstance) [IsMarkovKernel K] {Y : Ω → B}
    (hY : Measurable[m₀] Y)
    (hevent : ∀ (A : Set B), MeasurableSet A →
      (fun z => (K z).real A) =ᵐ[μ] μ[(fun z => A.indicator (fun _ => (1 : ℝ)) (Y z)) | m])
    {f : B → ℝ} (hf : Measurable f) {L : ℝ} (hL : ∀ x, |f x| ≤ L) :
    (fun z => ∫ x, f x ∂K z) =ᵐ[μ] μ[(fun z => f (Y z)) | m] := by
  let K₀ : @Kernel Ω B m₀ inferInstance := K.comap id (measurable_id'' hm)
  let : MeasurableSpace Ω := m₀
  have hF : Integrable (fun z => f (Y z)) μ :=
    integrable_of_abs_le (hf.comp hY) fun z => hL (Y z)
  have hg := hf.stronglyMeasurable.integral_kernel (κ := K)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hF (fun s _ _ => ?_) (fun s hs _ => ?_)
    hg.aestronglyMeasurable
  · exact (integrable_of_abs_le (hg.measurable.mono hm le_rfl)
      (fun _ => integral_abs_bound hL)).integrableOn
  · have hlaw : K₀ ∘ₘ (μ.restrict s) = (μ.restrict s).map Y := by
      ext A hA
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [Measure.bind_apply hA K₀.aemeasurable, Measure.map_apply hY hA,
        ← integral_toReal (K₀.measurable_coe hA).aemeasurable
          (.of_forall fun z => measure_lt_top (K₀ z) A)]
      have hInd : (fun z => A.indicator (fun _ => (1 : ℝ)) (Y z)) =
          (Y ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
        funext z
        rfl
      have hIndInt : Integrable ((Y ⁻¹' A).indicator (fun _ => (1 : ℝ))) μ :=
        (integrable_const _).indicator (hY hA)
      change (∫ z in s, (K z).real A ∂μ) = _
      rw [setIntegral_congr_ae (hm s hs) ((hevent A hA).mono fun _ h _ => h),
        hInd, setIntegral_condExp hm hIndInt hs, integral_indicator_const 1 (hY hA),
        smul_eq_mul, mul_one, Measure.real]
    have hInt : Integrable f (K₀ ∘ₘ (μ.restrict s)) := integrable_of_abs_le hf hL
    calc
      _ = ∫ x, f x ∂(K₀ ∘ₘ (μ.restrict s)) := by
        rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
        rw [Kernel.integral_comp hInt, Kernel.const_apply]
        rfl
      _ = _ := by
        rw [hlaw, integral_map hY.aemeasurable hf.aestronglyMeasurable]

private theorem branch_covariance_projection (D : Trial) (q r : Level) (hqr : q ≤ r)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hreceipt : MomentForkEntranceReceiptStatement)
    (i j : Fin D.N) :
    (fun z => ∫ x, lateCov D r x i j ∂momentBranchKernel D q r z) =ᵐ[physicalLaw D]
      physicalProjection D q (fun z => spinCovariance D r z.1 i j) := by
  let μ := physicalLaw D
  let F := augmentedPast μ (observedPast D) q
  let μc := μ.completion
  let K : @Kernel (Sample D) (MomentBranch D) F inferInstance :=
    ⟨fun z => momentBranchKernel D q r z, measurable_branchKernel_in_past D q r⟩
  obtain ⟨hk, hrec⟩ := hreceipt D hN hρ q r hqr
  let : IsMarkovKernel (momentBranchKernel D q r) := hk
  let hK : IsMarkovKernel K := ⟨fun z => inferInstanceAs
    (IsProbabilityMeasure (momentBranchKernel D q r z))⟩
  let : IsProbabilityMeasure μ := physical_probability D
  let hμc : IsProbabilityMeasure μc := ⟨show μ univ = 1 from measure_univ⟩
  let mc := NullMeasurableSpace.instMeasurableSpace (μ := μ)
  have hY : @Measurable (Sample D) (MomentBranch D) mc inferInstance
      (physicalBranchRecord D r) :=
    fun _ hs => (measurable_physicalBranchRecord D r hs).nullMeasurableSet
  have he := @kernel_condExp_of_events (Sample D) (MomentBranch D) mc F inferInstance
    μc hμc (augmented_le_completion D q) K hK (physicalBranchRecord D r) hY
    (fun A hA => (hrec A hA).2) _ (measurable_lateCov D r i j) 4
    (fun x => abs_lateCov D r x i j)
  have he' : (fun z => lateCov D r (physicalBranchRecord D r z) i j) =ᵐ[μc]
      (fun z => spinCovariance D r z.1 i j) :=
    (lateCov_physical D hρ r).mono fun z hz => hz i j
  exact he.trans (condExp_congr_ae (m := F) he')

private theorem branch_residual_covariance (D : Trial) (q r : Level)
    [IsMarkovKernel (momentBranchKernel D q r)] (z : Sample D) (i j : Fin D.N) :
    (∫ x, lateResidual D r x i * lateResidual D r x j ∂momentBranchKernel D q r z) =
      ∫ x, lateCov D r x i j ∂momentBranchKernel D q r z := by
  let drift := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let advance := fun p : VectorState D.N × VectorWienerPath D.N =>
    (p.1.1, vectorNoiseRestartStatePath drift (Real.sqrt (fieldSpeed D.β D.ρ))
      q p ((r : ℝ) - q))
  let J := independentNoiseKernel (vectorWienerMeasure D.N) advance
  have ha : Measurable advance := measurable_fst.fst.prodMk
    ((measurable_uncurry_vectorNoiseRestartStatePath _ _ q).comp
      (measurable_const.prodMk measurable_id))
  let hJ : IsMarkovKernel J := isMarkovKernel_independentNoiseKernel _ _ ha
  have hleft : Integrable (fun x => lateResidual D r x i * lateResidual D r x j)
      (momentBranchKernel D q r z) :=
    integrable_of_abs_le ((measurable_lateResidual D r i).mul (measurable_lateResidual D r j))
      (B := 2 * 2) (fun x => by
        rw [abs_mul]
        exact mul_le_mul (abs_lateResidual D r x i) (abs_lateResidual D r x j)
          (abs_nonneg _) (by norm_num))
  have hright : Integrable (fun x => lateCov D r x i j) (momentBranchKernel D q r z) :=
    integrable_of_abs_le (measurable_lateCov D r i j) (fun x => abs_lateCov D r x i j)
  let w := (physicalBranchRecord D q z).1
  change (∫ x, lateResidual D r x i * lateResidual D r x j
        ∂(J ⊗ₖ Kernel.prodMkLeft _ (endpoint D r)) w) =
      ∫ x, lateCov D r x i j ∂(J ⊗ₖ Kernel.prodMkLeft _ (endpoint D r)) w
  change Integrable (fun x => lateResidual D r x i * lateResidual D r x j)
    ((J ⊗ₖ Kernel.prodMkLeft _ (endpoint D r)) w) at hleft
  change Integrable (fun x => lateCov D r x i j)
    ((J ⊗ₖ Kernel.prodMkLeft _ (endpoint D r)) w) at hright
  rw [ProbabilityTheory.integral_compProd hleft, ProbabilityTheory.integral_compProd hright]
  simp only [Kernel.prodMkLeft_apply, lateCov, integral_const, probReal_univ, one_smul]

private theorem earlier_covariance_projection (D : Trial) (q r : Level) (hqr : q < r)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hdir : EarlierDirectionCovarianceStatement) :
    ∀ᵐ z ∂physicalLaw D,
      (((D.N : ℝ) / elapsedClock D q r) • (1 : Matrix (Fin D.N) (Fin D.N) ℝ) -
        Matrix.of (fun i j => physicalProjection D q (fun x => spinCovariance D r x.1 i j) z)).PosSemidef := by
  let μ := physicalLaw D
  let F := augmentedPast μ (observedPast D) q
  let P := μ.completion
  have hP : IsProbabilityMeasure P := ⟨(physical_probability D).measure_univ⟩
  have hcompat : @MomentCompatibleExterior _ _ D q P id F F := by
    refine ⟨MeasurableSpace.comap_id.symm, le_rfl, augmented_le_completion D q, ?_⟩
    intro S hS
    exact Filter.EventuallyEq.rfl
  have h := (hdir D hN hρ q r hqr).2 P id F F (MeasurePreserving.id P) hcompat
  exact h.1.mono fun _ hz => hz.2

private def pairing {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

private theorem measurable_pairing {α : Type*} [MeasurableSpace α] {n : ℕ}
    {u v : α → Fin n → ℝ} (hu : ∀ i, Measurable (fun x => u x i))
    (hv : ∀ i, Measurable (fun x => v x i)) :
    Measurable (fun x => pairing (u x) (v x)) :=
  Finset.measurable_sum _ fun i _ => (hu i).mul (hv i)

private theorem abs_pairing_le {n : ℕ} (u v : Fin n → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hu : ∀ i, |u i| ≤ A) (hv : ∀ i, |v i| ≤ B) :
    |pairing u v| ≤ n * (A * B) := by
  unfold pairing
  calc
    _ ≤ ∑ i : Fin n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A * B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) hA
    _ = _ := by simp

private theorem pairing_square_expand {n : ℕ} (u v : Fin n → ℝ) :
    pairing u v ^ 2 = ∑ i, ∑ j, (u i * u j) * (v i * v j) := by
  simp only [pairing, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem integral_pairing_sq {B : Type*} [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] {n : ℕ} (u v : B → Fin n → ℝ)
    (hu : ∀ i, Measurable (fun x => u x i)) (hv : ∀ i, Measurable (fun x => v x i))
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hbu : ∀ x i, |u x i| ≤ A) (hbv : ∀ x i, |v x i| ≤ E) :
    (∫ p : B × B, pairing (u p.1) (v p.2) ^ 2 ∂ν.prod ν) =
      ∑ i, ∑ j, (∫ x, u x i * u x j ∂ν) * (∫ x, v x i * v x j ∂ν) := by
  have hint (i j : Fin n) : Integrable
      (fun (p : B × B) => (u p.1 i * u p.1 j) * (v p.2 i * v p.2 j)) (ν.prod ν) := by
    apply integrable_of_abs_le (((hu i).mul (hu j)).comp measurable_fst |>.mul
      (((hv i).mul (hv j)).comp measurable_snd)) (B := (A * A) * (E * E))
    intro p
    change |(u p.1 i * u p.1 j) * (v p.2 i * v p.2 j)| ≤ (A * A) * (E * E)
    simp only [abs_mul]
    gcongr
    · exact hbu p.1 i
    · exact hbu p.1 j
    · exact hbv p.2 i
    · exact hbv p.2 j
  simp_rw [pairing_square_expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  exact Finset.sum_congr rfl fun j _ =>
    integral_prod_mul (fun x => u x i * u x j) (fun x => v x i * v x j)

private theorem integral_pairing_sq_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {n : ℕ} {u v : α → Fin n → ℝ}
    (hu : ∀ i, Measurable (fun x => u x i)) (hv : ∀ i, Measurable (fun x => v x i))
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hbu : ∀ x i, |u x i| ≤ A) (hbv : ∀ x i, |v x i| ≤ B) :
    Integrable (fun x => pairing (u x) (v x) ^ 2) μ := by
  apply integrable_of_abs_le ((measurable_pairing hu hv).pow_const 2) (B := (n * (A * B)) ^ 2)
  intro x
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_pairing_le _ _ hA (hbu x) (hbv x)) _

private def branchError (D : Trial) (r : Level) (p : MomentBranch D × MomentBranch D) : ℝ :=
  pairing (fun i => Paper.spinSign (p.1.2 i)) (fun i => Paper.spinSign (p.2.2 i)) -
    pairing (lateMean D r p.1) (lateMean D r p.2)

private theorem measurable_branchError (D : Trial) (r : Level) :
    Measurable (branchError D r) := by
  have hs (i : Fin D.N) : Measurable (fun x : MomentBranch D => Paper.spinSign (x.2 i)) :=
    (measurable_of_finite (fun σ : Configuration D.N => Paper.spinSign (σ i))).comp
      measurable_snd
  exact (measurable_pairing (fun i => (hs i).comp measurable_fst)
    (fun i => (hs i).comp measurable_snd)).sub
      (measurable_pairing (fun i => (measurable_lateMean D r i).comp measurable_fst)
        (fun i => (measurable_lateMean D r i).comp measurable_snd))

private theorem abs_branchError (D : Trial) (r : Level) (p : MomentBranch D × MomentBranch D) :
    |branchError D r p| ≤ 2 * D.N := by
  unfold branchError
  have h₁ := abs_pairing_le (fun i : Fin D.N => Paper.spinSign (p.1.2 i))
    (fun i => Paper.spinSign (p.2.2 i)) zero_le_one
    (fun i => (Paper.abs_spinSign (p.1.2 i)).le) (fun i => (Paper.abs_spinSign (p.2.2 i)).le)
  have h₂ := abs_pairing_le _ _ zero_le_one (abs_lateMean D r p.1) (abs_lateMean D r p.2)
  exact (abs_sub _ _).trans (by linarith)

private def branchEnergy (D : Trial) (r : Level) (x : MomentBranch D) :=
  pairing (lateMean D r x) (lateMean D r x)

private theorem measurable_branchEnergy (D : Trial) (r : Level) : Measurable (branchEnergy D r) :=
  measurable_pairing (measurable_lateMean D r) (measurable_lateMean D r)

private theorem abs_branchEnergy (D : Trial) (r : Level) (x : MomentBranch D) :
    |branchEnergy D r x| ≤ D.N := by
  simpa only [branchEnergy, mul_one] using
    abs_pairing_le _ _ zero_le_one (abs_lateMean D r x) (abs_lateMean D r x)

private def branchTrace (D : Trial) (r : Level) (x : MomentBranch D) :=
  ∑ i, ∑ j, lateCov D r x i j ^ 2

private theorem measurable_branchTrace (D : Trial) (r : Level) : Measurable (branchTrace D r) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_lateCov D r i j).pow_const 2

private theorem abs_branchTrace (D : Trial) (r : Level) (x : MomentBranch D) :
    |branchTrace D r x| ≤ (D.N : ℝ) * ((D.N : ℝ) * 16) := by
  unfold branchTrace
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin D.N, ∑ _j : Fin D.N, (4 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (lateCov D r x i j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_lateCov D r x i j) 2
    _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]

open scoped Matrix in
private theorem quadratic_le_of_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (hA : (a • 1 - A).PosSemidef) (v : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * (v i * v j)) ≤ a * pairing v v := by
  have h := hA.dotProduct_mulVec_nonneg v
  have hv : star v = v := by funext i; simp
  rw [hv, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  have he : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, A i j * (v i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact sub_nonneg.mp (he ▸ h)

private theorem sq_integral_le_integral_sq {B : Type*} [MeasurableSpace B] {ν : Measure B}
    [IsProbabilityMeasure ν] {f : B → ℝ} (hf : Measurable f) {L : ℝ} (hL : ∀ x, |f x| ≤ L) :
    (∫ x, f x ∂ν)^2 ≤ ∫ x, f x ^ 2 ∂ν :=
  (Even.convexOn_pow (𝕜 := ℝ) (even_two : Even (2 : ℕ))).map_integral_le
    (continuous_id.pow 2).continuousOn isClosed_univ (.of_forall fun _ => mem_univ _)
    (integrable_of_abs_le hf hL)
    (integrable_of_abs_le (hf.pow_const 2) (B := L ^ 2) fun x => by
      change |f x ^ 2| ≤ L ^ 2
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL x) 2)

private theorem branchError_integral_prod_le (D : Trial) (r : Level)
    (ν : Measure (MomentBranch D)) [IsProbabilityMeasure ν] (T : ℝ)
    (A : Matrix (Fin D.N) (Fin D.N) ℝ)
    (hA : ∀ i j, (∫ x, lateResidual D r x i * lateResidual D r x j ∂ν) = A i j)
    (hC : ∀ i j, (∫ x, lateCov D r x i j ∂ν) = A i j)
    (hT : (T • 1 - A).PosSemidef) :
    (∫ x, branchError D r x ^ 2 ∂ν.prod ν) ≤
      3 * ∫ x, (branchTrace D r x + 2 * T * branchEnergy D r x) ∂ν := by
  let a := lateResidual D r
  let b := lateMean D r
  let F := fun p : MomentBranch D × MomentBranch D => pairing (a p.1) (a p.2) ^ 2
  let G := fun p : MomentBranch D × MomentBranch D => pairing (a p.1) (b p.2) ^ 2
  let H := fun p : MomentBranch D × MomentBranch D => pairing (b p.1) (a p.2) ^ 2
  have ha := measurable_lateResidual D r
  have hb := measurable_lateMean D r
  have hba := abs_lateResidual D r
  have hbb := abs_lateMean D r
  have iF : Integrable F (ν.prod ν) := integral_pairing_sq_integrable
    (fun i => (ha i).comp measurable_fst) (fun i => (ha i).comp measurable_snd)
    (by norm_num) (by norm_num) (fun p => hba p.1) (fun p => hba p.2)
  have iG : Integrable G (ν.prod ν) := integral_pairing_sq_integrable
    (fun i => (ha i).comp measurable_fst) (fun i => (hb i).comp measurable_snd)
    (by norm_num) zero_le_one (fun p => hba p.1) (fun p => hbb p.2)
  have iH : Integrable H (ν.prod ν) := integral_pairing_sq_integrable
    (fun i => (hb i).comp measurable_fst) (fun i => (ha i).comp measurable_snd)
    zero_le_one (by norm_num) (fun p => hbb p.1) (fun p => hba p.2)
  have iEnergy : Integrable (branchEnergy D r) ν :=
    integrable_of_abs_le (measurable_branchEnergy D r) (abs_branchEnergy D r)
  have iTrace : Integrable (branchTrace D r) ν :=
    integrable_of_abs_le (measurable_branchTrace D r) (abs_branchTrace D r)
  have hi (i j : Fin D.N) : Integrable (fun x => lateCov D r x i j ^ 2) ν :=
    integrable_of_abs_le ((measurable_lateCov D r i j).pow_const 2) (B := 4 ^ 2) fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_lateCov D r x i j) 2
  have hpure : (∫ x, F x ∂ν.prod ν) ≤ ∫ x, branchTrace D r x ∂ν := by
    unfold F branchTrace
    rw [integral_pairing_sq ν a a ha ha (by norm_num) (by norm_num) hba hba,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    apply Finset.sum_le_sum
    intro j _
    rw [hA i j, ← pow_two, ← hC i j]
    exact sq_integral_le_integral_sq (measurable_lateCov D r i j) (fun x => abs_lateCov D r x i j)
  have hmult (i j : Fin D.N) : Integrable (fun x => A i j * (b x i * b x j)) ν :=
    (integrable_of_abs_le ((hb i).mul (hb j)) (B := 1) fun x => by
      change |b x i * b x j| ≤ 1
      rw [abs_mul]
      exact (mul_le_mul (hbb x i) (hbb x j) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)).const_mul _
  have hmixed : (∫ x, G x ∂ν.prod ν) ≤ T * ∫ x, branchEnergy D r x ∂ν := by
    unfold G
    rw [integral_pairing_sq ν a b ha hb (by norm_num) zero_le_one hba hbb]
    calc
      _ = ∫ x, ∑ i, ∑ j, A i j * (b x i * b x j) ∂ν := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hmult i j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hmult i j)]
        exact Finset.sum_congr rfl fun j _ => by rw [hA i j, integral_const_mul]
      _ ≤ ∫ x, T * branchEnergy D r x ∂ν :=
        integral_mono (integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => hmult i j) (iEnergy.const_mul T)
          (fun x => quadratic_le_of_psd A T hT (b x))
      _ = _ := integral_const_mul _ _
  have hsymm : (∫ x, H x ∂ν.prod ν) = ∫ x, G x ∂ν.prod ν := by
    unfold H G
    rw [integral_pairing_sq ν b a hb ha zero_le_one (by norm_num) hbb hba,
      integral_pairing_sq ν a b ha hb (by norm_num) zero_le_one hba hbb]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hsplit (p) : branchError D r p =
      pairing (a p.1) (a p.2) + pairing (a p.1) (b p.2) + pairing (b p.1) (a p.2) := by
    simp only [branchError, pairing, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [a, b, lateResidual]; ring
  calc
    _ ≤ ∫ x, 3 * (F x + G x + H x) ∂ν.prod ν := by
      refine integral_mono (integrable_of_abs_le ((measurable_branchError D r).pow_const 2)
        (B := (2 * D.N : ℝ)^2) ?_) (((iF.add iG).add iH).const_mul 3) ?_
      · intro x
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_branchError D r x) 2
      · intro x
        change branchError D r x ^ 2 ≤ 3 * (F x + G x + H x)
        rw [hsplit]
        dsimp [F, G, H]
        nlinarith [sq_nonneg (pairing (a x.1) (a x.2) - pairing (a x.1) (b x.2)),
          sq_nonneg (pairing (a x.1) (a x.2) - pairing (b x.1) (a x.2)),
          sq_nonneg (pairing (a x.1) (b x.2) - pairing (b x.1) (a x.2))]
    _ = 3 * ((∫ x, F x ∂ν.prod ν) + (∫ x, G x ∂ν.prod ν) + (∫ x, H x ∂ν.prod ν)) := by
      rw [integral_const_mul]
      congr 1
      exact (integral_add' (iF.add iG) iH).trans
        (congrArg (· + ∫ x, H x ∂ν.prod ν) (integral_add iF iG))
    _ ≤ 3 * ((∫ x, branchTrace D r x ∂ν) + (2 * T) * ∫ x, branchEnergy D r x ∂ν) := by
      rw [hsymm]
      linarith
    _ = _ := by rw [integral_add iTrace (iEnergy.const_mul (2 * T)), integral_const_mul]

private theorem branchEnergy_physical (D : Trial) (hρ : 0 < D.ρ) (r : Level) :
    (fun z => branchEnergy D r (physicalBranchRecord D r z)) =ᵐ[physicalLaw D]
      (fun z => ‖spinMean D r z.1‖ ^ 2) := by
  filter_upwards [lateMean_physical D hρ r] with z hz
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [branchEnergy, pairing, pow_two, hz]

private theorem branchTrace_physical (D : Trial) (hρ : 0 < D.ρ) (r : Level) :
    (fun z => branchTrace D r (physicalBranchRecord D r z)) =ᵐ[physicalLaw D]
      (fun z => (spinCovariance D r z.1 * spinCovariance D r z.1).trace) := by
  filter_upwards [lateCov_physical D hρ r] with z hz
  have hs (i j : Fin D.N) : spinCovariance D r z.1 i j = spinCovariance D r z.1 j i := by
    unfold spinCovariance
    rw [mul_comm (spinMean D r z.1 i) (spinMean D r z.1 j)]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by rw [mul_comm (Paper.spinSign (σ i)) (Paper.spinSign (σ j))]
  simp only [branchTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, hz, pow_two]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← hs i j]

private theorem fork_residual_sq_le (D : Trial) (q r : Level) (hqr : q < r)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hdir : EarlierDirectionCovarianceStatement)
    (hmarg : MomentForkMarginalsStatement) (hreceipt : MomentForkEntranceReceiptStatement) :
    (∫ z, (branchError D r z.2 / (D.N : ℝ)) ^ 2 ∂momentForkLaw D q r) ≤
      3 * (meanCovarianceSquare D r + 2 * expectedSelfOverlap D r / elapsedClock D q r) := by
  let μ := physicalLaw D
  let K := momentBranchKernel D q r
  let P := momentForkLaw D q r
  let T : ℝ := (D.N : ℝ) / elapsedClock D q r
  let f := fun x => branchTrace D r x + 2 * T * branchEnergy D r x
  let : IsProbabilityMeasure μ := physical_probability D
  let : IsMarkovKernel K := (hreceipt D hN hρ q r hqr.le).1
  let : IsProbabilityMeasure P := (hmarg D hN hρ q r hqr.le).1
  have hmap : P.map (fun z => z.2.1) = μ.map (physicalBranchRecord D r) :=
    (hmarg D hN hρ q r hqr.le).2.2.1
  have hf : Measurable f := (measurable_branchTrace D r).add
    ((measurable_branchEnergy D r).const_mul (2 * T))
  have hbf (x) : |f x| ≤ (D.N : ℝ) * ((D.N : ℝ) * 16) + |2 * T| * D.N := by
    dsimp [f]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_branchTrace D r x) (by rw [abs_mul]; gcongr; exact abs_branchEnergy D r x))
  have hInt : Integrable (fun z => branchError D r z.2 ^ 2) (μ ⊗ₘ (K ×ₖ K)) :=
    integrable_of_abs_le (((measurable_branchError D r).comp measurable_snd).pow_const 2)
      (B := (2 * D.N : ℝ)^2) fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_branchError D r z.2) 2
  have hIntF : Integrable (fun z => f z.2.1) (μ ⊗ₘ (K ×ₖ K)) :=
    integrable_of_abs_le (hf.comp measurable_snd.fst) fun z => hbf z.2.1
  have hIntK : Integrable (fun z => ∫ x, f x ∂K z) μ :=
    integrable_of_abs_le (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
      fun z => integral_abs_bound (μ := K z) hbf
  have hF : (∫ z, ∫ x, f x ∂K z ∂μ) = ∫ z, f (physicalBranchRecord D r z) ∂μ := by
    have h := congrArg (fun ν => ∫ x, f x ∂ν) hmap
    rw [integral_map measurable_snd.fst.aemeasurable hf.aestronglyMeasurable,
      integral_map (measurable_physicalBranchRecord D r).aemeasurable hf.aestronglyMeasurable]
      at h
    change (∫ z, f z.2.1 ∂(μ ⊗ₘ (K ×ₖ K))) = _ at h
    rw [Measure.integral_compProd hIntF] at h
    simpa only [Kernel.prod_apply, integral_fun_fst, probReal_univ, one_smul] using h
  have hpsd := earlier_covariance_projection D q r hqr hN hρ hdir
  have hproj := ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
    branch_covariance_projection D q r hqr.le hN hρ hreceipt i j)
  have hpoint : ∀ᵐ z ∂μ, (∫ p, branchError D r p ^ 2 ∂(K ×ₖ K) z) ≤
      3 * ∫ x, f x ∂K z := by
    filter_upwards [hpsd, hproj] with z hz hC
    rw [Kernel.prod_apply]
    exact branchError_integral_prod_le D r (K z) T _
      (fun i j => (branch_residual_covariance D q r z i j).trans (hC i j)) hC hz
  have hbound : (∫ z, branchError D r z.2 ^ 2 ∂P) ≤
      3 * ∫ z, f (physicalBranchRecord D r z) ∂μ := by
    change (∫ z, branchError D r z.2 ^ 2 ∂(μ ⊗ₘ (K ×ₖ K))) ≤ _
    rw [Measure.integral_compProd hInt, ← hF, ← integral_const_mul]
    exact integral_mono_ae hInt.integral_compProd (hIntK.const_mul 3) hpoint
  have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hclock := (hdir D hN hρ q r hqr).1
  have hmean := integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) r
  change (∫ z, ‖spinMean D r z.1‖ ^ 2 / (D.N : ℝ) ∂μ) = expectedSelfOverlap D r at hmean
  rw [integral_div] at hmean
  have iTrace : Integrable (fun z => branchTrace D r (physicalBranchRecord D r z)) μ :=
    integrable_of_abs_le ((measurable_branchTrace D r).comp (measurable_physicalBranchRecord D r))
      (fun z => abs_branchTrace D r (physicalBranchRecord D r z))
  have iEnergy : Integrable (fun z => branchEnergy D r (physicalBranchRecord D r z)) μ :=
    integrable_of_abs_le ((measurable_branchEnergy D r).comp (measurable_physicalBranchRecord D r))
      (fun z => abs_branchEnergy D r (physicalBranchRecord D r z))
  have hphysical : (∫ z, f (physicalBranchRecord D r z) ∂μ) =
      (∫ z, (spinCovariance D r z.1 * spinCovariance D r z.1).trace ∂μ) +
        2 * T * (expectedSelfOverlap D r * (D.N : ℝ)) := by
    change (∫ z, branchTrace D r (physicalBranchRecord D r z) +
      (2 * T) * branchEnergy D r (physicalBranchRecord D r z) ∂μ) = _
    rw [integral_add iTrace (iEnergy.const_mul (2 * T)), integral_const_mul,
      integral_congr_ae (branchTrace_physical D hρ r),
      integral_congr_ae (branchEnergy_physical D hρ r), (div_eq_iff hn.ne').mp hmean]
  simp_rw [div_pow, integral_div]
  calc
    _ ≤ (3 * ∫ z, f (physicalBranchRecord D r z) ∂μ) / (D.N : ℝ)^2 :=
      div_le_div_of_nonneg_right hbound (sq_nonneg _)
    _ = _ := by
      rw [hphysical]
      unfold meanCovarianceSquare
      dsimp [T, μ]
      field_simp [hn.ne', hclock.ne']

private theorem comparison_delta_nonneg {D : Trial} {K Δ : ℝ}
    (hcmp : MomentComparison D K Δ) : 0 ≤ Δ :=
  (inv_nonneg.mpr (Nat.cast_nonneg D.N)).trans hcmp.2.1

private theorem clockMass_pos (D : Trial) (hρ : 0 < D.ρ) :
    0 < clockMass D.N D.β D.ρ := by
  have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  unfold clockMass fieldSpeed
  exact mul_pos hn (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)

private theorem exists_support_between (D : Trial) (a b : Level) (hab : a ≤ b)
    (h : cdf D a < cdf D b) :
    ∃ r ∈ freeSupport D, a < r ∧ r ≤ b := by
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  by_contra! hnone
  have hnull : freeMeasure D (Ioc a b) = 0 :=
    measure_mono_null (fun r hr hs => not_lt_of_ge hr.2 (hnone r hs hr.1))
      (Measure.measure_compl_support (μ := freeMeasure D))
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hcdf (r : Level) : (freeMeasure D).real (Iic r) = cdf D r - D.s :=
    parisiFreeMeasure_real_cdf D.profile.val D.s r hs D.profile.property r.property
  have he : (freeMeasure D).real (Iic b) = (freeMeasure D).real (Iic a) := by
    rw [← Iic_union_Ioc_eq_Iic hab, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    simp [Measure.real, hnull]
  rw [hcdf, hcdf] at he
  linarith

private theorem choose_late_level (D : Trial) (q : Level) {K Δ x : ℝ}
    (hK : 1 ≤ K) (hcmp : MomentComparison D K Δ) (hx : 0 < x) (hu : 4 * K ^ 2 * x ≤ 1)
    (hsmall : (q : ℝ) + Δ ≤ x / (4 * K)) :
    ∃ r ∈ freeSupport D, q < r ∧ (r : ℝ) ≤ 4 * K ^ 2 * x ∧ x / (4 * K) ≤ cdf D r ∧
      clockMass D.N D.β D.ρ * (x / 2 * (x / (4 * K)) ^ 2) ≤ elapsedClock D q r := by
  have hk : 0 < K := by linarith
  have hk4 : 0 < 4 * K := by positivity
  have hΔ := comparison_delta_nonneg hcmp
  have hΔ' : Δ ≤ x / (4 * K) := by linarith [q.property.1]
  have hmid : x / (4 * K) ≤ x / 2 := by
    apply (div_le_iff₀ hk4).mpr
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hK)]
  have hq : (q : ℝ) ≤ x / 2 := by linarith
  have hxU : x ≤ 4 * K ^ 2 * x := by
    have hk' : 1 ≤ K ^ 2 := one_le_pow₀ hK
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hk')]
  let a : Level := ⟨x, hx.le, hxU.trans hu⟩
  let b : Level := ⟨4 * K ^ 2 * x, by positivity, hu⟩
  let w : Level := ⟨x / 2, by positivity, by linarith [hxU.trans hu]⟩
  have hKΔ : Δ * (4 * K) ≤ x := (le_div_iff₀ hk4).mp hΔ'
  have ha : cdf D a ≤ K * x + x / 4 := by
    have h := (hcmp.2.2 a).1
    change cdf D a ≤ K * (x + Δ) at h
    linarith
  have lower (u : Level) : (u : ℝ) / K ≤ cdf D u + Δ :=
    (div_le_iff₀ hk).2 (by simpa only [mul_comm] using (hcmp.2.2 u).2)
  have hb' : (b : ℝ) / K = 4 * K * x := by
    change 4 * K ^ 2 * x / K = 4 * K * x
    field_simp [hk.ne']
  have hb := lower b
  rw [hb'] at hb
  have hkx : x ≤ K * x := le_mul_of_one_le_left hx.le hK
  have hab : cdf D a < cdf D b := by linarith
  have hw' : (w : ℝ) / K = 2 * (x / (4 * K)) := by
    change x / 2 / K = 2 * (x / (4 * K))
    field_simp [hk.ne']
    ring
  have hw := lower w
  rw [hw'] at hw
  have hc : x / (4 * K) ≤ cdf D w := by linarith
  obtain ⟨r, hrs, har, hrb⟩ := exists_support_between D a b hxU hab
  have hr : x < (r : ℝ) := har
  have hqr : q < r := by change (q : ℝ) < (r : ℝ); linarith
  have hwr : (w : ℝ) ≤ (r : ℝ) := by change x / 2 ≤ (r : ℝ); linarith
  have hmono : Monotone (fun u : ℝ => cdf D u ^ 2) := fun u v huv =>
    pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ _) (Paper.parisiCDF_monotone _ huv) 2
  refine ⟨r, hrs, hqr, hrb, hc.trans (Paper.parisiCDF_monotone _ hwr), ?_⟩
  have hsmallIntegral : x / 2 * (x / (4 * K)) ^ 2 ≤
      ∫ u in (w : ℝ)..x, cdf D u ^ 2 := by
    have hwx : (w : ℝ) ≤ x := by change x / 2 ≤ x; linarith
    have h := intervalIntegral.integral_mono_on (μ := volume) hwx intervalIntegrable_const
      hmono.intervalIntegrable (f := fun _ => (x / (4 * K)) ^ 2) (g := fun u => cdf D u ^ 2)
      (fun u hu => pow_le_pow_left₀ (by positivity) (hc.trans (Paper.parisiCDF_monotone _ hu.1)) 2)
    rwa [intervalIntegral.integral_const, smul_eq_mul, show x - (w : ℝ) = x / 2 by
      change x - x / 2 = x / 2; ring] at h
  have hbigIntegral := intervalIntegral.integral_mono_interval (μ := volume)
    (c := (q : ℝ)) (d := (r : ℝ)) (a := (w : ℝ)) (b := x) (f := fun u => cdf D u ^ 2)
    hq (by change x / 2 ≤ x; linarith) hr.le (.of_forall fun u => sq_nonneg _) hmono.intervalIntegrable
  exact mul_le_mul_of_nonneg_left (hsmallIntegral.trans hbigIntegral)
    (clockMass_pos D hcmp.1.2.2.1).le

private theorem real_preimage_of_map_eq {α B : Type*} [MeasurableSpace α] [MeasurableSpace B]
    {μ : Measure α} {ν : Measure B} {f : α → B} (hf : Measurable f) (hmap : μ.map f = ν)
    {s : Set B} (hs : MeasurableSet s) : μ.real (f ⁻¹' s) = ν.real s := by
  rw [← hmap]
  simp only [Measure.real, Measure.map_apply hf hs]

private theorem real_abs_tail_le_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ)
    {b : ℝ} (hb : 0 < b) :
    μ.real {x | b < |f x|} ≤ (∫ x, f x ^ 2 ∂μ) / b ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  rw [mul_comm]
  have hsub : {x | b < |f x|} ⊆ {x | b ^ 2 ≤ f x ^ 2} := by
    intro x hx
    change b ^ 2 ≤ f x ^ 2
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ hb.le (le_of_lt hx) _
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => sq_nonneg (f x)) hf (b ^ 2))

private theorem branchPairing_le (D : Trial) (r : Level) (u v : MomentBranch D)
    {b : ℝ} (hb : 0 ≤ b) (hu : branchEnergy D r u / (D.N : ℝ) ≤ b)
    (hv : branchEnergy D r v / (D.N : ℝ) ≤ b) :
    |pairing (lateMean D r u) (lateMean D r v) / (D.N : ℝ)| ≤ b := by
  have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (lateMean D r u) (lateMean D r v)
  rw [abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  apply abs_le_of_sq_le_sq _ (mul_nonneg hb hn.le)
  calc
    pairing (lateMean D r u) (lateMean D r v) ^ 2 ≤
        branchEnergy D r u * branchEnergy D r v := by
      simpa only [pairing, branchEnergy, pow_two] using hcs
    _ ≤ (b * (D.N : ℝ)) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul ((div_le_iff₀ hn).mp hu) ((div_le_iff₀ hn).mp hv)
        (by unfold branchEnergy pairing; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (mul_nonneg hb hn.le)

private theorem selfOverlap_nonneg (D : Trial) (q : Level) (z : Sample D) :
    0 ≤ selfOverlap D q z :=
  (vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z).1

private theorem momentTail_le_of_windows (D : Trial) (q r : Level) (y G H : ℝ) (hy : 0 < y)
    (hqr : q ≤ r) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hmarg : MomentForkMarginalsStatement) (hreceipt : MomentForkEntranceReceiptStatement)
    (hMean : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ y / 4)
    (hq : (physicalLaw D).real {z | y / 4 < selfOverlap D q z} ≤ G)
    (hr : (physicalLaw D).real {z | y / 4 < selfOverlap D r z} ≤ G)
    (hError : (momentForkLaw D q r).real
      {z | y / 2 < |branchError D r z.2 / (D.N : ℝ)|} ≤ H) (test : MomentTest) :
    momentTail D q test y ≤ H + 3 * G := by
  let : IsProbabilityMeasure (physicalLaw D) := physical_probability D
  let P := momentForkLaw D q r
  obtain ⟨hP, he, hl, hr'⟩ := hmarg D hN hρ q r hqr
  let : IsProbabilityMeasure P := hP
  let : IsMarkovKernel (momentBranchKernel D q r) := (hreceipt D hN hρ q r hqr).1
  let E := {z : Sample D × (MomentBranch D × MomentBranch D) |
    y / 2 < |branchError D r z.2 / (D.N : ℝ)|}
  let W := {x : MomentBranch D | y / 4 < branchEnergy D r x / (D.N : ℝ)}
  let L := (fun z : Sample D × (MomentBranch D × MomentBranch D) => z.2.1) ⁻¹' W
  let R := (fun z : Sample D × (MomentBranch D × MomentBranch D) => z.2.2) ⁻¹' W
  let S : Set (Sample D × (MomentBranch D × MomentBranch D)) :=
    Prod.fst ⁻¹' {z : Sample D | y / 4 < selfOverlap D q z}
  have hW : MeasurableSet W := measurableSet_lt measurable_const
    ((measurable_branchEnergy D r).div_const _)
  have hMapW : ((physicalLaw D).map (physicalBranchRecord D r)).real W ≤ G := by
    rw [← real_preimage_of_map_eq (measurable_physicalBranchRecord D r) rfl hW]
    refine (measureReal_congr ?_).trans_le hr
    filter_upwards [branchEnergy_physical D hρ r] with z hz
    change (y / 4 < branchEnergy D r (physicalBranchRecord D r z) / (D.N : ℝ)) =
      (y / 4 < selfOverlap D r z)
    rw [hz]
    rfl
  have hL : P.real L ≤ G :=
    (real_preimage_of_map_eq measurable_snd.fst hl hW).trans_le hMapW
  have hR : P.real R ≤ G :=
    (real_preimage_of_map_eq measurable_snd.snd hr' hW).trans_le hMapW
  have hStem : P.map Prod.fst = physicalLaw D :=
    Measure.fst_compProd (physicalLaw D) (momentBranchKernel D q r ×ₖ momentBranchKernel D q r)
  have hMeasSelf : Measurable (selfOverlap D q) :=
    measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hS : P.real S ≤ G := (real_preimage_of_map_eq measurable_fst hStem
    (measurableSet_lt measurable_const hMeasSelf)).trans_le hq
  have hUnion : P.real (E ∪ (L ∪ (R ∪ S))) ≤ H + 3 * G := by
    linarith [measureReal_union_le (μ := P) E (L ∪ (R ∪ S)),
      measureReal_union_le (μ := P) L (R ∪ S), measureReal_union_le (μ := P) R S]
  have hreplica (center : Sample D → ℝ) (hm : Measurable center)
      (hc : ∀ z, selfOverlap D q z ≤ y / 4 → 0 ≤ center z ∧ center z ≤ y / 4) :
      (replicaLaw D q).real {z | y < |overlap D.N z.2.1 z.2.2 - center z.1|} ≤ H + 3 * G := by
    let A := {z : Sample D × (Configuration D.N × Configuration D.N) |
      y < |overlap D.N z.2.1 z.2.2 - center z.1|}
    let f := fun z : Sample D × (MomentBranch D × MomentBranch D) =>
      (z.1, z.2.1.2, z.2.2.2)
    have hf : Measurable f :=
      measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)
    have ho := (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
      overlap D.N p.1 p.2)).comp
      (measurable_snd : Measurable (Prod.snd (α := Sample D)))
    have hA : MeasurableSet A := measurableSet_lt measurable_const (ho.sub (hm.comp measurable_fst)).abs
    rw [← show P.real (f ⁻¹' A) = (replicaLaw D q).real A from
      real_preimage_of_map_eq hf he hA]
    apply (measureReal_mono ?_).trans hUnion
    intro z hz
    by_contra hz'
    simp only [Set.mem_union, not_or] at hz'
    obtain ⟨hE, hL, hR, hS⟩ := hz'
    have hzE : |branchError D r z.2 / (D.N : ℝ)| ≤ y / 2 := le_of_not_gt hE
    have hzL : branchEnergy D r z.2.1 / (D.N : ℝ) ≤ y / 4 := le_of_not_gt hL
    have hzR : branchEnergy D r z.2.2 / (D.N : ℝ) ≤ y / 4 := le_of_not_gt hR
    have hzS : selfOverlap D q z.1 ≤ y / 4 := le_of_not_gt hS
    have hzB := branchPairing_le D r z.2.1 z.2.2 (by linarith) hzL hzR
    obtain ⟨hc0, hc1⟩ := hc z.1 hzS
    have hid : overlap D.N z.2.1.2 z.2.2.2 - center z.1 =
        branchError D r z.2 / (D.N : ℝ) +
          pairing (lateMean D r z.2.1) (lateMean D r z.2.2) / (D.N : ℝ) - center z.1 := by
      unfold overlap branchError pairing
      ring
    change y < |overlap D.N z.2.1.2 z.2.2.2 - center z.1| at hz
    rw [hid] at hz
    let err := branchError D r z.2 / (D.N : ℝ)
    let middle := pairing (lateMean D r z.2.1) (lateMean D r z.2.2) / (D.N : ℝ)
    change y < |err + middle - center z.1| at hz
    change |err| ≤ y / 2 at hzE
    change |middle| ≤ y / 4 at hzB
    have hb := abs_sub (err + middle) (center z.1)
    rw [abs_of_nonneg hc0] at hb
    linarith only [hz, hb, abs_add_le err middle, hzE, hzB, hc1]
  cases test with
  | overlap => exact hreplica (fun _ => expectedSelfOverlap D q) measurable_const fun _ _ => hMean
  | thermal => exact hreplica (selfOverlap D q) hMeasSelf fun z hz => ⟨selfOverlap_nonneg D q z, hz⟩
  | self =>
    change (physicalLaw D).real {z | y < |centeredSelf D q z|} ≤ _
    have hsub : {z | y < |centeredSelf D q z|} ⊆ {z | y / 4 < selfOverlap D q z} := by
      intro z hz
      change y < |selfOverlap D q z - expectedSelfOverlap D q| at hz
      have hb := abs_sub (selfOverlap D q z) (expectedSelfOverlap D q)
      rw [abs_of_nonneg (selfOverlap_nonneg D q z), abs_of_nonneg hMean.1] at hb
      change y / 4 < selfOverlap D q z
      linarith [hMean.2]
    exact (measureReal_mono hsub).trans (hq.trans (by
      linarith [measureReal_nonneg.trans hq, measureReal_nonneg.trans hError]))

private theorem high_tail (htrace : SupportTraceStatement) (hdir : EarlierDirectionCovarianceStatement)
    (hwindows : SupportedPairWindowsStatement) (hmarg : MomentForkMarginalsStatement)
    (hreceipt : MomentForkEntranceReceiptStatement) : HighTailStatement := by
  intro β K hβ hK
  obtain ⟨Cpair, Ctail, hCpair, hCtail, hpairs⟩ := hwindows β K hβ hK
  have hk : 0 < K := by linarith
  let A := max Cpair 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA : 0 < A := by linarith
  let e : ℝ := 1 / (64 * A * K ^ 2)
  have he : 0 < e := by dsimp [e]; positivity
  let a := e / (4 * K)
  have ha : 0 < a := by dsimp [a]; positivity
  let c := e / 2 * a ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let Cvar := 3 * (4 / a ^ 2 + (1 / 2) / c)
  have hCvar : 0 < Cvar := by dsimp [Cvar]; positivity
  refine ⟨(2 * K + 1) / a, 4 * Cvar + 768 * Ctail, by positivity, by positivity, ?_⟩
  intro D hDβ Δ hcmp j q hband hqs test y hy hscale hy2
  have htrial := hcmp.1
  have hN := htrial.1
  have hρ := htrial.2.2.1
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := clockMass_pos D hρ
  have hΔ := comparison_delta_nonneg hcmp
  have hv : 0 < bandValue D.s j := mul_pos (pow_pos (by norm_num) _) D.floorRange.1
  have hbandCDF : cdf D q ≤ 2 * bandValue D.s j := by
    rcases hband.2.2 with h | ⟨h, hq⟩
    · exact h.le
    · rw [hq]
      exact h.le
  have hq := (hcmp.2.2 q).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add hbandCDF (le_refl Δ)) hk.le)
  have hqΔ : (q : ℝ) + Δ ≤ (2 * K + 1) * (bandValue D.s j + Δ) := by
    nlinarith [mul_nonneg hΔ hk.le]
  have hsmall : (q : ℝ) + Δ ≤ a * y := by
    refine hqΔ.trans ?_
    calc
      _ = a * ((2 * K + 1) / a * (bandValue D.s j + Δ)) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale ha.le
  have hUeq : 4 * K ^ 2 * (e * y) = y / (16 * A) := by
    dsimp [e]
    field_simp [hA.ne', hk.ne']
    norm_num
  have hUy : 4 * K ^ 2 * (e * y) ≤ y / 16 := by
    rw [hUeq]
    exact div_le_div_of_nonneg_left hy.le (by norm_num) (by linarith)
  have haY : a * y = e * y / (4 * K) := by dsimp [a]; ring
  obtain ⟨r, hrs, hqr, hrU, hrCDF, hrClock⟩ := choose_late_level D q hK hcmp
    (mul_pos he hy) (hUy.trans (by linarith)) (hsmall.trans_eq haY)
  have hclock : M * c * y ^ 3 ≤ elapsedClock D q r := by
    convert hrClock using 1
    dsimp [c, a, M]
    ring
  have hclock0 : 0 < M * c * y ^ 3 := by positivity
  have hclockPos := hclock0.trans_le hclock
  have hcdf : a * y ≤ cdf D r := haY.trans_le hrCDF
  have htraceR := htrace D htrial r hrs
  have htraceQ := htrace D htrial q hqs
  have hrMean : expectedSelfOverlap D r ≤ y / 4 := by
    linarith [htraceR.2.2.1, hrU.trans hUy]
  have hqMean : expectedSelfOverlap D q ≤ y / 4 := by
    have hqr' : (q : ℝ) ≤ (r : ℝ) := hqr.le
    linarith [htraceQ.2.2.1, hqr'.trans (hrU.trans hUy)]
  have hΔU : Δ ≤ y / (16 * A) := by
    have hδ : Δ ≤ e * y / (4 * K) := by linarith [hsmall.trans_eq haY, q.property.1]
    have h1 : 1 ≤ 4 * K := by linarith
    have h2 : 1 ≤ 4 * K ^ 2 := by linarith [one_le_pow₀ (n := 2) hK]
    calc
      Δ ≤ e * y / (4 * K) := hδ
      _ ≤ e * y := div_le_self (mul_pos he hy).le h1
      _ ≤ 4 * K ^ 2 * (e * y) := le_mul_of_one_le_left (mul_pos he hy).le h2
      _ = _ := hUeq
  have hpairR : Cpair * ((r : ℝ) + Δ) ≤ y / 4 := by
    have hs : (r : ℝ) + Δ ≤ 2 * (y / (16 * A)) := by linarith [hrU.trans_eq hUeq]
    calc
      _ ≤ A * (2 * (y / (16 * A))) :=
        mul_le_mul (le_max_left _ _) hs (add_nonneg r.property.1 hΔ) hA.le
      _ = y / 8 := by
        field_simp [hA.ne']
        norm_num
      _ ≤ _ := by linarith
  have hpairQ : Cpair * ((q : ℝ) + Δ) ≤ y / 4 :=
    (mul_le_mul_of_nonneg_left (add_le_add (show (q : ℝ) ≤ (r : ℝ) from hqr.le) (le_refl Δ)) hCpair.le).trans hpairR
  have hqTail := hpairs D Δ hDβ hcmp q (y / 4) (by positivity) (by linarith) hpairQ
  have hrTail := hpairs D Δ hDβ hcmp r (y / 4) (by positivity) (by linarith) hpairR
  have hcov : meanCovarianceSquare D r ≤ (4 / a ^ 2) / (M * y ^ 2) := by
    refine htraceR.2.2.2.2.2.trans ?_
    have hden : 0 < M * (a * y) ^ 2 := by positivity
    calc
      _ ≤ 4 / (M * (a * y) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) hden
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_pos ha hy).le hcdf 2) hM.le)
      _ = _ := by field_simp [hM.ne', ha.ne', hy.ne']
  have hmixed : 2 * expectedSelfOverlap D r / elapsedClock D q r ≤ ((1 / 2) / c) / (M * y ^ 2) := by
    calc
      _ ≤ (y / 2) / elapsedClock D q r :=
        div_le_div_of_nonneg_right (by linarith) hclockPos.le
      _ ≤ (y / 2) / (M * c * y ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) hclock0 hclock
      _ = _ := by field_simp [hM.ne', hc.ne', hy.ne']
  let P := momentForkLaw D q r
  let : IsProbabilityMeasure P := (hmarg D hN hρ q r hqr.le).1
  have hV : (∫ z, (branchError D r z.2 / (D.N : ℝ))^2 ∂P) ≤ Cvar / (M * y ^ 2) := by
    calc
      _ ≤ 3 * (meanCovarianceSquare D r + 2 * expectedSelfOverlap D r / elapsedClock D q r) :=
        fork_residual_sq_le D q r hqr hN hρ hdir hmarg hreceipt
      _ ≤ 3 * ((4 / a ^ 2) / (M * y ^ 2) + ((1 / 2) / c) / (M * y ^ 2)) := by gcongr
      _ = _ := by dsimp [Cvar]; ring
  have hInt : Integrable (fun z => (branchError D r z.2 / (D.N : ℝ)) ^ 2) P := by
    have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
    apply integrable_of_abs_le (((measurable_branchError D r).comp measurable_snd).div_const
      (D.N : ℝ) |>.pow_const 2) (B := (2 : ℝ)^2)
    intro z
    change |(branchError D r z.2 / (D.N : ℝ)) ^ 2| ≤ (2 : ℝ)^2
    rw [abs_pow, abs_div, abs_of_pos hn]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn).mpr (abs_branchError D r z.2)) _
  have hError : P.real {z | y / 2 < |branchError D r z.2 / (D.N : ℝ)|} ≤
      4 * Cvar / (M * y ^ 4) := by
    calc
      _ ≤ (Cvar / (M * y ^ 2)) / (y / 2) ^ 2 :=
        (real_abs_tail_le_sq hInt (by positivity : 0 < y / 2)).trans
          (div_le_div_of_nonneg_right hV (sq_nonneg _))
      _ = _ := by
        field_simp [hM.ne', hy.ne']
        ring
  calc
    _ ≤ 4 * Cvar / (M * y ^ 4) + 3 * (Ctail / (M * (y / 4) ^ 4)) :=
      momentTail_le_of_windows D q r y _ _ hy hqr.le hN hρ hmarg hreceipt
        ⟨htraceQ.2.1, hqMean⟩ hqTail hrTail hError test
    _ = _ := by
      change _ = (4 * Cvar + 768 * Ctail) / (M * y ^ 4)
      field_simp [hM.ne', hy.ne']
      ring

public theorem W.K_5_5a_tail_91fa851576dd.main :
    SKUpper.SupportTraceStatement → SKUpper.EarlierDirectionCovarianceStatement →
    SKUpper.SupportedPairWindowsStatement → SKUpper.MomentForkMarginalsStatement →
    SKUpper.MomentForkEntranceReceiptStatement → SKUpper.HighTailWithEntranceOfDepsStatement := by
  intro htrace hdir hwindows hmarg hreceipt _ _ _ _ _
  exact high_tail htrace hdir hwindows hmarg hreceipt

end SKUpper
