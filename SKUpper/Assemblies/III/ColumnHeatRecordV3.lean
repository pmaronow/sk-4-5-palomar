module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.PhysicalColumnKernels
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.ActiveRowSiteTransfer
import QuantitativePaper.VectorMeasureSitePermutationPotential
import SKUpper.Marked.Potential

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped BigOperators Topology ENNReal

namespace SKUpper.ColumnHeat

private def permuteConfiguration {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Configuration n ≃ᵐ Configuration n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => Bool) π.symm

private def permuteDisorder {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Couplings n ≃ᵐ Couplings n :=
  MeasurableEquiv.piCongrLeft (fun _ : Edge n => ℝ) (siteEdgePermutation π).symm

private abbrev permuteField {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : Fin n → ℝ := x ∘ π

private theorem permutePi_apply {ι α : Type*} [MeasurableSpace α]
    (π : Equiv.Perm ι) (x : ι → α) (i : ι) :
    MeasurableEquiv.piCongrLeft (fun _ : ι => α) π.symm x i = x (π i) := by
  simpa only [Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply π.symm (β := fun _ => α) x (π i))

private theorem permuteConfiguration_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (σ : Configuration n) (i : Fin n) :
    permuteConfiguration π σ i = σ (π i) :=
  permutePi_apply π σ i

private theorem permuteDisorder_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (g : Couplings n) (e : Edge n) :
    permuteDisorder π g e = g (siteEdgeMap π e) :=
  permutePi_apply (siteEdgePermutation π) g e

private theorem permuteBrownian_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (w : VectorBrownianSample n) (i : Fin n) :
    siteBrownianPermutation π w i = w (π i) :=
  permutePi_apply π w i

private theorem measurePreserving_permuteDisorder {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (permuteDisorder π) (couplingLaw n) (couplingLaw n) :=
  measurePreserving_piCongrLeft (fun _ : Edge n => gaussianReal 0 1)
    (siteEdgePermutation π).symm

private theorem rowEnergy_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (g : Couplings n) (x : Fin n → ℝ) (σ : Configuration n) :
    rowEnergy S (permuteDisorder π g) (permuteField π x) (permuteConfiguration π σ) =
      rowEnergy R g x σ := by
  unfold rowEnergy
  simp only [permuteDisorder_apply, permuteConfiguration_apply, Function.comp_apply, hvar, hshift]
  congr 1
  · exact Equiv.sum_comp π (fun i => x i * Paper.spinSign (σ i))
  · calc
      _ = ∑ e : Edge n, (Real.sqrt (R.bondVar (siteEdgeMap π e)) * g (siteEdgeMap π e) +
          R.bondShift (siteEdgeMap π e)) *
            Paper.spinSign (σ (siteEdgeMap π e).val.1) *
            Paper.spinSign (σ (siteEdgeMap π e).val.2) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [mul_assoc, mul_assoc,
          siteEdgeMap_product π e (fun i => Paper.spinSign (σ i))]
      _ = _ := Equiv.sum_comp (siteEdgePermutation π) (fun e =>
        (Real.sqrt (R.bondVar e) * g e + R.bondShift e) *
          Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))

private theorem edgeField_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hclock : ∀ i q, S.clock i q = R.clock (π i) q)
    (a b : Level) (x : Fin n → ℝ) (w : VectorBrownianSample n) :
    edgeField S a (permuteField π x) (siteBrownianPermutation π w) b =
      permuteField π (edgeField R a x w b) := by
  funext i
  simp only [edgeField, Function.comp_apply, hclock, permuteBrownian_apply]

private theorem gridPotential_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hμ : S.μ = R.μ)
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (hclock : ∀ i q, S.clock i q = R.clock (π i) q)
    (g : Couplings n) (a : Level) (k j : ℕ) (x : Fin n → ℝ) :
    gridPotential S (permuteDisorder π g) a k j (permuteField π x) =
      gridPotential R g a k j x := by
  induction j generalizing x with
  | zero =>
    simp only [gridPotential]
    congr 1
    rw [← (permuteConfiguration π).toEquiv.sum_comp
      (fun σ => Real.exp (rowEnergy S (permuteDisorder π g) (permuteField π x) σ))]
    simp only [MeasurableEquiv.coe_toEquiv,
      rowEnergy_permute π hvar hshift]
  | succ j ih =>
    have transport (F : VectorBrownianSample n → ℝ) :
        (∫ w, F w ∂vectorBrownianMeasure n) =
          ∫ w, F (siteBrownianPermutation π w) ∂vectorBrownianMeasure n :=
      ((measurePreserving_siteBrownianPermutation π).integral_comp' F).symm
    simp only [gridPotential, hμ]
    split_ifs
    · rw [transport]
      simp only [edgeField_permute π hclock, ih]
    · congr 2
      rw [transport]
      simp only [edgeField_permute π hclock, ih]

private theorem rowPotential_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hμ : S.μ = R.μ)
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (hclock : ∀ i q, S.clock i q = R.clock (π i) q)
    (g : Couplings n) (a : Level) (x : Fin n → ℝ) :
    rowPotential S (permuteDisorder π g) a (permuteField π x) =
      rowPotential R g a x := by
  unfold rowPotential
  simp only [gridPotential_permute π hμ hvar hshift hclock]

private theorem map_weight {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {e : A ≃ᵐ B} (he : MeasurePreserving e μ ν)
    (f : B → ℝ≥0∞) :
    (μ.withDensity (fun a => f (e a))).map e = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs),
    ← lintegral_indicator hs]
  calc
    _ = ∫⁻ x, s.indicator f (e x) ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : e x ∈ s <;> simp [hx]
    _ = _ := (he.lintegral_map_equiv (s.indicator f)).symm

private theorem permutePartition {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (g : Couplings n) (x : Fin n → ℝ) :
    (∑ σ, Real.exp (rowEnergy S (permuteDisorder π g) (permuteField π x) σ)) =
      ∑ σ, Real.exp (rowEnergy R g x σ) := by
  rw [← (permuteConfiguration π).toEquiv.sum_comp
    (fun σ => Real.exp (rowEnergy S (permuteDisorder π g) (permuteField π x) σ))]
  simp only [MeasurableEquiv.coe_toEquiv, rowEnergy_permute π hvar hshift]

private theorem rowGibbs_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (g : Couplings n) (x : Fin n → ℝ) :
    (rowGibbs R g x).map (permuteConfiguration π) =
      rowGibbs S (permuteDisorder π g) (permuteField π x) := by
  let e := permuteConfiguration π
  have he : MeasurePreserving e Measure.count Measure.count := by
    refine ⟨e.measurable, le_antisymm (e.injective.map_count_le e.measurable) ?_⟩
    have hinv : (Measure.count.map e.symm).map e = Measure.count := by
      simpa only [MeasurableEquiv.symm_symm] using
        (MeasurableEquiv.map_symm_map (μ := Measure.count) e.symm)
    calc
      _ = (Measure.count.map e.symm).map e := hinv.symm
      _ ≤ _ := Measure.map_mono (e.symm.injective.map_count_le e.symm.measurable) e.measurable
  unfold rowGibbs
  refine (congrArg (Measure.map e) ?_).trans (map_weight he _)
  congr 1
  funext σ
  rw [rowEnergy_permute π hvar hshift, permutePartition π hvar hshift]

private theorem freshEdge_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hμ : S.μ = R.μ) (hs : S.s = R.s)
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (hclock : ∀ i q, S.clock i q = R.clock (π i) q)
    (g : Couplings n) (a b : Level) (x : Fin n → ℝ) :
    (freshEdge R g a b x).map (siteBrownianPermutation π) =
      freshEdge S (permuteDisorder π g) a b (permuteField π x) := by
  unfold freshEdge
  refine (congrArg (Measure.map (siteBrownianPermutation π)) ?_).trans
    (map_weight (measurePreserving_siteBrownianPermutation π) _)
  simp only [hμ, hs, edgeField_permute π hclock,
    rowPotential_permute π hμ hvar hshift hclock]

private theorem rowRoot_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hμ : S.μ = R.μ) (hs : S.s = R.s)
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (hclock : ∀ i q, S.clock i q = R.clock (π i) q) :
    (rowRoot R).map (permuteDisorder π) = rowRoot S := by
  have hpot (g : Couplings n) : rowPotential S (permuteDisorder π g) 0 0 =
      rowPotential R g 0 0 :=
    rowPotential_permute π hμ hvar hshift hclock g 0 0
  have hnorm : rootNormalizer S = rootNormalizer R := by
    unfold rootNormalizer
    rw [← (measurePreserving_permuteDisorder π).integral_comp'
      (fun g => Real.exp (S.s * rowPotential S g 0 0))]
    simp only [hpot, hs]
  unfold rowRoot
  refine (congrArg (Measure.map (permuteDisorder π)) ?_).trans
    (map_weight (measurePreserving_permuteDisorder π) _)
  simp only [hpot, hs, hnorm]

open FiniteTerminalGenealogy

private def permuteRecords {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) →
      Records (VectorBrownianSample n) (Configuration n) T ≃ᵐ
      Records (VectorBrownianSample n) (Configuration n) T
  | _, .leaf => permuteConfiguration π
  | _, .advance T => (siteBrownianPermutation π).prodCongr (permuteRecords π T)
  | _, .fork T U => (permuteRecords π T).prodCongr (permuteRecords π U)

private abbrev continuationKernel {n d : ℕ} (R : CascadeRow n) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) :=
  rowRecordKernel R q (rowScheduleKernel R q) T

private theorem continuationKernel_sfinite {n d : ℕ} (R : CascadeRow n) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) : IsSFiniteKernel (continuationKernel R q T) :=
  rowRecordKernel_sfinite R q _ (fun _ => inferInstance) T

private theorem continuationKernel_apply {n d : ℕ} (R : CascadeRow n) (q : ℕ → Level)
    (hc : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy d) (z : RowEntrance n) :
    continuationKernel R q T z = treeContinuation R z.1 q T z.2 :=
  rowRecordKernel_eq_treeContinuation_of_sfinite R q _
    (fun _ => inferInstance) (rowScheduleKernel_apply R q hc (Marked.measurable_rowPotential R hc)) T z

private theorem measurableRecord {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsSFiniteKernel P] :
    Measurable (fun a => (P a).map (Prod.mk a)) := by
  have he (a : X) : (Kernel.id ×ₖ P) a = (P a).map (Prod.mk a) := by
    ext s hs
    rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
  rw [← funext he]
  exact (Kernel.id ×ₖ P).measurable

private theorem prodCongr_coe {A B C E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] (f : A ≃ᵐ C) (g : B ≃ᵐ E) :
    ⇑(f.prodCongr g) = Prod.map f g := rfl

private theorem map_bind_record {A B C E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) (F : Kernel A B) (G : Kernel C E) [IsSFiniteKernel F] [IsSFiniteKernel G]
    (f : A → C) (g : B → E) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a, (F a).map g = G (f a)) :
    (μ.bind (fun a => (F a).map (Prod.mk a))).map (Prod.map f g) =
      (μ.map f).bind (fun c => (G c).map (Prod.mk c)) := by
  have hfg := hf.prodMap hg
  ext s hs
  have hm : Measurable (fun c => ((G c).map (Prod.mk c)) s) :=
    (Measure.measurable_coe hs).comp (measurableRecord G)
  rw [Measure.map_apply hfg hs, Measure.bind_apply (hfg hs) (measurableRecord F).aemeasurable,
    Measure.bind_apply hs (measurableRecord G).aemeasurable, lintegral_map hm hf]
  apply lintegral_congr
  intro a
  rw [Measure.map_apply measurable_prodMk_left (hfg hs),
    Measure.map_apply measurable_prodMk_left hs, ← h a,
    Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

private theorem treeContinuation_permute {n d : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hμ : S.μ = R.μ) (hs : S.s = R.s)
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (hclock : ∀ i q, S.clock i q = R.clock (π i) q)
    (hcR : ∀ i, Measurable (R.clock i))
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (g : Couplings n) (x : Fin n → ℝ) :
    (treeContinuation R g q T x).map (permuteRecords π T) =
      treeContinuation S (permuteDisorder π g) q T (permuteField π x) := by
  have hcS (i) : Measurable (S.clock i) := by
    rw [funext (hclock i)]
    exact hcR (π i)
  induction T generalizing x with
  | leaf => exact rowGibbs_permute π hvar hshift g x
  | fork T U ihT ihU =>
    let := continuationKernel_sfinite R q T
    let := continuationKernel_sfinite R q U
    have : SFinite (treeContinuation R g q T x) :=
      continuationKernel_apply R q hcR T (g,x) ▸ inferInstance
    have : SFinite (treeContinuation R g q U x) :=
      continuationKernel_apply R q hcR U (g,x) ▸ inferInstance
    simp only [treeContinuation, permuteRecords, prodCongr_coe]
    rw [← Measure.map_prod_map _ _ (permuteRecords π T).measurable
      (permuteRecords π U).measurable, ihT, ihU]
  | @advance d T ih =>
    let a := q (d + 1)
    let b := q d
    let x' := permuteField π x
    let g' := permuteDisorder π g
    let F := (continuationKernel R q T).comap
      (fun w => (g, edgeField R a x w b))
      (measurable_const.prodMk ((measurable_edgeField_fixed R a b).comp
        (measurable_const.prodMk measurable_id)))
    let G := (continuationKernel S q T).comap
      (fun w => (g', edgeField S a x' w b))
      (measurable_const.prodMk ((measurable_edgeField_fixed S a b).comp
        (measurable_const.prodMk measurable_id)))
    let := continuationKernel_sfinite R q T
    let := continuationKernel_sfinite S q T
    have : IsSFiniteKernel F := Kernel.IsSFiniteKernel.comap _ _
    have : IsSFiniteKernel G := Kernel.IsSFiniteKernel.comap _ _
    have hF (w) : F w = treeContinuation R g q T (edgeField R a x w b) :=
      continuationKernel_apply R q hcR _ _
    have hG (w) : G w = treeContinuation S g' q T (edgeField S a x' w b) :=
      continuationKernel_apply S q hcS _ _
    have hh (w : VectorBrownianSample n) :
        (F w).map (permuteRecords π T) = G (siteBrownianPermutation π w) := by
      rw [hF, hG, edgeField_permute π hclock, ih]
    rw [treeContinuation, treeContinuation, permuteRecords, prodCongr_coe]
    change ((freshEdge R g a b x).bind
      (fun w => (treeContinuation R g q T (edgeField R a x w b)).map (Prod.mk w))).map
        (Prod.map (siteBrownianPermutation π) (permuteRecords π T)) =
      (freshEdge S g' a b x').bind
        (fun w => (treeContinuation S g' q T (edgeField S a x' w b)).map (Prod.mk w))
    simp_rw [← hF, ← hG]
    rw [map_bind_record _ F G _ _ (siteBrownianPermutation π).measurable
      (permuteRecords π T).measurable hh, freshEdge_permute π hμ hs hvar hshift hclock]

private theorem rawLaw_permute {n d : ℕ} (π : Equiv.Perm (Fin n)) {R S : CascadeRow n}
    (hμ : S.μ = R.μ) (hs : S.s = R.s)
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap π e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap π e))
    (hclock : ∀ i q, S.clock i q = R.clock (π i) q)
    (hcR : ∀ i, Measurable (R.clock i))
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    (rawLaw R q T).map ((permuteDisorder π).prodCongr (permuteRecords π T)) = rawLaw S q T := by
  have hcS (i) : Measurable (S.clock i) := by
    rw [funext (hclock i)]
    exact hcR (π i)
  let F := rowRootRecordKernel R q (rowScheduleKernel R q) T
  let G := rowRootRecordKernel S q (rowScheduleKernel S q) T
  let := continuationKernel_sfinite R q T
  let := continuationKernel_sfinite S q T
  have : IsSFiniteKernel F := Kernel.IsSFiniteKernel.comap _ _
  have : IsSFiniteKernel G := Kernel.IsSFiniteKernel.comap _ _
  have hF (g) : F g = treeContinuation R g q T 0 :=
    continuationKernel_apply R q hcR _ _
  have hG (g) : G g = treeContinuation S g q T 0 :=
    continuationKernel_apply S q hcS _ _
  have hh (g : Couplings n) : (F g).map (permuteRecords π T) = G (permuteDisorder π g) := by
    rw [hF, hG]
    exact treeContinuation_permute π hμ hs hvar hshift hclock hcR q T g 0
  simp only [rawLaw, prodCongr_coe]
  simp_rw [← hF, ← hG]
  rw [map_bind_record _ F G _ _ (permuteDisorder π).measurable
    (permuteRecords π T).measurable hh, rowRoot_permute π hμ hs hvar hshift hclock]

private theorem clockAnchors_subset_unit (D : Trial) : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
  rintro _ (⟨q, _, rfl⟩ | h)
  · exact q.property
  · simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl <;> norm_num

private theorem anchorMean_measurable (D : Trial) (hρ : 0 < D.ρ) : Measurable (anchorMean D) := by
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite (measurableSet_singleton _) measurable_const
      (hmono.measurable.comp continuous_projIcc.measurable))

private theorem extendedMean_measurable (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (extendedMean D) := by
  classical
  let A := clockAnchors D
  let l (q : Level) := sSup (A ∩ Iic (q : ℝ))
  let r (q : Level) := sInf (A ∩ Ici (q : ℝ))
  have hclosed : IsClosed A :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hl : Monotone l := by
    intro q p hqp
    exact csSup_le_csSup ⟨1, fun _ h => (clockAnchors_subset_unit D h.1).2⟩
      ⟨0, by simp [A, clockAnchors, q.property.1]⟩
      (fun z h => ⟨h.1, h.2.trans hqp⟩)
  have hr : Monotone r := by
    intro q p hqp
    exact csInf_le_csInf ⟨0, fun _ h => (clockAnchors_subset_unit D h.1).1⟩
      ⟨1, by simp [A, clockAnchors, p.property.2]⟩
      (fun z h => ⟨h.1, (show (q : ℝ) ≤ (p : ℝ) from hqp).trans h.2⟩)
  let f := anchorMean D
  have hf : Measurable f := anchorMean_measurable D hρ
  have hv : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  change Measurable (fun q : Level => if (q : ℝ) ∈ A then f q
    else f (l q) + ((q : ℝ) - l q) / (r q - l q) * (f (r q) - f (l q)))
  exact Measurable.ite (hclosed.measurableSet.preimage hv) (hf.comp hv)
    ((hf.comp hl.measurable).add (((hv.sub hl.measurable).div (hr.measurable.sub hl.measurable)).mul
      ((hf.comp hr.measurable).sub (hf.comp hl.measurable))))

private theorem columnRow_measurable (D : Trial) (hρ : 0 < D.ρ) (θ : Fin D.N → ℝ)
    (i : Fin (D.N + 1)) : Measurable ((columnRow D θ).clock i) := by
  have hmap : Measurable (varianceMap D) :=
    continuous_projIcc.measurable.comp (((measurable_const.mul measurable_subtype_coe).add
      (measurable_const.mul (extendedMean_measurable D hρ))).div_const _)
  simp only [columnRow]
  split_ifs
  · exact measurable_const.mul measurable_subtype_coe
  · exact measurable_const.mul (measurable_subtype_coe.comp hmap)

private def extendPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  σ.viaFintypeEmbedding Fin.castSuccEmb

private theorem extendPermutation_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermutation σ i.castSucc = (σ i).castSucc :=
  σ.viaFintypeEmbedding_apply_image Fin.castSuccEmb i

private theorem extendPermutation_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPermutation σ (Fin.last n) = Fin.last n := by
  apply σ.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  have hv : (i : ℕ) = n := congrArg Fin.val hi
  exact i.isLt.ne hv

private theorem extendPermutation_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    (extendPermutation σ i).val < n ↔ i.val < n := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [extendPermutation_last]
  · rw [extendPermutation_castSucc]
    exact ⟨fun _ => j.isLt, fun _ => (σ j).isLt⟩

private theorem columnRow_permuteVar (D : Trial) (θ : Fin D.N → ℝ)
    (σ : Equiv.Perm (Fin D.N)) (e : Edge (D.N + 1)) :
    (columnRow D (θ ∘ σ)).bondVar e =
      (columnRow D θ).bondVar (siteEdgeMap (extendPermutation σ) e) := by
  unfold columnRow
  by_cases h : e.val.2.val < D.N
  · have h' : e.val.1.val < D.N := (show e.val.1.val < e.val.2.val from e.property).trans h
    unfold siteEdgeMap orderedSiteEdge
    split_ifs <;> simp_all only [extendPermutation_lt]
  · have hlast : e.val.2 = Fin.last D.N := by
      apply Fin.ext
      have := e.val.2.isLt
      simp only [Fin.val_last]
      omega
    have hlt : extendPermutation σ e.val.1 < extendPermutation σ e.val.2 := by
      rw [hlast, extendPermutation_last]
      exact (extendPermutation_lt σ e.val.1).2 (by
        have he : e.val.1.val < e.val.2.val := e.property
        rwa [hlast, Fin.val_last] at he)
    simp only [siteEdgeMap, orderedSiteEdge, dite_eq_left hlt, ite_eq_right h, extendPermutation_lt]

private theorem columnRow_permuteShift (D : Trial) (θ : Fin D.N → ℝ)
    (σ : Equiv.Perm (Fin D.N)) (e : Edge (D.N + 1)) :
    (columnRow D (θ ∘ σ)).bondShift e =
      (columnRow D θ).bondShift (siteEdgeMap (extendPermutation σ) e) := by
  have hleft : e.val.1.val < D.N := by
    have := e.val.1.isLt
    have := e.val.2.isLt
    have he : e.val.1.val < e.val.2.val := e.property
    omega
  have hcast : (⟨e.val.1.val, hleft⟩ : Fin D.N).castSucc = e.val.1 := Fin.ext rfl
  by_cases h : e.val.2.val = D.N
  · have hlast : e.val.2 = Fin.last D.N := Fin.ext h
    have hlt : extendPermutation σ e.val.1 < extendPermutation σ e.val.2 := by
      rw [hlast, extendPermutation_last]
      exact (extendPermutation_lt σ e.val.1).2 hleft
    have hvalue : extendPermutation σ e.val.1 =
        (σ ⟨e.val.1.val, hleft⟩).castSucc := by
      rw [← extendPermutation_castSucc, hcast]
    simp only [columnRow, siteEdgeMap, orderedSiteEdge, dite_eq_left hlt]
    rw [dite_eq_left ⟨hleft, h⟩, dite_eq_left
      ⟨(extendPermutation_lt σ e.val.1).2 hleft, by rw [hlast, extendPermutation_last]; rfl⟩]
    change θ (σ ⟨e.val.1.val, hleft⟩) = θ _
    congr 1
    exact Fin.ext (congrArg Fin.val hvalue).symm
  · have hright : e.val.2.val < D.N := by have := e.val.2.isLt; omega
    have hne₁ : (extendPermutation σ e.val.1).val ≠ D.N :=
      ((extendPermutation_lt σ e.val.1).2 hleft).ne
    have hne₂ : (extendPermutation σ e.val.2).val ≠ D.N :=
      ((extendPermutation_lt σ e.val.2).2 hright).ne
    unfold columnRow siteEdgeMap orderedSiteEdge
    split_ifs <;> simp_all

def columnActive (D : Trial) (z : ColumnSample D) : ℝ :=
  let σ := FiniteTerminalGenealogy.spins protectedTree z.2
  columnProbeSpin D σ.1.1 * columnProbeSpin D σ.1.2

def columnProtected (D : Trial) (q : Level) (z : ColumnSample D) : ℝ :=
  let σ := FiniteTerminalGenealogy.spins protectedTree z.2
  centeredPairClip D q (columnOldSpins D σ.2.1) (columnOldSpins D σ.2.2)

def columnReadout (D : Trial) (p q : Level) (R : CascadeRow (D.N + 1)) : ℝ :=
  let P := rawLaw R (protectedSchedule p q) protectedTree
  let F := columnActive D
  let H := columnProtected D q
  (∫ z, F z * H z ∂P) - (∫ z, F z ∂P) * (∫ z, H z ∂P)

private theorem columnActive_permute (D : Trial) (σ : Equiv.Perm (Fin D.N))
    (z : ColumnSample D) :
    columnActive D (((permuteDisorder (extendPermutation σ)).prodCongr
      (permuteRecords (extendPermutation σ) protectedTree)) z) = columnActive D z := by
  let spins := FiniteTerminalGenealogy.spins protectedTree z.2
  change columnProbeSpin D (permuteConfiguration (extendPermutation σ) spins.1.1) *
    columnProbeSpin D (permuteConfiguration (extendPermutation σ) spins.1.2) = columnActive D z
  simp only [columnActive, columnProbeSpin, permuteConfiguration_apply,
    show (⟨D.N, Nat.lt_succ_self D.N⟩ : Fin (D.N + 1)) = Fin.last D.N from rfl,
    extendPermutation_last, spins]

private theorem columnProtected_permute (D : Trial) (q : Level) (σ : Equiv.Perm (Fin D.N))
    (z : ColumnSample D) :
    columnProtected D q (((permuteDisorder (extendPermutation σ)).prodCongr
      (permuteRecords (extendPermutation σ) protectedTree)) z) = columnProtected D q z := by
  let spins := FiniteTerminalGenealogy.spins protectedTree z.2
  change centeredPairClip D q
    (columnOldSpins D (permuteConfiguration (extendPermutation σ) spins.2.1))
    (columnOldSpins D (permuteConfiguration (extendPermutation σ) spins.2.2)) =
    centeredPairClip D q (columnOldSpins D spins.2.1) (columnOldSpins D spins.2.2)
  unfold centeredPairClip
  congr 3
  unfold overlap
  congr 1
  change (∑ i : Fin D.N, Paper.spinSign (permuteConfiguration (extendPermutation σ) spins.2.1 i.castSucc) *
    Paper.spinSign (permuteConfiguration (extendPermutation σ) spins.2.2 i.castSucc)) =
    ∑ i : Fin D.N, Paper.spinSign (spins.2.1 i.castSucc) * Paper.spinSign (spins.2.2 i.castSucc)
  simp only [permuteConfiguration_apply, extendPermutation_castSucc]
  exact Equiv.sum_comp σ (fun i => Paper.spinSign (spins.2.1 i.castSucc) *
    Paper.spinSign (spins.2.2 i.castSucc))

private theorem columnReadout_permute (D : Trial) (p q : Level)
    (σ : Equiv.Perm (Fin D.N)) {R S : CascadeRow (D.N + 1)}
    (hμ : S.μ = R.μ) (hs : S.s = R.s)
    (hvar : ∀ e, S.bondVar e = R.bondVar (siteEdgeMap (extendPermutation σ) e))
    (hshift : ∀ e, S.bondShift e = R.bondShift (siteEdgeMap (extendPermutation σ) e))
    (hclock : ∀ i r, S.clock i r = R.clock (extendPermutation σ i) r)
    (hcR : ∀ i, Measurable (R.clock i)) :
    columnReadout D p q R = columnReadout D p q S := by
  let π := extendPermutation σ
  let e := (permuteDisorder π).prodCongr (permuteRecords π protectedTree)
  have hp : MeasurePreserving e (rawLaw R (protectedSchedule p q) protectedTree)
      (rawLaw S (protectedSchedule p q) protectedTree) :=
    ⟨e.measurable, rawLaw_permute π hμ hs hvar hshift hclock hcR _ _⟩
  have hm (F : ColumnSample D → ℝ) (hF : ∀ z, F (e z) = F z) :
      (∫ z, F z ∂rawLaw R (protectedSchedule p q) protectedTree) =
      ∫ z, F z ∂rawLaw S (protectedSchedule p q) protectedTree := by
    simpa only [hF] using hp.integral_comp' F
  simp only [columnReadout]
  rw [hm (columnActive D) (columnActive_permute D σ),
    hm (columnProtected D q) (columnProtected_permute D q σ),
    hm (fun z => columnActive D z * columnProtected D q z)
      (fun z => congrArg₂ (· * ·) (columnActive_permute D σ z) (columnProtected_permute D q σ z))]

private theorem columnCovariance_permute (D : Trial) (hρ : 0 < D.ρ) (p q : Level)
    (σ : Equiv.Perm (Fin D.N)) (θ : Fin D.N → ℝ) :
    columnCovariance D p q (θ ∘ σ) = columnCovariance D p q θ := by
  symm
  change columnReadout D p q (columnRow D θ) = columnReadout D p q (columnRow D (θ ∘ σ))
  apply columnReadout_permute D p q σ (R := columnRow D θ) (S := columnRow D (θ ∘ σ)) rfl rfl
    (columnRow_permuteVar D θ σ) (columnRow_permuteShift D θ σ)
    _ (columnRow_measurable D hρ θ)
  intro i r
  simp only [columnRow, extendPermutation_lt]

private theorem columnDirection_covariance_eq (D : Trial) (hρ : 0 < D.ρ)
    (p q : Level) (i j : Fin D.N) :
    (fun t => columnCovariance D p q (columnDirection i t)) =
      (fun t => columnCovariance D p q (columnDirection j t)) := by
  classical
  let σ := Equiv.swap i j
  have hij : σ i = j := Equiv.swap_apply_left i j
  funext t
  have hd : columnDirection j t ∘ σ = columnDirection i t := by
    funext k
    simp only [columnDirection, Function.comp_apply, ← hij, σ.injective.eq_iff]
  rw [← hd, columnCovariance_permute D hρ p q σ]

private theorem sourceTestDomain_positiveTime (D : Trial) (K : Constants D.β)
    (trial : TrialClass) (h : sourceTestDomain D K trial) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases trial with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private theorem columnHeat_derivative_singleDirection
    (heat : PhysicalColumnFullSiteHeatStatement) (D : Trial) (K : Constants D.β)
    (trial : TrialClass) (domain : sourceTestDomain D K trial) (p q : Level)
    (hpq : orderedOriginals D p q) (i : Fin D.N) :
    derivWithin (fun x => columnHeatCovariance D p q (sourceParameter x)) (Icc 0 1) 0 =
      incidentVariance D / 2 * deriv (deriv (fun t => columnCovariance D p q (columnDirection i t))) 0 := by
  have h := heat D K trial domain.2.2 p q
    ⟨hpq.1.2, hpq.1.1⟩ ⟨hpq.2.1.2, hpq.2.1.1⟩ hpq.2.2
  change HasDerivWithinAt (fun x => columnHeatCovariance D p q (sourceParameter x)) _ _ _ at h
  rw [h.derivWithin (uniqueDiffOn_Icc_zero_one 0 (by norm_num))]
  simp_rw [columnDirection_covariance_eq D (sourceTestDomain_positiveTime D K trial domain) p q _ i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (D.N : ℝ) ≠ 0 := by exact_mod_cast D.positiveSize.ne'
  field_simp

private theorem scalarClock_unclipped (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    scalarSpeed D * (varianceMap D q : ℝ) =
      fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q := by
  have anchor_bounds (x : ℝ) : anchorMean D x ∈ Icc (0 : ℝ) 1 := by
    unfold anchorMean
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    exact QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) _
  have mean_bounds : extendedMean D q ∈ Icc (0 : ℝ) 1 := by
    classical
    let x : ℝ := q
    let l := sSup (clockAnchors D ∩ Iic x)
    let r := sInf (clockAnchors D ∩ Ici x)
    have hl : l ≤ x := csSup_le ⟨0, by simp [clockAnchors, x, q.property.1]⟩
      (fun _ h => h.2)
    have hr : x ≤ r := le_csInf ⟨1, by simp [clockAnchors, x, q.property.2]⟩
      (fun _ h => h.2)
    change (if x ∈ clockAnchors D then anchorMean D x
      else anchorMean D l + (x - l) / (r - l) * (anchorMean D r - anchorMean D l)) ∈ Icc (0 : ℝ) 1
    split_ifs
    · exact anchor_bounds _
    let t := (x - l) / (r - l)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      by_cases h : l = r
      · simp [t, h]
      have hden := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h)
      exact ⟨div_nonneg (sub_nonneg.mpr hl) hden.le,
        (div_le_one hden).2 (sub_le_sub_right hr l)⟩
    change anchorMean D l + t * (anchorMean D r - anchorMean D l) ∈ Icc (0 : ℝ) 1
    rw [show anchorMean D l + t * (anchorMean D r - anchorMean D l) =
      (1 - t) * anchorMean D l + t * anchorMean D r by ring]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (anchor_bounds l).1)
      (mul_nonneg ht.1 (anchor_bounds r).1), ?_⟩
    calc
      _ ≤ (1 - t) * 1 + t * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (anchor_bounds l).2 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (anchor_bounds r).2 ht.1)
      _ = 1 := by ring
  have hc : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hi : 0 ≤ incidentVariance D := by
    have hn : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
    unfold incidentVariance oldTime
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
      (sub_nonneg.mpr hn)) (Nat.cast_nonneg _)
  have hs : 0 < scalarSpeed D := add_pos_of_pos_of_nonneg hc hi
  have hm :
      (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) /
        scalarSpeed D ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (mul_nonneg hc.le q.property.1)
      (mul_nonneg hi mean_bounds.1)) hs.le, (div_le_one hs).2 ?_⟩
    simpa only [mul_one, scalarSpeed] using
      add_le_add (mul_le_mul_of_nonneg_left q.property.2 hc.le)
        (mul_le_mul_of_nonneg_left mean_bounds.2 hi)
  rw [varianceMap, coe_projIcc, max_eq_right (le_min zero_le_one hm.1), min_eq_right hm.2]
  exact mul_div_cancel₀ _ hs.ne'

def columnRestHeatRow (D : Trial) (ζ : Level) : CascadeRow (D.N + 1) :=
  { columnHeatRow D ζ with bondVar := fun e =>
      if e.val.2.val < D.N then D.β ^ 2 * oldTime D / (D.N : ℝ)
      else if e.val.1.val < D.N - 1 then (ζ : ℝ) * incidentVariance D / ((D.N - 1 : ℕ) : ℝ)
      else 0 }

private def swapLastTwo (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))

private theorem swapLastTwo_apply_val (n : ℕ) (i : Fin (n + 2)) :
    (swapLastTwo n i).val =
      if i.val = n then n + 1 else if i.val = n + 1 then n else i.val := by
  by_cases ha : i.val = n
  · have hi : i = (Fin.last n).castSucc := Fin.ext ha
    rw [ite_eq_left ha, hi, swapLastTwo, Equiv.swap_apply_left, Fin.val_last]
  · by_cases hb : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hb
      rw [ite_eq_right ha, ite_eq_left hb, hi, swapLastTwo, Equiv.swap_apply_right]
      rfl
    · have hna : i ≠ (Fin.last n).castSucc := fun h => ha (congrArg Fin.val h)
      have hnb : i ≠ Fin.last (n + 1) := fun h => hb (congrArg Fin.val h)
      simp [ha, hb, swapLastTwo, Equiv.swap_apply_of_ne_of_ne hna hnb]

private theorem sourceFace_y_one (x : ℝ) : sourceFace x 1 1 = (1 : Level) := by
  change sourceParameter 1 = 1
  exact projIcc_of_mem zero_le_one (by simp)

private theorem activeProtectedFullReadout_eq_restHeat
    (endpoint : PhysicalSourceEndpointStatement) (D : Trial) (K : Constants D.β)
    (trial : TrialClass) (domain : sourceTestDomain D K trial) (p q : Level)
    (hqp : q ≤ p) (x : ℝ) :
    activeProtectedFullReadout D p q hqp x 1 1 =
      columnReadout D p q (columnRestHeatRow D (sourceParameter x)) := by
  rcases D with ⟨_ | n, β, ρ, s, hpos, hβ, hρ, hs, profile⟩
  · exact (Nat.lt_irrefl _ hpos).elim
  let D : Trial := ⟨n + 1, β, ρ, s, hpos, hβ, hρ, hs, profile⟩
  change activeProtectedFullReadout D p q hqp x 1 1 =
    columnReadout D p q (columnRestHeatRow D (sourceParameter x))
  let R := twoProbeRow D (sourceFace x 1)
  let S := columnRestHeatRow D (sourceParameter x)
  let π := swapLastTwo n
  let G := activeProtectedOriginal p q hqp
  have hpositive := sourceTestDomain_positiveTime D K trial domain
  have h₀ : sourceFace x 1 0 = sourceParameter x := rfl
  have h₁ := sourceFace_y_one x
  have hv (i : Fin (n + 2)) : (π i).val =
      if i.val = n then n + 1 else if i.val = n + 1 then n else i.val :=
    swapLastTwo_apply_val n i
  have fixed (i : Fin (n + 2)) (hi : i.val < n) : π i = i := by
    apply Fin.ext
    rw [hv, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hrate : incidentVariance D / (n : ℝ) = β ^ 2 * oldTime D / (D.N : ℝ) := by
    have hn : 0 < n := by
      have hsize : 2 ≤ n + 1 := domain.2.1
      omega
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hNcast : (D.N : ℝ) - 1 = n := by simp [D]
    rw [incidentVariance, hNcast]
    change β ^ 2 * oldTime D * (n : ℝ) / (D.N : ℝ) / (n : ℝ) = _
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ hn']
  have hvar (e : Edge (n + 2)) : S.bondVar e = R.bondVar (siteEdgeMap π e) := by
    have he : e.val.1.val < e.val.2.val := e.property
    have hmax := e.val.2.isLt
    have hmin := e.val.1.isLt
    have hS : S.bondVar e = if e.val.2.val < n + 1 then β ^ 2 * oldTime D / (D.N : ℝ)
        else if e.val.1.val < n then (sourceParameter x : ℝ) * incidentVariance D / (n : ℝ)
        else 0 := rfl
    rw [hS]
    by_cases h : e.val.2.val < n
    · have ha := fixed e.val.1 (he.trans h)
      have hb := fixed e.val.2 h
      rw [ite_eq_left (by omega : e.val.2.val < n + 1)]
      simp only [siteEdgeMap, orderedSiteEdge, ha, hb, dite_eq_left e.property]
      change _ = if e.val.2.val < n then _ else _
      rw [ite_eq_left h]
    · have hright (j : Fin (n + 2)) : (π j).val < n ↔ j.val < n := by
        rw [hv]
        split_ifs <;> omega
      have htop : e.val.2.val = n ∨ e.val.2.val = n + 1 := by omega
      rcases htop with ht | ht
      · have hleft : e.val.1.val < n := by omega
        have hval : (π e.val.2).val = n + 1 := by rw [hv, ite_eq_left ht]
        have horder : π e.val.1 < π e.val.2 := by
          change (π e.val.1).val < (π e.val.2).val
          rw [fixed _ hleft, hval]
          omega
        simp only [ite_eq_left (show e.val.2.val < n + 1 by omega), siteEdgeMap, orderedSiteEdge,
          dite_eq_left horder]
        change _ = if (π e.val.2).val < n then _ else
          if (π e.val.1).val < n then
            (if (π e.val.2).val = n then (sourceFace x 1 0 : ℝ) else (sourceFace x 1 1 : ℝ)) *
              incidentVariance D / (n : ℝ) else 0
        rw [hval, ite_eq_right (by omega), ite_eq_left ((hright _).2 hleft),
          ite_eq_right (by omega), h₁, show ((1 : Level) : ℝ) = 1 from rfl, one_mul, hrate]
      · have hval : (π e.val.2).val = n := by rw [hv, ite_eq_right (by omega), ite_eq_left ht]
        rw [ite_eq_right (by omega : ¬ e.val.2.val < n + 1)]
        by_cases hleft : e.val.1.val < n
        · have horder : π e.val.1 < π e.val.2 := by
            change (π e.val.1).val < (π e.val.2).val
            rw [fixed _ hleft, hval]
            exact hleft
          simp only [ite_eq_left hleft, siteEdgeMap, orderedSiteEdge, dite_eq_left horder]
          change _ = if (π e.val.2).val < n then _ else
            if (π e.val.1).val < n then
              (if (π e.val.2).val = n then (sourceFace x 1 0 : ℝ) else (sourceFace x 1 1 : ℝ)) *
                incidentVariance D / (n : ℝ) else 0
          simp only [hval, lt_irrefl, ite_false, ite_eq_left ((hright _).2 hleft), ite_true, h₀]
        · have hl : e.val.1.val = n := by omega
          have hl' : (π e.val.1).val = n + 1 := by rw [hv, ite_eq_left hl]
          have horder : ¬ π e.val.1 < π e.val.2 := by
            change ¬ (π e.val.1).val < (π e.val.2).val
            rw [hl', hval]
            omega
          simp only [ite_eq_right hleft, siteEdgeMap, orderedSiteEdge, dite_eq_right horder]
          change 0 = if (π e.val.1).val < n then _ else if (π e.val.2).val < n then _ else 0
          simp [hl', hval]
  have hshift (e : Edge (n + 2)) : S.bondShift e = R.bondShift (siteEdgeMap π e) := by
    simp [S, R, columnRestHeatRow, columnHeatRow, columnRow, twoProbeRow]
  have hclock (i : Fin (n + 2)) (r : Level) : S.clock i r = R.clock (π i) r := by
    have hi := i.isLt
    change (if i.val = n + 1 then
      (if i.val < n + 1 then fieldSpeed D.β D.ρ * (r : ℝ) else
        scalarSpeed D * (varianceMap D r : ℝ)) - (sourceParameter x : ℝ) *
          incidentVariance D * extendedMean D r
      else if i.val < n + 1 then fieldSpeed D.β D.ρ * (r : ℝ) else
        scalarSpeed D * (varianceMap D r : ℝ)) =
      fieldSpeed D.β D.ρ * (r : ℝ) +
        (if (π i).val < n then 0 else
          (1 - (if (π i).val = n then (sourceFace x 1 0 : ℝ) else (sourceFace x 1 1 : ℝ))) *
            incidentVariance D * extendedMean D r)
    rcases lt_or_ge i.val n with h | h
    · rw [fixed _ h, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h, add_zero]
    · rcases (show i.val = n ∨ i.val = n + 1 by omega) with hn | hn
      · rw [hv, ite_eq_left hn, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), h₁]
        simp
      · have hvn : (π i).val = n := by
          rw [hv, ite_eq_right (show i.val ≠ n by omega), ite_eq_left hn]
        simp only [hn, hvn, ite_true, lt_irrefl, ite_false, h₀,
          scalarClock_unclipped D hpositive]
        ring
  have hmc (i : Fin (n + 2)) : Measurable (R.clock i) := by
    change Measurable (fun r : Level => fieldSpeed D.β D.ρ * (r : ℝ) +
      (if i.val < n then 0 else
        (1 - (if i.val = n then (sourceFace x 1 0 : ℝ) else (sourceFace x 1 1 : ℝ))) *
          incidentVariance D * extendedMean D r))
    have hval : Measurable (fun r : Level => (r : ℝ)) := measurable_subtype_coe
    by_cases hi : i.val < n
    · simp only [ite_eq_left hi, add_zero]
      exact measurable_const.mul hval
    · simp only [ite_eq_right hi]
      exact (measurable_const.mul hval).add
        (measurable_const.mul (extendedMean_measurable D hpositive))
  let e := (permuteDisorder π).prodCongr (permuteRecords π protectedTree)
  have hm : MeasurePreserving e (rawLaw R (protectedSchedule p q) protectedTree)
      (rawLaw S (protectedSchedule p q) protectedTree) :=
    ⟨e.measurable, rawLaw_permute π (R := R) (S := S) rfl rfl hvar hshift hclock hmc _ _⟩
  have hpSpin (σ : SourceSpin D) : columnOldSpins D (permuteConfiguration π σ) =
      sourcePhysicalSpin D 1 σ := by
    funext i
    have hi : i.val < n + 1 := i.isLt
    change permuteConfiguration π σ (⟨i.val, by omega⟩ : Fin (n + 2)) =
      if h : i.val < n then σ ⟨i.val, by omega⟩ else σ (probeSite D 1)
    rw [permuteConfiguration_apply]
    split_ifs with hi'
    · rw [fixed _ hi']
    · congr 1
      apply Fin.ext
      change (π ⟨i.val, by omega⟩).val = n + 1
      rw [hv, ite_eq_left (show i.val = n by omega)]
  have hProbe (σ : SourceSpin D) : columnProbeSpin D (permuteConfiguration π σ) =
      sourceProbeFeature D 0 σ := by
    unfold columnProbeSpin sourceProbeFeature
    rw [permuteConfiguration_apply]
    congr 2
    apply Fin.ext
    rw [hv, ite_eq_right (by change n + 1 ≠ n; omega), ite_eq_left rfl]
    rfl
  let read (z : ColumnSample D) (i : Fin 4) : SourceSpin D :=
    spinAt (E := VectorBrownianSample (n + 2)) (G.labels i) z.2
  let F := activeProbeProduct D (0 : Fin 4) 1
  let H := activeProtectedClipReadout D q 1
  have readF (z : ColumnSample D) : columnActive D (e z) = F (read z) := by
    change columnProbeSpin D (permuteConfiguration π (read z 0)) *
      columnProbeSpin D (permuteConfiguration π (read z 1)) = F (read z)
    rw [hProbe, hProbe]
    rfl
  have readH (z : ColumnSample D) : columnProtected D q (e z) = H (read z) := by
    change centeredPairClip D q (columnOldSpins D (permuteConfiguration π (read z 2)))
      (columnOldSpins D (permuteConfiguration π (read z 3))) = H (read z)
    rw [hpSpin, hpSpin]
    have hoverlap := (endpoint D K trial domain 4 G (by decide) 1).1 (read z 2) (read z 3)
    simp only [centeredPairClip, H, activeProtectedClipReadout, hoverlap]
  have hF := hm.integral_comp' (columnActive D)
  have hH := hm.integral_comp' (columnProtected D q)
  have hFH := hm.integral_comp' (fun z => columnActive D z * columnProtected D q z)
  simp only [readF, readH] at hF hH hFH
  change (∫ z, F (read z) * H (read z) ∂rawLaw R (protectedSchedule p q) protectedTree) -
    (∫ z, F (read z) ∂rawLaw R (protectedSchedule p q) protectedTree) *
      (∫ z, H (read z) ∂rawLaw R (protectedSchedule p q) protectedTree) = columnReadout D p q S
  exact congrArg₂ (· - ·) hFH (congrArg₂ (· * ·) hF hH)

private theorem card_firstRest (n : ℕ) :
    (Finset.univ.filter (fun i : Fin n => i.val < n - 1)).card = n - 1 := by
  let e : Fin (n - 1) ↪ Fin n := Fin.castLEEmb (Nat.sub_le n 1)
  have h : (Finset.univ.filter (fun i : Fin n => i.val < n - 1)) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · exact fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem columnLaw_of_restHeat
    (endpoint : PhysicalSourceEndpointStatement) (heat : PhysicalColumnFullSiteHeatStatement)
    (restHeat : ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
      sourceTestDomain D K trial → ∀ p q, orderedOriginals D p q →
        HasDerivWithinAt (fun x => columnReadout D p q (columnRestHeatRow D (sourceParameter x)))
          (incidentVariance D / (2 * ((D.N - 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin D.N => j.val < D.N - 1),
              deriv (deriv (fun t => columnCovariance D p q (columnDirection j t))) 0)
          (Icc 0 1) 0) :
    ActiveProtectedColumnLawStatement := by
  intro D K trial domain p q hpq
  let i : Fin D.N := ⟨0, D.positiveSize⟩
  rw [columnHeat_derivative_singleDirection heat D K trial domain p q hpq i]
  have readout := funext (activeProtectedFullReadout_eq_restHeat endpoint D K trial domain p q hpq.2.2)
  rw [readout, (restHeat D K trial domain p q hpq).derivWithin
    (uniqueDiffOn_Icc_zero_one 0 (by norm_num))]
  simp_rw [columnDirection_covariance_eq D (sourceTestDomain_positiveTime D K trial domain) p q _ i]
  rw [Finset.sum_const, card_firstRest, nsmul_eq_mul]
  have hN : (((D.N - 1 : ℕ)) : ℝ) ≠ 0 := by
    exact_mod_cast (show D.N - 1 ≠ 0 by have := domain.2.1; omega)
  field_simp

private theorem conditionalLaw_of_energy {n : ℕ} {R S : CascadeRow n} (g : Couplings n)
    (hμ : R.μ = S.μ) (hs : R.s = S.s) (hclock : R.clock = S.clock)
    (henergy : ∀ x σ, rowEnergy R g x σ = rowEnergy S g x σ)
    (q : ℕ → Level) :
    (∀ a x, rowPotential R g a x = rowPotential S g a x) ∧
    ∀ {d : ℕ} (T : FiniteTerminalGenealogy d) x,
      treeContinuation R g q T x = treeContinuation S g q T x := by
  have field_eq (a : Level) (x : Fin n → ℝ) (w : VectorBrownianSample n) (b : Level) :
      edgeField R a x w b = edgeField S a x w b := by
    funext i
    simp only [edgeField, hclock]
  have grid_eq (a : Level) (k j : ℕ) (x : Fin n → ℝ) :
      gridPotential R g a k j x = gridPotential S g a k j x := by
    induction j generalizing x with
    | zero => simp only [gridPotential, henergy]
    | succ j ih => simp only [gridPotential, hμ, field_eq, ih]
  have potential_eq (a : Level) (x : Fin n → ℝ) :
      rowPotential R g a x = rowPotential S g a x := by
    simp only [rowPotential, grid_eq]
  have edge_eq (a b : Level) (x : Fin n → ℝ) : freshEdge R g a b x = freshEdge S g a b x := by
    simp only [freshEdge, hμ, hs, field_eq, potential_eq]
  refine ⟨potential_eq, ?_⟩
  intro d T x
  induction T generalizing x with
  | leaf => simp only [treeContinuation, rowGibbs, henergy]
  | fork T U ihT ihU => simp only [treeContinuation, ihT, ihU]
  | advance T ih => simp only [treeContinuation, edge_eq, field_eq, ih]

def columnIncidentEdge (D : Trial) (i : Fin D.N) : Edge (D.N + 1) :=
  ⟨(i.castSucc, Fin.last D.N), i.isLt⟩

def heatedColumnWithVariances (D : Trial) (ζ : Level) (v : Fin D.N → ℝ) :
    CascadeRow (D.N + 1) :=
  { columnHeatRow D ζ with bondVar := fun e =>
      if h : e.val.2.val = D.N then v (Fin.mk e.val.1.val (by
        have he : e.val.1.val < e.val.2.val := e.property
        omega))
      else (columnRow D 0).bondVar e }

def heatedColumnWithShifts (D : Trial) (ζ : Level) (θ : Fin D.N → ℝ) :
    CascadeRow (D.N + 1) :=
  { columnRow D θ with clock := (columnHeatRow D ζ).clock }

def incidentShift (D : Trial) (v : Fin D.N → ℝ) (g : Couplings (D.N + 1)) :
    Fin D.N → ℝ := fun i => Real.sqrt (v i) * g (columnIncidentEdge D i)

private theorem heatedColumn_of_shift (D : Trial) (ζ : Level) (v : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (schedule : ℕ → Level) :
    let R := heatedColumnWithVariances D ζ v
    let S := heatedColumnWithShifts D ζ (incidentShift D v g)
    (∀ a x, rowPotential R g a x = rowPotential S g a x) ∧
    ∀ {d : ℕ} (T : FiniteTerminalGenealogy d) x,
      treeContinuation R g schedule T x = treeContinuation S g schedule T x := by
  dsimp only
  apply conditionalLaw_of_energy (R := heatedColumnWithVariances D ζ v)
    (S := heatedColumnWithShifts D ζ (incidentShift D v g)) g rfl rfl rfl _ schedule
  intro x σ
  simp only [rowEnergy]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hlt : e.val.1.val < e.val.2.val := e.property
  have hbound := e.val.2.isLt
  by_cases he : e.val.2.val = D.N
  · have hi : e.val.1.val < D.N := by omega
    have h1 : ¬ e.val.2.val < D.N := by omega
    have h2 : e.val.1.val < D.N ∧ e.val.2.val = D.N := ⟨hi, he⟩
    have hidx : columnIncidentEdge D ⟨e.val.1.val, hi⟩ = e := by
      apply Subtype.ext
      exact Prod.ext (Fin.ext rfl) (Fin.ext he.symm)
    simp only [heatedColumnWithVariances, heatedColumnWithShifts, columnHeatRow, columnRow,
      dite_eq_left he, dite_eq_left h2, ite_eq_right h1]
    simp only [incidentShift, hidx, Pi.zero_apply, add_zero, Real.sqrt_zero, zero_mul, zero_add]
  · have h : ¬ (e.val.1.val < D.N ∧ e.val.2.val = D.N) := fun h => he h.2
    simp only [heatedColumnWithVariances, heatedColumnWithShifts, columnHeatRow, columnRow,
      dite_eq_right he, dite_eq_right h]

theorem firstRest_variance_row (D : Trial) (ζ : Level) :
    columnRestHeatRow D ζ =
      heatedColumnWithVariances D ζ (fun i =>
        if i.val < D.N - 1 then (ζ : ℝ) * incidentVariance D / ((D.N - 1 : ℕ) : ℝ)
        else 0) := by
  suffices h : (columnRestHeatRow D ζ).bondVar =
      (heatedColumnWithVariances D ζ (fun i =>
        if i.val < D.N - 1 then (ζ : ℝ) * incidentVariance D / ((D.N - 1 : ℕ) : ℝ)
        else 0)).bondVar by
    exact congrArg (fun b => { columnHeatRow D ζ with bondVar := b }) h
  funext e
  have hlt := e.val.2.isLt
  simp only [columnRestHeatRow, heatedColumnWithVariances, columnRow]
  by_cases he : e.val.2.val = D.N
  · simp only [dite_eq_left he, ite_eq_right (show ¬ e.val.2.val < D.N by omega)]
  · have h : e.val.2.val < D.N := by omega
    simp only [dite_eq_right he, ite_eq_left h]

theorem fullSite_variance_row (D : Trial) (ζ : Level) :
    columnHeatRow D ζ = heatedColumnWithVariances D ζ
      (fun _ => (ζ : ℝ) * incidentVariance D / (D.N : ℝ)) := by
  suffices h : (columnHeatRow D ζ).bondVar =
      (heatedColumnWithVariances D ζ (fun _ => (ζ : ℝ) * incidentVariance D / (D.N : ℝ))).bondVar by
    cases hR : columnHeatRow D ζ
    simp only [heatedColumnWithVariances, hR] at h ⊢
    rw [← h]
  funext e
  simp only [columnHeatRow, heatedColumnWithVariances, columnRow, dite_eq_ite]

private def rootWeight {n : ℕ} (R : CascadeRow n) (g : Couplings n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)

set_option maxHeartbeats 500000 in
private theorem measurable_rootWeight {n : ℕ} (R : CascadeRow n)
    (hc : ∀ i, Measurable (R.clock i)) : Measurable (rootWeight R) := by
  have hz : Measurable (fun g : Couplings n => (g, (0 : Level), (0 : Fin n → ℝ))) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hp : Measurable (fun g : Couplings n => rowPotential R g 0 0) :=
    (Marked.measurable_rowPotential R hc).comp hz
  have hs : Measurable (fun _ : Couplings n => R.s) := measurable_const
  have hproduct : Measurable (fun g : Couplings n => R.s * rowPotential R g 0 0) :=
    hs.mul hp
  have hexp : Measurable (fun g : Couplings n => Real.exp (R.s * rowPotential R g 0 0)) :=
    Real.measurable_exp.comp hproduct
  have hratio : Measurable (fun g : Couplings n =>
      Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R) :=
    hexp.div_const (rootNormalizer R)
  exact hratio.ennreal_ofReal

private theorem rawLaw_eq_weighted_continuation {n : ℕ} (R : CascadeRow n)
    (hc : ∀ i, Measurable (R.clock i)) (schedule : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    rawLaw R schedule T = (couplingLaw n).bind (fun g =>
      rootWeight R g • (treeContinuation R g schedule T 0).map (Prod.mk g)) := by
  let κ := rowRootRecordKernel R schedule (rowScheduleKernel R schedule) T
  let := continuationKernel_sfinite R schedule T
  have : IsSFiniteKernel κ := Kernel.IsSFiniteKernel.comap _ _
  have hκ (g : Couplings n) : κ g = treeContinuation R g schedule T 0 :=
    continuationKernel_apply R schedule hc T (g,0)
  have hK := measurableRecord κ
  have hW := measurable_rootWeight R hc
  change ((couplingLaw n).withDensity (rootWeight R)).bind
      (fun g => (treeContinuation R g schedule T 0).map (Prod.mk g)) = _
  simp_rw [← hκ]
  ext A hA
  have hK_A : Measurable (fun a => ((κ a).map (Prod.mk a)) A) :=
    (Measure.measurable_coe hA).comp hK
  have hKW : Measurable (fun g => rootWeight R g • (κ g).map (Prod.mk g)) := by
    refine Measure.measurable_of_measurable_coe _ (fun B hB => ?_)
    have hK_B : Measurable (fun a => ((κ a).map (Prod.mk a)) B) :=
      (Measure.measurable_coe hB).comp hK
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hW.mul hK_B
  rw [Measure.bind_apply hA hK.aemeasurable, Measure.bind_apply hA hKW.aemeasurable]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact lintegral_withDensity_eq_lintegral_mul _ hW hK_A

theorem rawLaw_heatedColumn_weighted_shifts (D : Trial) (hρ : 0 < D.ρ)
    (ζ : Level) (v : Fin D.N → ℝ) (schedule : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    let R := heatedColumnWithVariances D ζ v
    let S := fun g => heatedColumnWithShifts D ζ (incidentShift D v g)
    rawLaw R schedule T =
      (couplingLaw (D.N + 1)).bind (fun g =>
        ENNReal.ofReal (Real.exp (D.s * rowPotential (S g) g 0 0) / rootNormalizer R) •
          (treeContinuation (S g) g schedule T 0).map (Prod.mk g)) := by
  let R := heatedColumnWithVariances D ζ v
  let S := fun g => heatedColumnWithShifts D ζ (incidentShift D v g)
  have hc (i : Fin (D.N + 1)) : Measurable (R.clock i) := by
    change Measurable (fun r : Level => if i.val = D.N then
      (columnRow D 0).clock i r - (ζ : ℝ) * incidentVariance D * extendedMean D r
      else (columnRow D 0).clock i r)
    by_cases hi : i.val = D.N
    · simp only [ite_eq_left hi]
      exact (columnRow_measurable D hρ 0 i).sub
        (measurable_const.mul (extendedMean_measurable D hρ))
    · simp only [ite_eq_right hi]
      exact columnRow_measurable D hρ 0 i
  change rawLaw R schedule T = _
  rw [rawLaw_eq_weighted_continuation R hc]
  congr 1
  funext g
  have h := heatedColumn_of_shift D ζ v g schedule
  change ENNReal.ofReal (Real.exp (D.s * rowPotential R g 0 0) / rootNormalizer R) •
      (treeContinuation R g schedule T 0).map (Prod.mk g) = _
  rw [h.1 0 0, h.2 T 0]

theorem columnRestHeatRow_at_zero (D : Trial) :
    columnRestHeatRow D (sourceParameter 0) = columnHeatRow D (sourceParameter 0) := by
  have hζ : (sourceParameter 0 : ℝ) = 0 := by simp [sourceParameter, projIcc]
  rw [firstRest_variance_row, fullSite_variance_row]
  congr 1
  funext j
  simp [hζ]

end SKUpper.ColumnHeat
