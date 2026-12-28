module
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option maxHeartbeats 500000

namespace SKUpper
open QuantitativePaper FourPapersCommon

private def endpointAxis (color : Fin 2) : SourceParameters :=
  sourceAxis (fun _ => 0) color 1

private def extraSite (D : Trial) (color : Fin 2) : Fin ((D.N - 1) + 2) :=
  probeSite D (Fin.rev color)

private theorem extraSite_ne_sourceRetainedSite (D : Trial) (color : Fin 2) (i : Fin D.N) :
    extraSite D color ≠ sourceRetainedSite D color i := by
  intro h
  have hv : (extraSite D color).val = (sourceRetainedSite D color i).val := congrArg Fin.val h
  by_cases hi : i.val < D.N - 1
  · simp [extraSite, sourceRetainedSite, hi, probeSite] at hv
    omega
  · fin_cases color <;>
      norm_num [extraSite, sourceRetainedSite, hi, probeSite, Fin.rev] at hv

private def endpointSites (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2) :
    Fin D.N ⊕ Fin 1 ≃ Fin ((D.N - 1) + 2) :=
  Equiv.ofBijective (Sum.elim (sourceRetainedSite D color) (fun _ => extraSite D color)) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    rotate_left
    · simp
      omega
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl ((sourceRetainedSite_strictMono D color).injective hab)
      | inr j => exact (extraSite_ne_sourceRetainedSite D color i hab.symm).elim
    | inr i =>
      cases b with
      | inl j => exact (extraSite_ne_sourceRetainedSite D color j hab).elim
      | inr j => exact congrArg Sum.inr (Subsingleton.elim i j))

private def endpointEdges (D : Trial) (color : Fin 2) : Edge D.N ↪ Edge ((D.N - 1) + 2) where
  toFun e := ⟨(sourceRetainedSite D color e.val.1, sourceRetainedSite D color e.val.2),
    sourceRetainedSite_strictMono D color e.property⟩
  inj' := fun _ _ h => Subtype.ext (Prod.ext
    ((sourceRetainedSite_strictMono D color).injective (congrArg (fun a => a.val.1) h))
    ((sourceRetainedSite_strictMono D color).injective (congrArg (fun a => a.val.2) h)))

private def extraRow (D : Trial) (color : Fin 2) : CascadeRow 1 :=
  { μ := D.profile.val
    s := D.s
    bondVar := fun _ => 0
    bondShift := fun _ => 0
    clock := fun _ => (twoProbeRow D (endpointAxis color)).clock (extraSite D color) }

private theorem endpointAxis_apply (color i : Fin 2) :
    (endpointAxis color i : ℝ) = if i = color then 1 else 0 := by
  by_cases h : i = color
  · subst i
    norm_num [endpointAxis, sourceAxis, sourceParameter, projIcc]
  · simp [endpointAxis, sourceAxis, h]

private theorem endpoint_admissible (D : Trial) (color : Fin 2)
    (hR : AdmissibleRow (twoProbeRow D (endpointAxis color))) :
    AdmissibleRow (physicalRow D) ∧ AdmissibleRow (extraRow D color) := by
  refine ⟨⟨hR.1, hR.2.1, fun _ => ?_, fun i => ?_⟩,
    ⟨hR.1, hR.2.1, fun _ => le_rfl, fun _ => hR.2.2.2 (extraSite D color)⟩⟩
  · have h : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
    exact div_nonneg (mul_nonneg (sq_nonneg _) h) (Nat.cast_nonneg _)
  · have h := hR.2.2.2 (sourceRetainedSite D color i)
    have he : (twoProbeRow D (endpointAxis color)).clock (sourceRetainedSite D color i) =
        (physicalRow D).clock i := funext (sourceEndpoint_retainedClock D color i)
    rwa [he] at h

private theorem incidentVariance_div_rest (D : Trial) (hN : 2 ≤ D.N) :
    incidentVariance D / ((D.N - 1 : ℕ) : ℝ) = D.β ^ 2 * oldTime D / (D.N : ℝ) := by
  have hn : ((D.N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show D.N - 1 ≠ 0 by omega)
  have he : ((D.N - 1 : ℕ) : ℝ) = (D.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D.N), Nat.cast_one]
  rw [incidentVariance, ← he]
  field_simp

private theorem endpoint_bondVar (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (e : Edge D.N) :
    (twoProbeRow D (endpointAxis color)).bondVar (endpointEdges D color e) =
      (physicalRow D).bondVar e := by
  have he : e.val.1.val < e.val.2.val := e.property
  have h1 : e.val.1.val < D.N - 1 := by have := e.val.2.isLt; omega
  by_cases h2 : e.val.2.val < D.N - 1
  · simp [twoProbeRow, physicalRow, endpointEdges, sourceRetainedSite, h1, h2]
  · fin_cases color <;> simp [twoProbeRow, physicalRow, endpointEdges, sourceRetainedSite, h1, h2,
      probeSite, endpointAxis_apply, incidentVariance_div_rest D hN]

private theorem endpoint_bondVar_of_extra (D : Trial) (color : Fin 2)
    (e : Edge ((D.N - 1) + 2)) (he : e.val.1 = extraSite D color ∨ e.val.2 = extraSite D color) :
    (twoProbeRow D (endpointAxis color)).bondVar e = 0 := by
  rcases he with h | h
  · have h1 : ¬ e.val.1.val < D.N - 1 := by
      rw [h]
      simp [extraSite, probeSite]
    have h2 : ¬ e.val.2.val < D.N - 1 := by
      have ht : e.val.1.val < e.val.2.val := e.property
      omega
    simp [twoProbeRow, h1, h2]
  · fin_cases color <;> simp [twoProbeRow, h, extraSite, probeSite, Fin.rev,
      endpointAxis_apply]

private theorem endpoint_edge_or_extra (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (e : Edge ((D.N - 1) + 2)) :
    e ∈ Set.range (endpointEdges D color) ∨
      e.val.1 = extraSite D color ∨ e.val.2 = extraSite D color := by
  obtain ⟨i, hi⟩ := (endpointSites D hN color).surjective e.val.1
  obtain ⟨j, hj⟩ := (endpointSites D hN color).surjective e.val.2
  cases i with
  | inr i => exact .inr (.inl hi.symm)
  | inl i =>
    cases j with
    | inr j => exact .inr (.inr hj.symm)
    | inl j =>
      change sourceRetainedSite D color i = e.val.1 at hi
      change sourceRetainedSite D color j = e.val.2 at hj
      have hij : i < j := (sourceRetainedSite_strictMono D color).lt_iff_lt.mp (by rw [hi, hj]; exact e.property)
      exact .inl ⟨⟨(i, j), hij⟩, Subtype.ext (Prod.ext hi hj)⟩

private theorem endpoint_energy (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (g : Couplings ((D.N - 1) + 2)) (x : Fin ((D.N - 1) + 2) → ℝ) (σ : SourceSpin D) :
    rowEnergy (twoProbeRow D (endpointAxis color)) g x σ =
      rowEnergy (physicalRow D) (g ∘ endpointEdges D color) (x ∘ sourceRetainedSite D color)
        (sourcePhysicalSpin D color σ) +
      rowEnergy (extraRow D color) 0 (fun _ => x (extraSite D color))
        (fun _ => σ (extraSite D color)) := by
  classical
  let f := fun i => x i * Paper.spinSign (σ i)
  have hf : (∑ i, f i) =
      (∑ i : Fin D.N, f (sourceRetainedSite D color i)) + ∑ _ : Fin 1, f (extraSite D color) := by
    rw [← (endpointSites D hN color).sum_comp f, Fintype.sum_sum_type]
    rfl
  let b := fun e : Edge ((D.N - 1) + 2) =>
    Real.sqrt ((twoProbeRow D (endpointAxis color)).bondVar e) * g e *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)
  have hb : (∑ e, b e) = ∑ e : Edge D.N, b (endpointEdges D color e) := by
    rw [← Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have h := (endpoint_edge_or_extra D hN color e).resolve_left (by simpa using he)
    simp [b, endpoint_bondVar_of_extra D color e h]
  have he (i : Fin D.N) : sourcePhysicalSpin D color σ i = σ (sourceRetainedSite D color i) := by
    simp only [sourcePhysicalSpin, sourceRetainedSite]
    split_ifs <;> rfl
  have hshift (e : Edge ((D.N - 1) + 2)) :
      (twoProbeRow D (endpointAxis color)).bondShift e = 0 := rfl
  have hshift' (e : Edge D.N) : (physicalRow D).bondShift e = 0 := rfl
  simp only [rowEnergy, extraRow, hshift, hshift', Real.sqrt_zero, zero_mul, Finset.sum_const_zero,
    add_zero, he]
  change _ + (∑ e, b e) = _
  rw [hb, show (∑ i, x i * Paper.spinSign (σ i)) = _ from hf]
  have hbe (e : Edge D.N) : b (endpointEdges D color e) =
      Real.sqrt ((physicalRow D).bondVar e) * g (endpointEdges D color e) *
        Paper.spinSign (σ (sourceRetainedSite D color e.val.1)) *
        Paper.spinSign (σ (sourceRetainedSite D color e.val.2)) := by
    unfold b
    rw [endpoint_bondVar D hN color]
    rfl
  simp only [hbe, f, Function.comp_apply]
  ring

private theorem endpointSpin_restrict (D : Trial) (color : Fin 2) (σ : SourceSpin D) :
    sourcePhysicalSpin D color σ = σ ∘ sourceRetainedSite D color := by
  funext i
  simp only [sourcePhysicalSpin, sourceRetainedSite, Function.comp_apply]
  split_ifs <;> rfl

private def endpointSplit (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (A : Type*) [MeasurableSpace A] :
    (Fin ((D.N - 1) + 2) → A) ≃ᵐ (Fin D.N → A) × (Fin 1 → A) :=
  (MeasurableEquiv.piCongrLeft (fun _ => A) (endpointSites D hN color)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => A))

private theorem endpointSplit_apply (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    {A : Type*} [MeasurableSpace A] (f : Fin ((D.N - 1) + 2) → A) :
    endpointSplit D hN color A f = (f ∘ sourceRetainedSite D color, fun _ => f (extraSite D color)) :=
  rfl

private theorem brownian_endpointSplit (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2) :
    MeasurePreserving (endpointSplit D hN color Paper.BrownianSample)
      (vectorBrownianMeasure ((D.N - 1) + 2))
      ((vectorBrownianMeasure D.N).prod (vectorBrownianMeasure 1)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin D.N ⊕ Fin 1 => Paper.canonicalBrownianMeasure)).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin ((D.N - 1) + 2) => Paper.canonicalBrownianMeasure)
      (endpointSites D hN color)).symm _)

private theorem couplings_endpointRestriction (D : Trial) (color : Fin 2) :
    MeasurePreserving (fun g : Couplings ((D.N - 1) + 2) => g ∘ endpointEdges D color)
      (couplingLaw ((D.N - 1) + 2)) (couplingLaw D.N) := by
  have h := (iIndepFun_pi (μ := fun _ : Edge ((D.N - 1) + 2) => gaussianReal 0 1)
    (X := fun _ => id) (fun _ => aemeasurable_id)).precomp
      (endpointEdges D color).injective
  exact (h.hasLaw_pi (fun e => (measurePreserving_eval (fun _ : Edge ((D.N - 1) + 2) =>
    gaussianReal 0 1) (endpointEdges D color e)).hasLaw)).measurePreserving (by fun_prop)

private theorem endpoint_partition (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (g : Couplings ((D.N - 1) + 2)) (x : Fin ((D.N - 1) + 2) → ℝ) :
    (∑ σ, Real.exp (rowEnergy (twoProbeRow D (endpointAxis color)) g x σ)) =
      (∑ σ, Real.exp (rowEnergy (physicalRow D) (g ∘ endpointEdges D color)
        (x ∘ sourceRetainedSite D color) σ)) *
      (∑ σ, Real.exp (rowEnergy (extraRow D color) 0 (fun _ => x (extraSite D color)) σ)) := by
  let e := (endpointSplit D hN color Bool).toEquiv
  let E := rowEnergy (physicalRow D) (g ∘ endpointEdges D color) (x ∘ sourceRetainedSite D color)
  let F := rowEnergy (extraRow D color) 0 (fun _ => x (extraSite D color))
  have h (σ : SourceSpin D) :
      rowEnergy (twoProbeRow D (endpointAxis color)) g x σ = E (e σ).1 + F (e σ).2 := by
    rw [endpoint_energy D hN color, endpointSpin_restrict]
    rfl
  simp_rw [h, Real.exp_add]
  rw [e.sum_comp fun p => Real.exp (E p.1) * Real.exp (F p.2),
    Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum, E, F]

private theorem rowGibbs_singleton {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) :
    rowGibbs R g x {σ} = ENNReal.ofReal
      (Real.exp (rowEnergy R g x σ) / ∑ τ, Real.exp (rowEnergy R g x τ)) := by
  rw [rowGibbs, withDensity_apply _ (measurableSet_singleton σ),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]

private theorem endpoint_gibbs (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (hK : RowKernelStatement) (g : Couplings ((D.N - 1) + 2))
    (x : Fin ((D.N - 1) + 2) → ℝ)
    (hR : AdmissibleRow (twoProbeRow D (endpointAxis color))) :
    (rowGibbs (twoProbeRow D (endpointAxis color)) g x).map (sourcePhysicalSpin D color) =
      rowGibbs (physicalRow D) (g ∘ endpointEdges D color) (x ∘ sourceRetainedSite D color) := by
  let e := endpointSplit D hN color Bool
  let S := rowGibbs (physicalRow D) (g ∘ endpointEdges D color) (x ∘ sourceRetainedSite D color)
  let V := rowGibbs (extraRow D color) 0 (fun _ => x (extraSite D color))
  have : IsProbabilityMeasure V := (hK _ _ (endpoint_admissible D color hR).2).2.2.1 _ _
  have hm : (rowGibbs (twoProbeRow D (endpointAxis color)) g x).map e = S.prod V := by
    apply Measure.ext_of_singleton
    rintro ⟨σ, τ⟩
    have hpre : e ⁻¹' {(σ, τ)} = {e.symm (σ, τ)} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        exact e.injective (h.trans (e.apply_symm_apply _).symm)
      · rintro rfl
        exact e.apply_symm_apply _
    rw [e.map_apply, hpre,
      show ({(σ, τ)} : Set (Configuration D.N × Configuration 1)) =
        ({σ} : Set (Configuration D.N)) ×ˢ ({τ} : Set (Configuration 1)) by simp,
      Measure.prod_prod]
    dsimp only [S, V]
    rw [rowGibbs_singleton, rowGibbs_singleton, rowGibbs_singleton, endpoint_partition D hN color,
      endpoint_energy D hN color, Real.exp_add, mul_div_mul_comm,
      ENNReal.ofReal_mul (by positivity)]
    have hi := e.apply_symm_apply (σ, τ)
    change endpointSplit D hN color Bool (e.symm (σ, τ)) = (σ, τ) at hi
    rw [endpointSplit_apply] at hi
    have hσ : e.symm (σ, τ) ∘ sourceRetainedSite D color = σ := congrArg Prod.fst hi
    have hτ : (fun _ : Fin 1 => e.symm (σ, τ) (extraSite D color)) = τ := congrArg Prod.snd hi
    rw [endpointSpin_restrict, hσ, hτ]
  have hproj : sourcePhysicalSpin D color = Prod.fst ∘ e := by
    funext σ
    exact endpointSpin_restrict D color σ
  rw [hproj]
  rw [← Measure.map_map measurable_fst e.measurable, hm, Measure.map_fst_prod,
    measure_univ, one_smul]

private def gridLevel (a : Level) (k j : ℕ) : Level :=
  projIcc (0 : ℝ) 1 (by norm_num) (1 - (1 - (a : ℝ)) * (j : ℝ) / (k : ℝ))

private theorem gridLevel_antitone (a : Level) (k : ℕ) : Antitone (gridLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg k)) 1

private theorem measurable_edge_at {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m => edgeField R a z.1 z.2 b) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).add
    ((Paper.measurable_canonicalBrownian _).comp ((measurable_pi_apply i).comp measurable_snd))

private theorem measurable_grid_at {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) : Measurable (gridPotential R g a k j) := by
  induction j with
  | zero =>
    change Measurable (fun x => Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)))
    apply Real.measurable_log.comp
    apply Finset.measurable_sum
    intro σ _
    unfold rowEnergy
    exact ((Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _)).add
      measurable_const).exp
  | succ j ih =>
    let l := gridLevel a k (j+1)
    let r := gridLevel a k j
    let c := Paper.parisiCDF R.μ l
    let u := fun z : (Fin m → ℝ) × VectorBrownianSample m =>
      gridPotential R g a k j (edgeField R l z.1 z.2 r)
    have hu : Measurable u := ih.comp (measurable_edge_at R l r)
    change Measurable (fun x => if c = 0 then ∫ w, u (x,w) ∂vectorBrownianMeasure m else
      Real.log (∫ w, Real.exp (c * u (x,w)) ∂vectorBrownianMeasure m) / c)
    by_cases hc : c = 0
    · simpa only [ite_eq_left hc] using
        (hu.stronglyMeasurable.integral_prod_right' (ν := vectorBrownianMeasure m)).measurable
    · simp only [ite_eq_right hc]
      exact ((measurable_const.mul hu).exp.stronglyMeasurable.integral_prod_right'.measurable.log).div_const _

private theorem brownian_exp_integrable (t : ℝ≥0) (c : ℝ) :
    Integrable (fun w => Real.exp (c * Paper.canonicalBrownian t w)) Paper.canonicalBrownianMeasure := by
  have hm : Paper.canonicalBrownianMeasure.map (Paper.canonicalBrownian t) = gaussianReal 0 t :=
    (Paper.isBrownianReal_canonicalBrownian.hasLaw_eval t).map_eq
  have hi : Integrable (fun x : ℝ => Real.exp (c * x))
      (Paper.canonicalBrownianMeasure.map (Paper.canonicalBrownian t)) := by
    rw [hm]
    exact integrable_exp_mul_gaussianReal c
  exact hi.comp_measurable (Paper.measurable_canonicalBrownian t)

private theorem brownian_exp_integral (t : ℝ≥0) (c : ℝ) :
    (∫ w, Real.exp (c * Paper.canonicalBrownian t w) ∂Paper.canonicalBrownianMeasure) =
      Real.exp (c ^ 2 / 2 * t) := by
  have h : HasLaw (Paper.canonicalBrownian t) (gaussianReal 0 t) Paper.canonicalBrownianMeasure :=
    Paper.isBrownianReal_canonicalBrownian.hasLaw_eval t
  change ProbabilityTheory.mgf (Paper.canonicalBrownian t) Paper.canonicalBrownianMeasure c = _
  rw [mgf_gaussianReal h]
  congr 1
  ring

private theorem edge_exponential {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (σ : Configuration m) (c : ℝ) :
    let f := fun w => Real.exp (c * rowEnergy R g (edgeField R a x w b) σ)
    Integrable f (vectorBrownianMeasure m) ∧
      (∫ w, f w ∂vectorBrownianMeasure m) =
        Real.exp (c * rowEnergy R g x σ +
          c ^ 2 / 2 * ∑ i, ((R.clock i b - R.clock i a).toNNReal : ℝ)) := by
  let v := fun i => (R.clock i b - R.clock i a).toNNReal
  let B := fun i => Paper.canonicalBrownian (v i)
  let e := fun i (w : Paper.BrownianSample) => Real.exp ((c * Paper.spinSign (σ i)) * B i w)
  have he (i : Fin m) : Integrable (e i) Paper.canonicalBrownianMeasure :=
    brownian_exp_integrable (v i) _
  have hi (i : Fin m) : (∫ w, e i w ∂Paper.canonicalBrownianMeasure) =
      Real.exp (c ^ 2 / 2 * (v i : ℝ)) := by
    change (∫ w, Real.exp ((c * Paper.spinSign (σ i)) * Paper.canonicalBrownian (v i) w)
      ∂Paper.canonicalBrownianMeasure) = _
    rw [brownian_exp_integral]
    congr 1
    cases σ i <;> simp [Paper.spinSign]
  have hv (w : VectorBrownianSample m) :
      c * rowEnergy R g (edgeField R a x w b) σ =
        c * rowEnergy R g x σ + ∑ i, (c * Paper.spinSign (σ i)) * B i (w i) := by
    have hs : (∑ i, (c * Paper.spinSign (σ i)) * B i (w i)) =
        c * ∑ i, B i (w i) * Paper.spinSign (σ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    simp only [rowEnergy, edgeField, add_mul, Finset.sum_add_distrib]
    change c * (_ + (∑ i, B i (w i) * Paper.spinSign (σ i)) + _) = _
    ring
  have heq : (fun w : VectorBrownianSample m =>
      Real.exp (c * rowEnergy R g (edgeField R a x w b) σ)) =
      (fun w : VectorBrownianSample m => Real.exp (c * rowEnergy R g x σ) * ∏ i, e i (w i)) := by
    funext w
    rw [hv, Real.exp_add, Real.exp_sum]
  dsimp only
  rw [heq]
  constructor
  · exact (Integrable.fintype_prod he).const_mul _
  · rw [integral_const_mul, vectorBrownianMeasure, integral_fintype_prod_eq_prod e]
    simp only [hi, ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, v]

private def rowPartition {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :=
  ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)

private theorem rowPartition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) : 0 < rowPartition R g x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private def clockBudget {m : ℕ} (R : CascadeRow m) (a : Level) :=
  (∑ i, (R.clock i 1 - R.clock i a)) / 2

private theorem clockBudget_step {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) {a b : Level} (hab : a ≤ b) :
    clockBudget R b + (∑ i, ((R.clock i b - R.clock i a).toNNReal : ℝ)) / 2 =
      clockBudget R a := by
  have h (i : Fin m) : ((R.clock i b - R.clock i a).toNNReal : ℝ) = R.clock i b - R.clock i a :=
    Real.coe_toNNReal _ (sub_nonneg.mpr ((hR.2.2.2 i).2.1 hab))
  simp only [h, clockBudget, Finset.sum_sub_distrib]
  ring

private theorem exp_grid_shift_integrable {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b d : Level) (k j : ℕ) (x : Fin m → ℝ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
    (hu : ∀ y, gridPotential R g d k j y ≤ Real.log (rowPartition R g y) +
      clockBudget R (gridLevel d k j)) :
    Integrable (fun w => Real.exp (c * gridPotential R g d k j (edgeField R a x w b)))
      (vectorBrownianMeasure m) := by
  let C := clockBudget R (gridLevel d k j)
  let Z := fun w => rowPartition R g (edgeField R a x w b)
  let u := fun w => gridPotential R g d k j (edgeField R a x w b)
  have hZ : Integrable Z (vectorBrownianMeasure m) := by
    unfold Z rowPartition
    apply integrable_finsetSum
    intro σ _
    simpa only [one_mul] using (edge_exponential R g a b x σ 1).1
  have hum : Measurable u :=
    (measurable_grid_at R g d k j).comp ((measurable_edge_at R a b).comp
      (measurable_const.prodMk measurable_id))
  apply ((integrable_const (1 : ℝ)).add (hZ.const_mul (Real.exp C))).mono'
    ((measurable_const.mul hum).exp.aestronglyMeasurable)
  filter_upwards with w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (c * u w) ≤ 1 + Real.exp C * Z w
  by_cases h : 0 ≤ u w
  · calc
      Real.exp (c * u w) ≤ Real.exp (u w) := Real.exp_le_exp.mpr (by nlinarith [hc.2])
      _ ≤ Real.exp C * Z w := by
        have hh := Real.exp_le_exp.mpr (hu (edgeField R a x w b))
        rwa [add_comm (Real.log _), Real.exp_add, Real.exp_log (rowPartition_pos _ _ _)] at hh
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  · have hpos : 0 ≤ Real.exp C * Z w := mul_nonneg (Real.exp_pos _).le (rowPartition_pos _ _ _).le
    have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.1 (le_of_not_ge h))
    linarith

private theorem grid_bounds {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a : Level) (k j : ℕ) :
    (∀ x, gridPotential R g a k j x ≤ Real.log (rowPartition R g x) +
      clockBudget R (gridLevel a k j)) ∧
    ∀ x σ, rowEnergy R g x σ ≤ gridPotential R g a k j x := by
  classical
  induction j with
  | zero =>
    refine ⟨fun x => le_add_of_nonneg_right ?_, fun x σ => ?_⟩
    · apply div_nonneg _ (by norm_num)
      apply Finset.sum_nonneg
      intro i _
      have hh : gridLevel a k 0 ≤ (1 : Level) := (gridLevel a k 0).property.2
      exact sub_nonneg.mpr ((hR.2.2.2 i).2.1 hh)
    · change rowEnergy R g x σ ≤ Real.log (rowPartition R g x)
      rw [← Real.exp_le_exp, Real.exp_log (rowPartition_pos R g x)]
      exact Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)
  | succ j ih =>
    let l := gridLevel a k (j+1)
    let r := gridLevel a k j
    let c := Paper.parisiCDF R.μ l
    have hc : 0 < c :=
      hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 l.property.1)
    have hc1 : c ≤ 1 := Paper.parisiCDF_le_one _ _
    let v : ℝ := ∑ i, ((R.clock i r - R.clock i l).toNNReal : ℝ)
    have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
    have ht : clockBudget R r + v/2 = clockBudget R l :=
      clockBudget_step R hR (gridLevel_antitone a k (Nat.le_succ _))
    have hV (x : Fin m → ℝ) :
        gridPotential R g a k (j+1) x =
          Real.log (∫ w, Real.exp (c * gridPotential R g a k j (edgeField R l x w r))
            ∂vectorBrownianMeasure m) / c := by
      change (if c = 0 then _ else _) = _
      exact ite_eq_right hc.ne'
    constructor
    · intro x
      let u := fun w => gridPotential R g a k j (edgeField R l x w r)
      let e := fun w => Real.exp (u w)
      let Z := fun w => rowPartition R g (edgeField R l x w r)
      have hZ (σ : Configuration m) : Integrable
          (fun w => Real.exp (rowEnergy R g (edgeField R l x w r) σ)) (vectorBrownianMeasure m) := by
        simpa only [one_mul] using (edge_exponential R g l r x σ 1).1
      have hZI : Integrable Z (vectorBrownianMeasure m) :=
        integrable_finsetSum _ (fun σ _ => hZ σ)
      have hZint : (∫ w, Z w ∂vectorBrownianMeasure m) =
          Real.exp (v / 2) * rowPartition R g x := by
        dsimp only [Z, rowPartition]
        rw [integral_finsetSum _ (fun σ _ => hZ σ), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        simpa only [one_mul, one_pow, div_mul_eq_mul_div, mul_one,
          add_comm (rowEnergy R g x σ), Real.exp_add, v] using
          (edge_exponential R g l r x σ 1).2
      have heI : Integrable e (vectorBrownianMeasure m) := by
        simpa only [e, u, one_mul] using exp_grid_shift_integrable R g l r a k j x 1
          ⟨zero_le_one, le_rfl⟩ ih.1
      have heIc : Integrable (fun w => Real.exp (c * u w)) (vectorBrownianMeasure m) :=
        exp_grid_shift_integrable R g l r a k j x c ⟨hc.le, hc1⟩ ih.1
      have he_bound : (∫ w, e w ∂vectorBrownianMeasure m) ≤
          Real.exp (Real.log (rowPartition R g x) + clockBudget R l) := by
        calc
          _ ≤ ∫ w, Real.exp (clockBudget R r) * Z w ∂vectorBrownianMeasure m := by
            apply integral_mono heI (hZI.const_mul _)
            intro w
            have he := Real.exp_le_exp.mpr (ih.1 (edgeField R l x w r))
            rwa [add_comm (Real.log _), Real.exp_add, Real.exp_log (rowPartition_pos _ _ _)] at he
          _ = _ := by
            rw [integral_const_mul, hZint, ← mul_assoc, ← Real.exp_add, ht,
              add_comm (Real.log _), Real.exp_add, Real.exp_log (rowPartition_pos _ _ _)]
      have hpow : Integrable ((fun y : ℝ => y ^ c) ∘ e) (vectorBrownianMeasure m) := by
        change Integrable (fun w => Real.exp (u w) ^ c) (vectorBrownianMeasure m)
        simpa only [← Real.exp_mul, mul_comm c] using heIc
      have hj := (Real.concaveOn_rpow hc.le hc1).le_map_integral
        (Real.continuous_rpow_const hc.le).continuousOn isClosed_Ici
        (.of_forall fun w => (Real.exp_pos (u w)).le) heI hpow
      rw [hV, div_le_iff₀ hc]
      apply (Real.log_le_iff_le_exp (integral_exp_pos heIc)).2
      rw [Real.exp_mul]
      refine (show (∫ w, Real.exp (c * u w) ∂vectorBrownianMeasure m) ≤
        (∫ w, e w ∂vectorBrownianMeasure m) ^ c by
        simpa only [e, ← Real.exp_mul, mul_comm c] using hj).trans ?_
      exact Real.rpow_le_rpow (integral_nonneg fun _ => (Real.exp_pos _).le) he_bound hc.le
    · intro x σ
      let u := fun w => gridPotential R g a k j (edgeField R l x w r)
      have hi : Integrable (fun w => Real.exp (c * u w)) (vectorBrownianMeasure m) :=
        exp_grid_shift_integrable R g l r a k j x c ⟨hc.le, hc1⟩ ih.1
      have h0 := edge_exponential R g l r x σ c
      have hlo := integral_mono h0.1 hi (fun w => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ih.2 _ σ) hc.le))
      rw [h0.2] at hlo
      rw [hV, le_div_iff₀ hc]
      have hh := Real.log_le_log (Real.exp_pos _) hlo
      rw [Real.log_exp] at hh
      nlinarith [mul_nonneg (sq_nonneg c) hv]

private theorem row_bounds (hL : RowLimitStatement) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (a : Level) (x : Fin m → ℝ)
    (σ : Configuration m) :
    rowEnergy R g x σ ≤ rowPotential R g a x ∧
    rowPotential R g a x ≤ Real.log (rowPartition R g x) + clockBudget R 0 := by
  have ht := (hL.1 m R hR).1 g a x
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    (fun k => (grid_bounds R hR g a (2^k) (2^k)).2 x σ), ?_⟩
  apply le_of_tendsto_of_tendsto' ht tendsto_const_nhds
  intro k
  refine (grid_bounds R hR g a (2^k) (2^k)).1 x |>.trans (add_le_add le_rfl ?_)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hh : (0 : Level) ≤ gridLevel a (2^k) (2^k) :=
    (gridLevel a (2^k) (2^k)).property.1
  exact Finset.sum_le_sum fun i _ =>
    sub_le_sub_left ((hR.2.2.2 i).2.1 hh) _

private theorem endpoint_field (D : Trial) (color : Fin 2) (a b : Level)
    (x : Fin ((D.N - 1) + 2) → ℝ) (w : VectorBrownianSample ((D.N - 1) + 2)) :
    edgeField (twoProbeRow D (endpointAxis color)) a x w b ∘ sourceRetainedSite D color =
      edgeField (physicalRow D) a (x ∘ sourceRetainedSite D color) (w ∘ sourceRetainedSite D color) b := by
  funext i
  have hClock (r : Level) :
      (twoProbeRow D (endpointAxis color)).clock (sourceRetainedSite D color i) r =
        (physicalRow D).clock i r := sourceEndpoint_retainedClock D color i r
  simp only [Function.comp_apply, edgeField, hClock]

private theorem extra_field (D : Trial) (color : Fin 2) (a b : Level)
    (x : Fin ((D.N - 1) + 2) → ℝ) (w : VectorBrownianSample ((D.N - 1) + 2)) :
    (fun _ : Fin 1 => edgeField (twoProbeRow D (endpointAxis color)) a x w b (extraSite D color)) =
      edgeField (extraRow D color) a (fun _ => x (extraSite D color))
        (fun _ => w (extraSite D color)) b :=
  rfl

private theorem endpoint_grid (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (hR : AdmissibleRow (twoProbeRow D (endpointAxis color)))
    (g : Couplings ((D.N - 1) + 2)) (a : Level) (k j : ℕ) (x : Fin ((D.N - 1) + 2) → ℝ) :
    gridPotential (twoProbeRow D (endpointAxis color)) g a k j x =
      gridPotential (physicalRow D) (g ∘ endpointEdges D color) a k j (x ∘ sourceRetainedSite D color) +
      gridPotential (extraRow D color) 0 a k j (fun _ => x (extraSite D color)) := by
  let R := twoProbeRow D (endpointAxis color)
  let A := physicalRow D
  let B := extraRow D color
  let g₀ := g ∘ endpointEdges D color
  change gridPotential R g a k j x =
    gridPotential A g₀ a k j (x ∘ sourceRetainedSite D color) +
      gridPotential B 0 a k j (fun _ => x (extraSite D color))
  induction j generalizing x with
  | zero =>
    simp only [gridPotential]
    rw [endpoint_partition D hN color g x]
    exact Real.log_mul
      (rowPartition_pos A g₀ (x ∘ sourceRetainedSite D color)).ne'
      (rowPartition_pos B 0 (fun _ => x (extraSite D color))).ne'
  | succ j ih =>
    let l := gridLevel a k (j+1)
    let r := gridLevel a k j
    let c := Paper.parisiCDF R.μ l
    have hc : 0 < c := hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 l.property.1)
    have hc1 : c ≤ 1 := Paper.parisiCDF_le_one _ _
    let f := fun w => Real.exp (c * gridPotential A g₀ a k j
      (edgeField A l (x ∘ sourceRetainedSite D color) w r))
    let b := fun w => Real.exp (c * gridPotential B 0 a k j
      (edgeField B l (fun _ => x (extraSite D color)) w r))
    let F := fun w => Real.exp (c * gridPotential R g a k j (edgeField R l x w r))
    have hu : F = (fun w : VectorBrownianSample D.N × VectorBrownianSample 1 => f w.1 * b w.2) ∘
        endpointSplit D hN color Paper.BrownianSample := by
      funext w
      simp only [F, f, b, Function.comp_apply, endpointSplit_apply,
        ih (edgeField R l x w r), endpoint_field D color, extra_field D color, mul_add, Real.exp_add, R]
      rfl
    have hsplit : (∫ w, F w ∂vectorBrownianMeasure ((D.N - 1) + 2)) =
        (∫ w, f w ∂vectorBrownianMeasure D.N) * ∫ w, b w ∂vectorBrownianMeasure 1 := by
      rw [hu]
      exact ((brownian_endpointSplit D hN color).integral_comp'
        (fun w => f w.1 * b w.2)).trans (integral_prod_mul f b)
    have hA := (endpoint_admissible D color hR).1
    have hB := (endpoint_admissible D color hR).2
    have hf : Integrable f (vectorBrownianMeasure D.N) :=
      exp_grid_shift_integrable A g₀ l r a k j _ c ⟨hc.le, hc1⟩ (grid_bounds A hA g₀ a k j).1
    have hb : Integrable b (vectorBrownianMeasure 1) :=
      exp_grid_shift_integrable B 0 l r a k j _ c ⟨hc.le, hc1⟩ (grid_bounds B hB 0 a k j).1
    change (if c = 0 then _ else Real.log (∫ w, F w ∂vectorBrownianMeasure _) / c) =
      (if c = 0 then _ else Real.log (∫ w, f w ∂vectorBrownianMeasure _) / c) +
        (if c = 0 then _ else Real.log (∫ w, b w ∂vectorBrownianMeasure _) / c)
    rw [ite_eq_right hc.ne', ite_eq_right hc.ne', ite_eq_right hc.ne', hsplit,
      Real.log_mul (integral_exp_pos hf).ne' (integral_exp_pos hb).ne', add_div]

private theorem endpoint_potential (hL : RowLimitStatement) (D : Trial) (hN : 2 ≤ D.N)
    (color : Fin 2) (hR : AdmissibleRow (twoProbeRow D (endpointAxis color)))
    (g : Couplings ((D.N - 1) + 2)) (a : Level) (x : Fin ((D.N - 1) + 2) → ℝ) :
    rowPotential (twoProbeRow D (endpointAxis color)) g a x =
      rowPotential (physicalRow D) (g ∘ endpointEdges D color) a (x ∘ sourceRetainedSite D color) +
      rowPotential (extraRow D color) 0 a (fun _ => x (extraSite D color)) := by
  have h := endpoint_admissible D color hR
  apply tendsto_nhds_unique ((hL.1 _ _ hR).1 g a x)
  exact (((hL.1 _ _ h.1).1 (g ∘ endpointEdges D color) a (x ∘ sourceRetainedSite D color)).add
    ((hL.1 _ _ h.2).1 0 a (fun _ => x (extraSite D color)))).congr
      (fun k => (endpoint_grid D hN color hR g a (2^k) (2^k) x).symm)

private theorem map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {p : Y → ℝ≥0∞} (hp : Measurable p) :
    (μ.withDensity (p ∘ f)).map f = (μ.map f).withDensity p := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hp hf]
  rfl

private theorem density_prod_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hg1 : IsProbabilityMeasure (ν.withDensity g)) :
    ((μ.prod ν).withDensity (fun z => f z.1 * g z.2)).map Prod.fst = μ.withDensity f := by
  have hg' : (∫⁻ y, g y ∂ν) = 1 := by
    have h := hg1.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, show Prod.fst ⁻¹' s = s ×ˢ (univ : Set Y) by ext; simp,
    ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable, hg', mul_one]

private theorem endpoint_root (hL : RowLimitStatement) (D : Trial) (hN : 2 ≤ D.N)
    (color : Fin 2) (hR : AdmissibleRow (twoProbeRow D (endpointAxis color))) :
    (rowRoot (twoProbeRow D (endpointAxis color))).map
      (fun g => g ∘ endpointEdges D color) = rowRoot (physicalRow D) := by
  let R := twoProbeRow D (endpointAxis color)
  let A := physicalRow D
  let B := extraRow D color
  let f := fun g : Couplings ((D.N - 1) + 2) => g ∘ endpointEdges D color
  let C := Real.exp (D.s * rowPotential B 0 0 0)
  let w := fun g => Real.exp (D.s * rowPotential A g 0 0)
  have h := couplings_endpointRestriction D color
  have hf0 : Measurable (fun g : Couplings D.N => (g, (0 : Level), (0 : Fin D.N → ℝ))) :=
    measurable_id.prodMk measurable_const
  have hw : Measurable w := (measurable_const.mul
    (((hL.1 _ _ (endpoint_admissible D color hR).1).2.1).comp hf0)).exp
  have htilt (g : Couplings ((D.N - 1) + 2)) :
      Real.exp (R.s * rowPotential R g 0 0) = w (f g) * C := by
    have hU : rowPotential R g 0 0 = rowPotential A (f g) 0 0 + rowPotential B 0 0 0 :=
      endpoint_potential hL D hN color hR g 0 0
    change Real.exp (D.s * rowPotential R g 0 0) = _
    rw [hU, mul_add, Real.exp_add]
  have hZ : rootNormalizer R = rootNormalizer A * C := by
    change (∫ g, Real.exp (R.s * rowPotential R g 0 0) ∂couplingLaw _) =
      (∫ g, w g ∂couplingLaw D.N) * C
    simp_rw [htilt, integral_mul_const]
    exact congrArg (fun r : ℝ => r * C) (h.hasLaw.integral_comp hw.aestronglyMeasurable)
  let p := fun g => ENNReal.ofReal (w g / rootNormalizer A)
  have hp : Measurable p := (hw.div_const _).ennreal_ofReal
  have hfun : (fun g => ENNReal.ofReal (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)) =
      p ∘ f := by
    funext g
    dsimp only [p, Function.comp_apply]
    rw [htilt, hZ, mul_div_mul_right _ _ (show C ≠ 0 from Real.exp_ne_zero _)]
  change (rowRoot R).map f = rowRoot A
  change ((couplingLaw _).withDensity (fun g => ENNReal.ofReal
    (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R))).map f =
      (couplingLaw D.N).withDensity p
  rw [hfun, map_density _ h.measurable hp, h.map_eq]

private theorem continuous_edge_path {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Continuous (fun b : Level => edgeField R a x w b) := by
  apply continuous_pi
  intro i
  exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp ((hR.2.2.2 i).2.2.choose_spec.continuous.sub continuous_const)))

private theorem row_path_integrable (hL : RowLimitStatement) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (a : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Integrable (fun r : Level => rowPotential R g r (edgeField R a x w r))
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  let p := fun r : Level => edgeField R a x w r
  have hp := continuous_edge_path R hR a x w
  let L := fun r => -rowEnergy R g (p r) (fun _ => false)
  let U := fun r => Real.log (rowPartition R g (p r)) + clockBudget R 0
  have hE (σ : Configuration m) : Continuous (fun r => rowEnergy R g (p r) σ) := by
    unfold rowEnergy
    exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hp).mul_const _).add continuous_const
  have hLU : Continuous (fun r => max (L r) (U r)) :=
    (hE _).neg.max (((continuous_finsetSum _ (fun σ _ => Real.continuous_exp.comp (hE σ))).log
      (fun r => (rowPartition_pos R g (p r)).ne')).add_const _)
  obtain ⟨C, hC⟩ := (isCompact_range hLU).bddAbove
  have hmeas : Measurable (fun r : Level => rowPotential R g r (p r)) :=
    ((hL.1 _ _ hR).2.1).comp (measurable_const.prodMk (measurable_id.prodMk hp.measurable))
  apply (integrable_const C).mono' hmeas.aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_eq_abs]
  have h := row_bounds hL R hR g r (p r) (fun _ => false)
  have hmax := hC (Set.mem_range_self r)
  exact abs_le.mpr ⟨by linarith [le_max_left (L r) (U r)], h.2.trans ((le_max_right _ _).trans hmax)⟩

private def edgeDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) -
    Paper.parisiCDF R.μ a * rowPotential R g a x -
    ∫ r in Ioo a b, rowPotential R g r (edgeField R a x w r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s))

private theorem measurable_edgeDensity (hL : RowLimitStatement) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (a b : Level) (x : Fin m → ℝ) :
    Measurable (edgeDensity R g a b x) := by
  have hE : Measurable (fun z : VectorBrownianSample m × Level => edgeField R a x z.1 z.2) :=
    (measurable_uncurry_of_continuous_of_measurable (continuous_edge_path R hR a x)
      (fun r => (measurable_edge_at R a r).comp (measurable_const.prodMk measurable_id))).comp
      measurable_swap
  have hU : Measurable (fun z : VectorBrownianSample m × Level =>
      rowPotential R g z.2 (edgeField R a x z.1 z.2)) :=
    ((hL.1 _ _ hR).2.1).comp (measurable_const.prodMk (measurable_snd.prodMk hE))
  unfold edgeDensity
  by_cases he : a = b
  · simp only [ite_eq_left he]
    exact measurable_const
  · simp only [ite_eq_right he]
    have hj := hU.stronglyMeasurable.integral_prod_right'
      (ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b))
    exact ((((hU.comp (measurable_id.prodMk measurable_const)).const_mul _).sub_const _).sub
      hj.measurable).exp.ennreal_ofReal

private theorem endpoint_edgeDensity (hL : RowLimitStatement) (D : Trial) (hN : 2 ≤ D.N)
    (color : Fin 2) (hR : AdmissibleRow (twoProbeRow D (endpointAxis color)))
    (g : Couplings ((D.N - 1) + 2)) (a b : Level) (x : Fin ((D.N - 1) + 2) → ℝ)
    (w : VectorBrownianSample ((D.N - 1) + 2)) :
    edgeDensity (twoProbeRow D (endpointAxis color)) g a b x w =
      edgeDensity (physicalRow D) (g ∘ endpointEdges D color) a b
        (x ∘ sourceRetainedSite D color) (w ∘ sourceRetainedSite D color) *
      edgeDensity (extraRow D color) 0 a b
        (fun _ => x (extraSite D color)) (fun _ => w (extraSite D color)) := by
  by_cases he : a = b
  · simp [edgeDensity, he]
  · let A := physicalRow D
    let B := extraRow D color
    let g₀ := g ∘ endpointEdges D color
    let x₀ := x ∘ sourceRetainedSite D color
    let x₁ : Fin 1 → ℝ := fun _ => x (extraSite D color)
    let w₀ := w ∘ sourceRetainedSite D color
    let w₁ : VectorBrownianSample 1 := fun _ => w (extraSite D color)
    have hadeq := endpoint_admissible D color hR
    let f := fun r => rowPotential A g₀ r (edgeField A a x₀ w₀ r)
    let j := fun r => rowPotential B 0 r (edgeField B a x₁ w₁ r)
    have hf : IntegrableOn f (Ioo a b) (freeMeasure D) :=
      (row_path_integrable hL A hadeq.1 g₀ a x₀ w₀).integrableOn
    have hj : IntegrableOn j (Ioo a b) (freeMeasure D) :=
      (row_path_integrable hL B hadeq.2 0 a x₁ w₁).integrableOn
    have hp (r : Level) :
        rowPotential (twoProbeRow D (endpointAxis color)) g r
          (edgeField (twoProbeRow D (endpointAxis color)) a x w r) = f r + j r := by
      rw [endpoint_potential hL D hN color hR, endpoint_field, extra_field]
    simp only [edgeDensity, ite_eq_right he]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp_rw [hp, endpoint_potential hL D hN color hR g a x]
    change ((D.profile.val : Measure Level).real (Iio b)) * (f b + j b) -
        cdf D a * (rowPotential A g₀ a x₀ + rowPotential B 0 a x₁) -
        (∫ r in Ioo a b, f r + j r ∂freeMeasure D) =
      ((D.profile.val : Measure Level).real (Iio b)) * f b -
        cdf D a * rowPotential A g₀ a x₀ - (∫ r in Ioo a b, f r ∂freeMeasure D) +
      (((D.profile.val : Measure Level).real (Iio b)) * j b -
        cdf D a * rowPotential B 0 a x₁ - (∫ r in Ioo a b, j r ∂freeMeasure D))
    rw [integral_add hf hj]
    ring

private theorem endpoint_edge (hL : RowLimitStatement) (hK : RowKernelStatement)
    (D : Trial) (hN : 2 ≤ D.N) (color : Fin 2)
    (hR : AdmissibleRow (twoProbeRow D (endpointAxis color)))
    (g : Couplings ((D.N - 1) + 2)) (a b : Level) (hab : a ≤ b) (x : Fin ((D.N - 1) + 2) → ℝ) :
    (freshEdge (twoProbeRow D (endpointAxis color)) g a b x).map
      (fun w => w ∘ sourceRetainedSite D color) =
    freshEdge (physicalRow D) (g ∘ endpointEdges D color) a b (x ∘ sourceRetainedSite D color) := by
  let e := endpointSplit D hN color Paper.BrownianSample
  let A := physicalRow D
  let B := extraRow D color
  let f := edgeDensity A (g ∘ endpointEdges D color) a b (x ∘ sourceRetainedSite D color)
  let j := edgeDensity B 0 a b (fun _ => x (extraSite D color))
  have had := endpoint_admissible D color hR
  have hf : Measurable f := measurable_edgeDensity hL _ had.1 _ _ _ _
  have hj : Measurable j := measurable_edgeDensity hL _ had.2 _ _ _ _
  have hj1 : IsProbabilityMeasure ((vectorBrownianMeasure 1).withDensity j) :=
    (hK _ _ had.2).2.2.2.2.1 _ _ _ _ hab
  have hD : edgeDensity (twoProbeRow D (endpointAxis color)) g a b x =
      (fun z => f z.1 * j z.2) ∘ e := by
    funext w
    rw [Function.comp_apply, endpointSplit_apply]
    exact endpoint_edgeDensity hL D hN color hR g a b x w
  change ((vectorBrownianMeasure _).withDensity (edgeDensity _ g a b x)).map (Prod.fst ∘ e) =
    (vectorBrownianMeasure _).withDensity f
  have hd : Measurable (fun z : VectorBrownianSample D.N × VectorBrownianSample 1 =>
      f z.1 * j z.2) := (hf.comp measurable_fst).mul (hj.comp measurable_snd)
  rw [← Measure.map_map measurable_fst e.measurable, hD,
    map_density _ e.measurable hd,
    (brownian_endpointSplit D hN color).map_eq, density_prod_fst _ _ hf hj hj1]

theorem physicalSourceSpectatorRootV3_of_rowLimit
    (hL : RowLimitStatement) : PhysicalSourceSpectatorRootV3Statement := by
  intro D K tag hD color
  exact endpoint_root hL D hD.2.1 color
    ((hL.2 D K tag hD.2.1 hD.2.2).1 _)

theorem physicalSourceSpectatorKernelsV3_of_rowLaws
    (hL : RowLimitStatement) (hK : RowKernelStatement) : PhysicalSourceSpectatorKernelsV3Statement := by
  intro D K tag hD color g x
  have hR : AdmissibleRow (sourceEndpointRow D color) :=
    (hL.2 D K tag hD.2.1 hD.2.2).1 _
  exact ⟨endpoint_gibbs D hD.2.1 color hK g x hR,
    fun a b hab => endpoint_edge hL hK D hD.2.1 color hR g a b hab x⟩

end SKUpper
