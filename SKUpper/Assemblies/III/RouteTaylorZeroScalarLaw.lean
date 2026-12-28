module
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import SKUpper.Definitions.Local.III.ActiveRow
import all SKUpper.W.K_III_2_3_scalar_b8f4401cb671.Main
import HexagonPaper.VariableScalarClockJoint
import SKUpper.Marked.ContinuationAnalytic
import SKUpper.Marked.PotentialComparisonLimit
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open FiniteTerminalGenealogy
open SKUpper.W.K_III_2_3_scalar_b8f4401cb671
open scoped ENNReal NNReal

namespace SKUpper.Route

private theorem probe_bond (D : Trial) (color : Fin 2) (g : Couplings ((D.N - 1) + 2))
    (e : Edge ((D.N - 1) + 2))
    (he : e.val.1 = probeSite D color ∨ e.val.2 = probeSite D color) :
    Real.sqrt ((twoProbeRow D (sourceFace 0 0)).bondVar e) * g e +
      (twoProbeRow D (sourceFace 0 0)).bondShift e = 0 := by
  have hle : ¬ e.val.2.val < D.N - 1 := by
    rcases he with h | h
    · have hh := congrArg Fin.val h
      have he' := e.property
      change e.val.1.val < e.val.2.val at he'
      change e.val.1.val = D.N - 1 + color.val at hh
      omega
    · have hh := congrArg Fin.val h
      change e.val.2.val = D.N - 1 + color.val at hh
      omega
  simp [twoProbeRow, hle, zero_face]

private theorem probe_clock (D : Trial) (color : Fin 2) (q : Level) :
    (twoProbeRow D (sourceFace 0 0)).clock (probeSite D color) q =
      fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q := by
  have h : ¬ (probeSite D color).val < D.N - 1 := by
    change ¬ D.N - 1 + color.val < D.N - 1
    omega
  simp [twoProbeRow, h, zero_face]

private theorem imageProfile_eq_clock (D : Trial) (τ : Level ≃o Level)
    (hτ : ∀ q, τ q = varianceMap D q) :
    imageProfile D = HexagonPaper.scalarClockMeasure τ D.profile.val := by
  unfold imageProfile HexagonPaper.scalarClockMeasure
  rw [funext hτ]

private theorem imageProfile_free_eq_clock (D : Trial) (τ : Level ≃o Level)
    (hμ : imageProfile D = HexagonPaper.scalarClockMeasure τ D.profile.val) :
    parisiFreeMeasure (imageProfile D) D.s = (freeMeasure D).map τ := by
  let root : Measure Level := ENNReal.ofReal D.s • Measure.dirac zeroOverlap
  have : IsFiniteMeasure root := by
    constructor
    simp [root, Measure.smul_apply, ENNReal.ofReal_lt_top]
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hτ : Measurable τ := τ.continuous.measurable
  have hroot : root.map τ = root := by
    simp only [root, Measure.map_smul _ hτ.aemeasurable, Measure.map_dirac' hτ,
      HexagonPaper.scalarClock_zero]
  have hsum : root + (freeMeasure D).map τ = (imageProfile D : Measure Level) := by
    rw [← hroot, ← Measure.map_add _ _ hτ]
    change (ENNReal.ofReal D.s • Measure.dirac zeroOverlap +
      parisiFreeMeasure D.profile.val D.s).map τ = _
    rw [root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property, hμ]
    exact (ProbabilityMeasure.toMeasure_map D.profile.val).symm
  have hf : imageProfile D ∈ scalarFloor D.s := by
    rw [hμ]
    exact HexagonPaper.scalarClockMeasure_floor τ D.profile.val D.s D.profile.property
  rw [parisiFreeMeasure_eq_sub _ _ hs hf, ← hsum, add_comm, Measure.add_sub_cancel]

private theorem scalar_retimed_edge (D : Trial) (S : CascadeRow 1)
    (hS : AdmissibleRow S) (hA : AdmissibleRow (responseScalarRow D))
    (τ : Level ≃o Level) (hτ : ∀ q, τ q = varianceMap D q)
    (hspeed : 0 < scalarSpeed D) (hSμ : S.μ = D.profile.val) (hSs : S.s = D.s)
    (hclock : ∀ j q, S.clock j q = scalarSpeed D * (τ q : ℝ))
    (hcont : RowPotentialJointContinuityStatement) (a b : Level) (x : Fin 1 → ℝ) :
    freshEdge S 0 a b x = freshEdge (responseScalarRow D) 0 (τ a) (τ b) x := by
  let A := responseScalarRow D
  let β := Real.sqrt (scalarSpeed D)
  have hβ : 0 < β := Real.sqrt_pos.mpr hspeed
  have hβsq : β ^ 2 = scalarSpeed D := Real.sq_sqrt hspeed.le
  have hμ := imageProfile_eq_clock D τ hτ
  have hASμ : A.μ = HexagonPaper.scalarClockMeasure τ S.μ := by
    change imageProfile D = _
    rw [hSμ, hμ]
  have hfield (q : Level) (w : VectorBrownianSample 1) :
      edgeField S a x w q = edgeField A (τ a) x w (τ q) := by
    funext j
    simp only [edgeField, hclock, A, responseScalarRow]
  have hU (q : Level) (y : Fin 1 → ℝ) : rowPotential S 0 q y = rowPotential A 0 (τ q) y := by
    rw [scalar_potential_transport S hS (hSs ▸ D.floorRange) τ β hβ
      (fun j r => by rw [hclock, hβsq]),
      scalar_potential_transport A hA D.floorRange (OrderIso.refl _) β hβ
        (fun _ _ => by simp [A, responseScalarRow, hβsq])]
    simp only [HexagonPaper.scalarClockPotential, HexagonPaper.scalarClockMeasure,
      OrderIso.refl_apply]
    have hId : A.μ.map id = A.μ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
    rw [show ((⇑(OrderIso.refl Level)) : Level → Level) = id from rfl, hId]
    rw [hASμ, HexagonPaper.scalarClockMeasure]
  have hleft : (A.μ : Measure Level).real (Iio (τ b)) = (S.μ : Measure Level).real (Iio b) := by
    have hset : τ ⁻¹' Iio (τ b) = Iio b := by
      ext r
      exact τ.lt_iff_lt
    unfold Measure.real
    rw [hASμ, HexagonPaper.scalarClockMeasure, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply τ.continuous.measurable measurableSet_Iio, hset]
  have hright : Paper.parisiCDF A.μ (τ a) = Paper.parisiCDF S.μ a := by
    rw [hASμ, HexagonPaper.scalarClockMeasure_cdf]
  have hfree : parisiFreeMeasure A.μ A.s = (parisiFreeMeasure S.μ S.s).map τ := by
    rw [hSμ, hSs]
    exact imageProfile_free_eq_clock D τ hμ
  have hset : τ ⁻¹' Ioo (τ a) (τ b) = Ioo a b := by
    ext r
    exact and_congr τ.lt_iff_lt τ.lt_iff_lt
  have heq : (τ a = τ b) = (a = b) := propext τ.injective.eq_iff
  change freshEdge S 0 a b x = freshEdge A 0 (τ a) (τ b) x
  dsimp only [freshEdge]
  apply congrArg ((vectorBrownianMeasure 1).withDensity)
  funext w
  simp only [hleft, hright, hU, hfield, heq]
  rw [hfree, Measure.restrict_map τ.continuous.measurable measurableSet_Ioo, hset]
  have hf : Measurable (fun q => edgeField A (τ a) x w q) :=
    (SKUpper.measurable_edgeField A (fun j => (hA.2.2.2 j).2.1.measurable)).comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
  have hm : Measurable (fun q => rowPotential A 0 q (edgeField A (τ a) x w q)) :=
    (hcont 1 A hA 0).measurable.comp (measurable_id.prodMk hf)
  rw [integral_map τ.continuous.measurable.aemeasurable hm.aestronglyMeasurable]

def probeRecords {n : ℕ} (i : Fin (n + 1)) : {d : ℕ} →
    (T : FiniteTerminalGenealogy d) →
    Records (VectorBrownianSample (n + 1)) (Configuration (n + 1)) T →
    Records (VectorBrownianSample 1) (Configuration 1) T
  | _, .leaf => fun σ _ => σ i
  | _, .advance T => Prod.map (fun w _ => w i) (probeRecords i T)
  | _, .fork T U => Prod.map (probeRecords i T) (probeRecords i U)

private theorem measurable_probeRecords {n d : ℕ} (i : Fin (n + 1))
    (T : FiniteTerminalGenealogy d) : Measurable (probeRecords i T) := by
  induction T with
  | leaf => exact measurable_of_finite _
  | advance T ih => exact (Measurable.of_eval fun _ => measurable_pi_apply i).prodMap ih
  | fork T U ihT ihU => exact ihT.prodMap ihU

private theorem probeRecords_spin {n d : ℕ} (i : Fin (n + 1))
    (T : FiniteTerminalGenealogy d) (a : SpinAddress T)
    (z : Records (VectorBrownianSample (n + 1)) (Configuration (n + 1)) T) :
    spinAt (E := VectorBrownianSample 1) a (probeRecords i T z) 0 =
      spinAt (E := VectorBrownianSample (n + 1)) a z i := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih a z.2
  | fork T U ihT ihU =>
    cases a with
    | inl a => exact ihT a z.1
    | inr a => exact ihU a z.2

private theorem probe_continuation {n : ℕ} (R : CascadeRow (n + 1)) (A : CascadeRow 1)
    (q r : ℕ → Level) (hq : Antitone q) (i : Fin (n + 1))
    (hR : Marked.RecordKernelsOn R q) (hA : Marked.RecordKernelsOn A r)
    (hc : ∀ d, R.clock i (q d) = A.clock 0 (r d))
    (hG : ∀ g x, (rowGibbs R g x).map (fun σ _ => σ i) = rowGibbs A 0 (fun _ => x i))
    (hE : ∀ g x d, q (d + 1) ≤ q d →
      (freshEdge R g (q (d + 1)) (q d) x).map (fun w _ => w i) =
        freshEdge A 0 (r (d + 1)) (r d) (fun _ => x i))
    {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings (n + 1)) (x : Fin (n + 1) → ℝ) :
    (treeContinuation R g q T x).map (probeRecords i T) =
      treeContinuation A 0 r T (fun _ => x i) := by
  induction T generalizing x with
  | leaf => exact hG g x
  | fork T U ihT ihU =>
    have := (hR T).2 g x
    have := (hR U).2 g x
    simp only [treeContinuation, probeRecords]
    rw [← Measure.map_prod_map _ _ (measurable_probeRecords i T) (measurable_probeRecords i U),
      ihT, ihU]
  | @advance d T ih =>
    let f := fun (w : VectorBrownianSample (n + 1)) (_ : Fin 1) => w i
    let F := fun w => treeContinuation R g q T (edgeField R (q (d + 1)) x w (q d))
    let G := fun w => treeContinuation A 0 r T (edgeField A (r (d + 1)) (fun _ => x i) w (r d))
    have hF : Measurable F := (hR T).1.comp (measurable_const.prodMk
      ((measurable_edgeField_fixed R (q (d + 1)) (q d)).comp
        (measurable_const.prodMk measurable_id)))
    have hG' : Measurable G := (hA T).1.comp (measurable_const.prodMk
      ((measurable_edgeField_fixed A (r (d + 1)) (r d)).comp
        (measurable_const.prodMk measurable_id)))
    have hh (w) : (F w).map (probeRecords i T) = G (f w) := by
      dsimp only [F, G]
      rw [ih]
      congr 1
      funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      simp only [hj, edgeField, f, hc]
    simp only [treeContinuation, probeRecords]
    rw [map_bind_record _ F G f _ (Measurable.of_eval fun _ => measurable_pi_apply i)
      (measurable_probeRecords i T) hF hG' (fun _ => (hR T).2 _ _)
      (fun _ => (hA T).2 _ _) hh, hE g x d (hq (Nat.le_succ d))]

private theorem scalar_root_map {n : ℕ} (R : CascadeRow n) (A : CascadeRow 1)
    (hR : IsProbabilityMeasure (rowRoot R)) (hA : IsProbabilityMeasure (rowRoot A)) :
    (rowRoot R).map (fun _ => (0 : Couplings 1)) = rowRoot A := by
  have : IsEmpty (Edge 1) := ⟨fun e =>
    (lt_irrefl e.val.1) ((Subsingleton.elim e.val.2 e.val.1) ▸ e.property)⟩
  have : Subsingleton (Couplings 1) := ⟨fun f g => funext fun e => isEmptyElim e⟩
  have h (g : Couplings 1) : g = 0 := Subsingleton.elim _ _
  rw [Measure.map_const, measure_univ, one_smul]
  conv_rhs => rw [← Measure.map_id (μ := rowRoot A)]
  rw [show (id : Couplings 1 → Couplings 1) = fun _ => 0 from funext h,
    Measure.map_const, measure_univ, one_smul]

private theorem probe_scalar_rowGibbs {n : ℕ} (R : CascadeRow (n + 1))
    (A : CascadeRow 1) (i : Fin (n + 1)) (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (x : Fin (n + 1) → ℝ) :
    (rowGibbs R g x).map (fun σ _ => σ i) = rowGibbs A 0 (fun _ => x i) := by
  let f : Bool → Configuration 1 := fun b _ => b
  have hf : Measurable f := measurable_of_finite _
  change (rowGibbs R g x).map (f ∘ fun σ => σ i) = _
  rw [← Measure.map_map hf (measurable_pi_apply i), gibbs_scalar_map R i g hbond x,
    ← scalar_gibbs_map A (fun _ => x i), Measure.map_map hf (measurable_pi_apply (0 : Fin 1))]
  rw [show (f ∘ fun σ : Configuration 1 => σ 0) = id from
    funext fun σ => funext fun j => congrArg σ (Subsingleton.elim 0 j), Measure.map_id]

theorem zeroProbeRecord_law {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {k : ℕ} (G : OriginalTree k) (color : Fin 2) :
    (rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree).map
      (Prod.map (fun _ => (0 : Couplings 1)) (probeRecords (probeSite D color) G.tree)) =
      rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree := by
  have variance := Marked.trialVarianceTransportV4
  have continuousPotential := Marked.rowPotentialJointContinuity
  let R := twoProbeRow D (sourceFace 0 0)
  let i := probeSite D color
  let A := responseScalarRow D
  let S := scalarRow R i
  have hR : AdmissibleRow R :=
    (concreteClockAdmissibility_of_varianceMapTransport variance D K tag domain.2.1 domain.2.2).1 _
  obtain ⟨hspeed, τ, hτ, hclock⟩ := scalar_trial_clock variance D K tag domain.2.2
  have hS : AdmissibleRow S := scalarRow_admissible hR i
  have hA : AdmissibleRow A := by
    refine ⟨hR.1, ?_, fun _ => le_rfl, fun j => ⟨?_, ?_, ?_⟩⟩
    · change imageProfile D ∈ scalarFloor D.s
      rw [imageProfile_eq_clock D τ hτ]
      exact HexagonPaper.scalarClockMeasure_floor τ D.profile.val D.s D.profile.property
    · simp [A, responseScalarRow]
    · exact fun p q hpq => mul_le_mul_of_nonneg_left hpq hspeed.le
    · exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp (LipschitzWith.subtype_val _)⟩
  have hSc (j : Fin 1) (q : Level) : S.clock j q = scalarSpeed D * (τ q : ℝ) :=
    (probe_clock D color q).trans (hclock q)
  have hlim := rowLimit_of_retainedPotentials_and_varianceMap
    Marked.retainedDyadicPotentialLocalUniform variance
  have hedge := freshEdgeNormalization_of_retainedPotentials
    Marked.retainedDyadicPotentialLocalUniform continuousPotential
  have hk := rowKernel_of_rowLimit_and_edgeNormalization hlim hedge
  let q := G.level
  let r := τ ∘ G.level
  have hq := G.schedule.1
  have hr : Antitone r := τ.monotone.comp_antitone hq
  have hr₀ : r 0 = 1 := by simp only [r, Function.comp_apply, G.schedule.2.1,
    HexagonPaper.scalarClock_one]
  have hRq : Marked.RecordKernelsOn R q :=
    Marked.recordKernelsOn_of_rowKernel R q hk hR G.schedule.2.1 hq
  have hAr : Marked.RecordKernelsOn A r :=
    Marked.recordKernelsOn_of_rowKernel A r hk hA hr₀ hr
  have hκ (g : Couplings ((D.N - 1) + 2)) :
      (treeContinuation R g q G.tree 0).map (probeRecords i G.tree) =
        treeContinuation A 0 r G.tree 0 := by
    apply probe_continuation R A q r hq i hRq hAr (fun d => hSc 0 (q d))
    · exact fun g x => probe_scalar_rowGibbs R A i g (probe_bond D color g) x
    · intro g x d hd
      exact (freshEdge_scalar_map continuousPotential hk R hR i g (probe_bond D color g)
        (q (d + 1)) (q d) hd x).trans
        (scalar_retimed_edge D S hS hA τ hτ hspeed rfl rfl hSc continuousPotential _ _ _)
  let F := fun g => treeContinuation R g q G.tree 0
  let B := fun v => treeContinuation A v r G.tree 0
  have hF : Measurable F := (hRq G.tree).1.comp (measurable_id.prodMk measurable_const)
  have hB : Measurable B := (hAr G.tree).1.comp (measurable_id.prodMk measurable_const)
  rw [← funext hτ]
  change (rawLaw R q G.tree).map (Prod.map (fun _ => 0) (probeRecords i G.tree)) = rawLaw A r G.tree
  rw [rawLaw, rawLaw, map_bind_record _ F B _ _ measurable_const (measurable_probeRecords i G.tree)
    hF hB (fun _ => (hRq G.tree).2 _ _) (fun _ => (hAr G.tree).2 _ _) hκ,
    scalar_root_map R A (hk _ R hR).1 (hk _ A hA).1]

theorem zeroProbeTerminal_law {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {k : ℕ} (G : OriginalTree k) (color : Fin 2) :
    (rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree).map (fun z j =>
      spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (S := SourceSpin D)
        (G.labels j) z.2 (probeSite D color)) =
    (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map (fun z j =>
      spinAt (E := VectorBrownianSample 1) (S := Configuration 1) (G.labels j) z.2 0) := by
  let f := Prod.map (fun _ : Couplings ((D.N - 1) + 2) => (0 : Couplings 1))
    (probeRecords (probeSite D color) G.tree)
  have hf : Measurable f := measurable_const.prodMap (measurable_probeRecords _ G.tree)
  let read := fun (z : Couplings 1 × Records (VectorBrownianSample 1) (Configuration 1) G.tree)
    (j : Fin k) => spinAt (E := VectorBrownianSample 1) (G.labels j) z.2 0
  have hread : Measurable read := Measurable.of_eval fun j => (measurable_pi_apply (0 : Fin 1)).comp
    ((measurable_observationLeafSpin G.tree (G.labels j)).comp measurable_snd)
  rw [← zeroProbeRecord_law domain G color,
    Measure.map_map hread hf]
  congr 1
  funext z j
  exact (probeRecords_spin (probeSite D color) G.tree (G.labels j) z.2).symm

end SKUpper.Route
