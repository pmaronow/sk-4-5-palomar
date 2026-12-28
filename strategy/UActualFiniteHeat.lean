module
public import UActualClockPrice
public import UActualNumerator
public import UActualRootHeat
import all SKUpper.MarkedAdapters.FiniteSignedGaussianMapsV4
import all SKUpper.MarkedAdapters.FiniteSignedCascadeRegularityV4
import all SKUpper.MarkedAdapters.FiniteIncidentAtomHeatV5
import all SKUpper.MarkedAdapters.FiniteSourceAtomDiagonalV5
import all SKUpper.MarkedAdapters.FiniteProfileRegularityV4
import all SKUpper.Route.Marked.ClockWholeProductHeat
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper
  FiniteTerminalGenealogy FiniteCascadeGenealogy SKUpper SKUpper.Marked SKUpper.Marked.IncidentSpatial
  SKUpper.Marked.FiveScore SKUpper.Marked.ClockRetained SKUpper.Route.MarkedHeat SpinGlass.AT
open scoped Topology ContDiff NNReal ENNReal Classical BigOperators

namespace SKSharp
noncomputable section

open private signedIncrement contDiff_signedIncrement exists_symmetric_interval_of_closed_subset
  contDiffOn_diagonalGaussianMap from SKUpper.MarkedAdapters.FiniteSignedGaussianMapsV4
open private logPartition_param_expSmooth sourceSignedProbeAmplitude_contDiffOn expSmooth_restrict from
  SKUpper.MarkedAdapters.FiniteSignedCascadeRegularityV4
open private finiteAtom_weightedHeatBounds finiteIncidentAtom_trace_eq_heat finiteIncidentAtom_value_eq_heat
  from SKUpper.MarkedAdapters.FiniteIncidentAtomHeatV5
open private atomAmplitudeProduct finiteIncidentGaussianAtom_eq_amplitudes incidentOnlyRow_split_clock
  from SKUpper.MarkedAdapters.FiniteSourceAtomDiagonalV5
open private expSmooth_movingCascade from SKUpper.Route.Marked.ClockWholeProductHeat
open private profileMoment_eq_sum_atomsV4 from SKUpper.MarkedAdapters.FiniteProfileRegularityV4

set_option maxHeartbeats 1950000
set_option backward.isDefEq.respectTransparency false

private theorem actualStrictMono_sourceAxisClockV4 (D : Trial) (hClock : VarianceClockGeometry D) (ζ : SourceParameters) (i : Fin ((D.N-1)+2)) :
    StrictMono ((twoProbeRow D ζ).clock i) := by
  have hρ := hClock.1.1
  have hp : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hm := (actualExtendedMean_regular D hClock).1
  intro a b hab
  have hf : fieldSpeed D.β D.ρ * (a : ℝ) < fieldSpeed D.β D.ρ * (b : ℝ) :=
    mul_lt_mul_of_pos_left hab hp
  have hprobe (z : Level) :
      fieldSpeed D.β D.ρ * (a : ℝ) + (1-(z:ℝ))*incidentVariance D*extendedMean D a <
      fieldSpeed D.β D.ρ * (b : ℝ) + (1-(z:ℝ))*incidentVariance D*extendedMean D b :=
    add_lt_add_of_lt_of_le hf (mul_le_mul_of_nonneg_left (hm hab.le)
      (mul_nonneg (sub_nonneg.mpr z.property.2) (incidentVariance_nonneg D)))
  dsimp only [twoProbeRow]
  split_ifs
  all_goals first | simpa using hf | exact hprobe (ζ 0) | exact hprobe (ζ 1)

private theorem actualFiniteProfileSignedFieldMaps_smoothV4 (D : Trial) (hClock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2) {k : ℕ} (G : OriginalTree k) :
    ∃ r > 1, ∀ j < G.depth, ContDiffOn ℝ ∞
      (sourceSignedFieldMapV4 D ζ color (G.level (j+1)) (G.level j)) (Ioo (-r) r) := by
  let m := (D.N-1)+2
  let v := fun (j : Fin G.depth) (i : Fin m) =>
    signedIncrement D ζ color (G.level (j.1+1)) (G.level j.1) i
  let U := ⋂ j : Fin G.depth, ⋂ i : Fin m,
    if G.level (j.1+1) = G.level j.1 then univ else {t : ℝ | 0 < v j i t}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (contDiff_signedIncrement D ζ color _ _ i 0).continuous
  have hpos (j : Fin G.depth) (i : Fin m) (h : G.level (j.1+1) < G.level j.1)
      (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < v j i t := by
    have h₀ := sub_pos.mpr (actualStrictMono_sourceAxisClockV4 D hClock (sourceAxis ζ color 0) i h)
    have h₁ := sub_pos.mpr (actualStrictMono_sourceAxisClockV4 D hClock (sourceAxis ζ color 1) i h)
    have hsq : t^2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 (abs_le.mpr ht)
    change 0 < (1-t^2) * _ + t^2 * _
    by_cases hz : t = 0
    · simpa [hz] using h₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hsq) h₀.le)
        (mul_pos (sq_pos_of_ne_zero hz) h₁)
  have hsub : Icc (-1 : ℝ) 1 ⊆ U := by
    intro t ht
    refine mem_iInter.mpr fun j => mem_iInter.mpr fun i => ?_
    by_cases h : G.level (j.1+1) = G.level j.1
    · simp [h]
    · simp only [ite_eq_right h,mem_ofPred_eq]
      exact hpos j i (lt_of_le_of_ne (G.schedule.1 (Nat.le_succ _)) h) t ht
  obtain ⟨r,hr,hrU⟩ := exists_symmetric_interval_of_closed_subset hU hsub
  refine ⟨r,hr,fun j hj => ?_⟩
  let J : Fin G.depth := ⟨j,hj⟩
  let a := G.level (j+1)
  let b := G.level j
  have hcoord (i : Fin m) : ContDiffOn ℝ ∞ (fun t => Real.sqrt ((v J i t).toNNReal : ℝ)) (Ioo (-r) r) := by
    by_cases h : a = b
    · have hz : (fun t : ℝ => Real.sqrt ((v J i t).toNNReal : ℝ)) = fun _ => 0 := by
        funext t
        simp [v,signedIncrement,J,show G.level (j+1) = G.level j from h]
      rw [hz]
      exact contDiffOn_const
    · have hp (t : ℝ) (ht : t ∈ Ioo (-r) r) : 0 < v J i t := by
        have hh := mem_iInter.mp (mem_iInter.mp (hrU ht) J) i
        have hne : G.level (j+1) ≠ G.level j := h
        simpa only [J,ite_eq_right hne,mem_ofPred_eq] using hh
      have hC : ContDiffOn ℝ ∞ (fun t => Real.sqrt (v J i t)) (Ioo (-r) r) :=
        (contDiff_signedIncrement D ζ color a b i ∞).contDiffOn.sqrt (fun t ht => (hp t ht).ne')
      apply hC.congr
      intro t ht
      rw [Real.coe_toNNReal _ (hp t ht).le]
  have hdiag := contDiffOn_diagonalGaussianMap (v J) (Ioo (-r) r) ∞ hcoord
  change ContDiffOn ℝ ∞ (fun t => (rowGaussianEnergy m).comp
    (rowGaussianDiagonal (fun i => (v J i t).toNNReal))) (Ioo (-r) r)
  exact ((ContinuousLinearMap.compL ℝ (QuantitativePaper.Field m) (QuantitativePaper.Field m)
    (FiniteStateField (SourceSpin D))) (rowGaussianEnergy m)).contDiff.comp_contDiffOn hdiag

private theorem actualFiniteSignedCascade_exponentialSmoothV4 (D : Trial) (hClock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (G : OriginalTree k) (V : SourceSpin D → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) :
    ∃ r > 1, ∀ j ≤ G.depth, ExponentialSmoothOn
      (fun p : ℝ × FiniteStateField (SourceSpin D) => finiteStateGaussianTerminalCascade V a
        (fun l => sourceSignedFieldMapV4 D ζ color (G.level (l+1)) (G.level l) p.1) j p.2)
        (Ioo (-r) r ×ˢ univ) := by
  let E := FiniteStateField (SourceSpin D)
  let L := fun t l => sourceSignedFieldMapV4 D ζ color (G.level (l+1)) (G.level l) t
  let F := fun j t => finiteStateGaussianTerminalCascade V a (L t) j
  obtain ⟨r,hR,hLs⟩ := actualFiniteProfileSignedFieldMaps_smoothV4 D hClock ζ color G
  have hLip (j : ℕ) (t : ℝ) : LipschitzWith 1 (F j t) :=
    finiteStateGaussianTerminalCascade_lipschitz V a (fun l => (ha l).le) (L t) j
  have hBound (d : ℕ) (hd : d ≤ G.depth) :
      ∃ R > 1, ∀ j ≤ d, ExponentialSmoothOn (Function.uncurry (F j)) (Ioo (-R) R ×ˢ univ) := by
    induction d with
    | zero =>
      refine ⟨2,by norm_num,fun j hj => ?_⟩
      have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact logPartition_param_expSmooth V _
    | succ j hprev =>
      obtain ⟨R,hR',hPrev⟩ := hprev (Nat.le_of_succ_le hd)
      let r₁ := (1+min R r)/2
      let r₂ := (1+r₁)/2
      have hm : 1 < min R r := lt_min hR' hR
      have hr₁ : 1 < r₁ := by dsimp [r₁]; linarith
      have h₁ : r₁ < min R r := by dsimp [r₁]; linarith
      have hr₂ : 1 < r₂ := by dsimp [r₂]; linarith
      have h₂ : r₂ < r₁ := by dsimp [r₂]; linarith
      have hcrop₁ : Icc (-r₁) r₁ ⊆ Ioo (-min R r) (min R r) := by
        intro x hx
        exact ⟨by linarith [hx.1],lt_of_le_of_lt hx.2 h₁⟩
      have hcrop₂ : Icc (-r₂) r₂ ⊆ Ioo (-r₁) r₁ := by
        intro x hx
        exact ⟨by linarith [hx.1],lt_of_le_of_lt hx.2 h₂⟩
      have hI₁ : Ioo (-min R r) (min R r) ⊆ Ioo (-R) R :=
        Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
      have hI₂ : Ioo (-min R r) (min R r) ⊆ Ioo (-r) r :=
        Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
      let ℓ := sourceSignedProbeFieldAmplitudeV4 D ζ color (G.level (j+1)) (G.level j)
      let A := sourceProbeFieldDirectionV4 D color
      let B := sourceFixedFieldMapV4 D ζ color (G.level (j+1)) (G.level j)
      let F₁ := fun t => finiteStateGaussianStep (a j) (ℓ t • A) (F j t)
      have hℓ : ContDiffOn ℝ ∞ ℓ (Ioo (-min R r) (min R r)) :=
        sourceSignedProbeAmplitude_contDiffOn D ζ color _ _ _
          ((hLs j (Nat.lt_of_succ_le hd)).mono hI₂)
      have hPrevOn := expSmooth_restrict (hPrev j le_rfl)
        (fun p hp => ⟨hI₁ hp.1,mem_univ _⟩ :
          (Ioo (-min R r) (min R r) ×ˢ (univ:Set E)) ⊆ Ioo (-R) R ×ˢ univ)
      have hInner : ExponentialSmoothOn (Function.uncurry F₁) (Ioo (-r₁) r₁ ×ˢ univ) :=
        finiteGaussianScalarAmplitudeCell_smoothV4 (F j) _ isOpen_Ioo hPrevOn (hLip j)
          (a j) (ha j) A ℓ hℓ (-r₁) r₁ hcrop₁
      have hLip₁ (t : ℝ) : LipschitzWith 1 (F₁ t) :=
        finiteStateGaussianStep_lipschitz _ (hLip j t) _ (ha j).le _
      have hOuter := finiteGaussianScalarAmplitudeCell_smoothV4 F₁ _ isOpen_Ioo hInner hLip₁
        (a j) (ha j) B (fun _ => 1) contDiffOn_const (-r₂) r₂ hcrop₂
      refine ⟨r₂,hr₂,fun i hi => ?_⟩
      rcases lt_or_eq_of_le hi with hlt | rfl
      · apply expSmooth_restrict (hPrev i (Nat.lt_succ_iff.mp hlt))
        intro p hp
        exact ⟨hI₁ (hcrop₁ (Ioo_subset_Icc_self (hcrop₂ (Ioo_subset_Icc_self hp.1)))),mem_univ _⟩
      · apply hOuter.congr
        intro p hp
        filter_upwards with y
        simp only [one_smul]
        exact (sourceSignedFieldStep_eq_rankOneSplitV4 D ζ color _ _ y.1 (a j)
          (F j y.1) (hLip j y.1) y.2).symm
  exact hBound G.depth le_rfl

private theorem actualFiniteIncidentAtomHeatV5 (D : Trial) (hClock : VarianceClockGeometry D) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (finiteIncidentAtomNumeratorV5 D H ζ color σ j)
      (finiteIncidentAtomTraceV5 D H ζ color σ j t) (Icc 0 1) t := by
  let M := sourceMesh H.original
  let R := fun u => M.row (incidentOnlyRow D ζ color u) j
  let G := M.tree H.original j
  let P := sourceSpinAtomV4 D σ
  have hr (u : ℝ) : AdmissibleRow (R u) := admissible_rounded _
    (actualPartialRows_admissible .incident D hClock ζ color u) M j
  have hD := hasDerivWithinAt_selected_heat (incidentMask D color) (weightedTreeTest D (R 1) G P)
    (finiteAtom_weightedHeatBounds D (R 1) (hr 1) G σ) ht
  rw [finiteIncidentAtom_trace_eq_heat D H ζ color σ j ht (hr t) (hr 1)] at hD
  exact hD.congr_of_mem (fun u hu => (finiteIncidentAtom_value_eq_heat D H ζ color σ j hu (hr u)).symm) ht

private theorem actualFiniteSourceAtomDerivative_of_clockV5 (D : Trial) (hClock : VarianceClockGeometry D) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) {x c : ℝ} (hx : x ∈ Ioo 0 1)
    (clock : HasDerivWithinAt (fun y =>
      let M := sourceMesh H.original
      let R := M.row (compensatingOnlyRow D (sourceAxis ζ color x) color y) j
      rootNormalizer R * rowTestValue D R (M.tree H.original j) (sourceSpinAtomV4 D σ)) c (Icc 0 1) x) :
    HasDerivAt (profileMoment D H ζ color (sourceSpinAtomV4 D σ) j)
      (finiteIncidentAtomTraceV5 D H (sourceAxis ζ color x) color σ j x + c) x := by
  obtain ⟨G,hMeet,hM⟩ := retainedProfile_supportingTreeV3 (sourceMesh H.original) H.original j
  let M := sourceMesh H.original
  let R := M.row (twoProbeRow D (sourceAxis ζ color 0)) j
  let a := fun i => Paper.parisiCDF R.μ (G.level (i+1))
  let V := rowEnergy R 0 0
  let L := fun t i => sourceSignedFieldMapV4 D ζ color (G.level (i+1)) (G.level i) t
  let B := fun (t : ℝ) => rowBondGaussianInput R + t • sourceIncidentGaussianDirectionV4 D ζ color
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  let A := atomAmplitudeProduct D H G ζ color σ j
  let τ := Real.sqrt x
  have hx' := Ioo_subset_Icc_self hx
  have hn := Icc_mem_nhds hx.1 hx.2
  have hτ₀ : 0 < τ := Real.sqrt_pos_of_pos hx.1
  have hτ₁ : τ < 1 := by dsimp [τ]; simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  have hτ : τ ^ 2 = x := Real.sq_sqrt hx.1.le
  have hr : AdmissibleRow R := admissible_rounded _
    ((rows_of_clockGeometry D hClock).1 (sourceAxis ζ color 0)) M j
  have ha (i : ℕ) : 0 < a i := hr.1.1.trans_le
    (scalarFloor_cdf_lower hr.2.1 (G.level (i+1)).property.1)
  have hP : Measurable P :=
    (show Measurable (sourceSpinAtomV4 D σ) from Measurable.of_discrete).comp
      (Measurable.of_eval fun i => measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i)))
  have hb (z : Samples (SourceSpin D) G.tree.asGenealogy) : |P z| ≤ 1 := by
    unfold P finiteProfileLabeledTestV4 sourceSpinAtomV4
    split <;> simp
  obtain ⟨r₁,hr₁,hF⟩ := actualFiniteSignedCascade_exponentialSmoothV4 D hClock ζ color G V a ha
  obtain ⟨r₂,hr₂,hL⟩ := actualFiniteProfileSignedFieldMaps_smoothV4 D hClock ζ color G
  let r := min r₁ r₂
  let U := Ioo (-r) r
  let b := (1+r)/2
  have hMin : 1 < r := lt_min hr₁ hr₂
  have hb₁ : 1 < b := by dsimp [b]; linarith
  have hb₂ : b < r := by dsimp [b]; linarith
  have hc : Icc (-b) b ⊆ U := fun t ht => ⟨by linarith [ht.1],ht.2.trans_lt hb₂⟩
  have hU₁ : U ⊆ Ioo (-r₁) r₁ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hU₂ : U ⊆ Ioo (-r₂) r₂ := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hL' (i : ℕ) (hi : i < G.depth) : ContDiffOn ℝ ∞ (fun t => L t i) U := (hL i hi).mono hU₂
  have hF' (i : ℕ) (hi : i ≤ G.depth) : ExponentialSmoothOn (fun p : ℝ × FiniteStateField (SourceSpin D) =>
      finiteStateGaussianTerminalCascade V a (L p.1) i p.2) (U ×ˢ univ) := by
    have h := hF i hi
    refine ⟨fun p hp => h.smooth p ⟨hU₁ hp.1,mem_univ _⟩,?_⟩
    intro n
    obtain ⟨C,S,hC,hS,hbound⟩ := h.bound n
    exact ⟨C,S,hC,hS,fun p hp => hbound p ⟨hU₁ hp.1,mem_univ _⟩⟩
  have hB : ContDiffOn ℝ ∞ B U := contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
  have hd : HasDerivAt (fun u => A u u) (deriv (fun u => A τ u) τ + deriv (fun u => A u τ) τ) τ :=
    finiteGaussianSpinNumerator_diagonalDerivV5 V a (fun i => (ha i).le) L isOpen_Ioo (-b) b hc
      R.s G.tree hL' hF' B hB P hP 1 zero_le_one hb ⟨by linarith,hτ₁.trans hb₁⟩
  have hVal (u v : ℝ) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
      finiteIncidentAtomNumeratorV5 D H (sourceAxis ζ color v) color σ j u = A (Real.sqrt u) (Real.sqrt v) :=
    (finiteIncidentGaussianAtom_valueV5 D H G (sourceAxis ζ color v) color σ j u
      (actualPartialRows_admissible .incident D hClock _ color u) hMeet hM).trans
      (finiteIncidentGaussianAtom_eq_amplitudes D H G ζ color σ j hu hv)
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2*τ) τ := by
    convert hasDerivAt_pow 2 τ using 1; ring
  have hNear : ∀ᶠ u in 𝓝 τ, u ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ⟨hτ₀,hτ₁⟩
  let d := finiteIncidentAtomTraceV5 D H (sourceAxis ζ color x) color σ j x
  have hi₀ := (actualFiniteIncidentAtomHeatV5 D hClock H (sourceAxis ζ color x) color σ j hx').hasDerivAt hn
  have hi := hi₀.comp_of_eq τ hsq hτ.symm
  have hI : HasDerivAt (fun u => A u τ) (d * (2*τ)) τ := by
    apply hi.congr_of_eventuallyEq
    filter_upwards [hNear] with u hu
    have hh := hVal (u^2) x ⟨sq_nonneg _,by nlinarith [mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)]⟩ hx'
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hu.1] at hh
    exact hh.symm
  have hk := (clock.hasDerivAt hn).comp_of_eq τ hsq hτ.symm
  have hC : HasDerivAt (fun u => A τ u) (c * (2*τ)) τ := by
    apply hk.congr_of_eventuallyEq
    filter_upwards [hNear] with u hu
    have hh := hVal x (u^2) hx' ⟨sq_nonneg _,by nlinarith [mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)]⟩
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hu.1] at hh
    change _ = rootNormalizer (M.row (compensatingOnlyRow D (sourceAxis ζ color x) color (u^2)) j) *
      rowTestValue D (M.row (compensatingOnlyRow D (sourceAxis ζ color x) color (u^2)) j)
        (M.tree H.original j) (sourceSpinAtomV4 D σ)
    simpa only [finiteIncidentAtomNumeratorV5,incidentOnlyRow_split_clock] using hh.symm
  have hh : HasDerivAt (profileMoment D H ζ color (sourceSpinAtomV4 D σ) j)
      ((deriv (fun u => A τ u) τ + deriv (fun u => A u τ) τ) * (1 / (2*τ))) x := by
    refine (hd.comp x (Real.hasDerivAt_sqrt hx.1.ne')).congr_of_eventuallyEq ?_
    filter_upwards [hn] with u hu
    exact (finiteIncidentAtomNumerator_at_sourceAxisV5 D H ζ color σ j hu).symm.trans (hVal u u hu hu)
  rw [hC.deriv,hI.deriv] at hh
  convert hh using 1
  have hτ' : τ ≠ 0 := hτ₀.ne'
  change d + c = (c * (2*τ) + d * (2*τ)) * (1 / (2*τ))
  field_simp [hτ']; ring

private theorem actualRoundedClockAtom_hasDerivAt (D : Trial) (hClock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (H : HistoryTree k) (σ : Fin k → SourceSpin D) (j : ℕ) (G : OriginalTree k)
    (sameMeets : ∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel ((sourceMesh H.original).tree H.original j).level
        (((sourceMesh H.original).tree H.original j).labels i) (((sourceMesh H.original).tree H.original j).labels l))
    (support : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i)))
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    let M := sourceMesh H.original
    let R := fun x => M.row (compensatingOnlyRow D ζ color x) j
    let base := fun i => rowGaussianInput (R 1) (G.level (i+1)) (G.level i)
    let gain := fun i => finiteStateClockRankOne (probeSite D color) (finiteClockSiteFeature (probeSite D color))
      (incidentVariance D * (extendedMean D (G.level i)-extendedMean D (G.level (i+1))))
    let L := fun t i => finiteStateGaussianSumMap (base i) (Real.sqrt t • gain i)
    let A := fun i => finiteStateGaussianSumMap (base i) (gain i)
    let a := fun i => Paper.parisiCDF (R 1).μ (G.level (i+1))
    let P := sourceSpinAtomV4 D σ
    HasDerivAt (fun x => rootNormalizer (R x) * rowTestValue D (R x) (M.tree H.original j) P)
      (-(clockWholeProductTrace G.tree (rowEnergy (R 1) 0 0) a (R 1).s L A (rowBondGaussianInput (R 1))
        (Sum.elim (fun _ => false) (fun _ => true)) (finiteProfileLabeledTestV4 D G P) (1-u))) u := by
  intro M R base gain L A a P
  let B := rowBondGaussianInput (R 1)
  let V := rowEnergy (R 1) 0 0
  let b : Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2) → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let Q := finiteProfileLabeledTestV4 D G P
  have hrow (x : ℝ) : AdmissibleRow (R x) :=
    admissible_rounded _ (actualPartialRows_admissible .clock D hClock ζ color x) M j
  have ha (i : ℕ) : 0 < a i := (hrow 1).1.1.trans_le
    (scalarFloor_cdf_lower (hrow 1).2.1 (G.level (i+1)).property.1)
  have ht : 1-u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  obtain ⟨l,r,hl,hr,hr₁,hPot⟩ := expSmooth_movingCascade V a ha base gain G.depth ht
  have hQ : Measurable Q := (show Measurable P from Measurable.of_discrete).comp
    (Measurable.of_eval fun i => FiniteCascadeGenealogy.measurable_eval G.tree.asGenealogy
      (genealogySpinAddress G.tree (G.labels i)))
  have hB (τ : FiniteCascadeGenealogy.Samples (SourceSpin D) G.tree.asGenealogy) : |Q τ| ≤ 1 := by
    unfold Q finiteProfileLabeledTestV4 P sourceSpinAtomV4
    split <;> simp
  have hL (x : ℝ) (_ : x ∈ Ioo l r) (i : ℕ) : L x i =
      (A i).comp (finiteGaussianDiagonal (fun p => if b p then Real.sqrt x else 1)) := by
    apply ContinuousLinearMap.ext
    intro z
    have hb₀ : (fun p => if b p then Real.sqrt x else 1) =
        Sum.elim (fun _ : Fin ((D.N-1)+2) => 1) (fun _ : Fin ((D.N-1)+2) => Real.sqrt x) := by
      funext p
      cases p <;> simp [b]
    rw [hb₀]
    simp only [A,L,ContinuousLinearMap.comp_apply,finiteStateGaussianSumMap_apply,
      finiteGaussianLeft_diagonal,finiteGaussianRight_diagonal,smul_apply]
    congr 1
    · congr 1
      ext p
      simp
    · rw [← map_smul]
      congr 1
  have h := clockWholeProductHeat_finiteTree V a (fun i => (ha i).le) (R 1).s G.tree L A B b Q
    hQ 1 zero_le_one hB l r (1-u) hl hr₁.le hr hL hPot
  have hθ : HasDerivAt (fun x : ℝ => 1-x) (-1) u := by
    simpa only [id_eq] using ((hasDerivAt_id u).const_sub (1:ℝ))
  have hd := h.comp u hθ
  rw [mul_neg_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
  have h' : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hx
  have hSplit := actualRoundedClockNumerator_split D hClock ζ color M j G P support h'
  have he (i : ℕ) : finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) x = L (1-x) i := by
    apply ContinuousLinearMap.ext
    intro z
    rw [finiteClockSplitFieldMap_applyV5 D ζ color _ _ hx.2.le]
    rfl
  change rootNormalizer (R x)*rowTestValue D (R x) G P =
    finiteGaussianSpinNumeratorV4 V a
      (fun i => finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) x)
      (R 1).s G.tree B Q at hSplit
  rw [funext he] at hSplit
  rw [← rowTestValue_eq_of_labelled_meetsV4 D (R x) (hrow x) G _ P sameMeets, hSplit]
  rfl

theorem actualFiniteSourceGaussianAtom_hasDerivAt (D : Trial) (hClock : VarianceClockGeometry D) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    (sameMeets : ∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel ((sourceMesh H.original).tree H.original j).level
        (((sourceMesh H.original).tree H.original j).labels i)
        (((sourceMesh H.original).tree H.original j).labels l))
    (support : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i))) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let η := sourceAxis ζ color x
    HasDerivAt (profileMoment D H ζ color (sourceSpinAtomV4 D σ) j)
      (finiteIncidentAtomTraceV5 D H η color σ j x + finiteClockAtomTrace D H G η color σ j x) x := by
  intro η
  exact actualFiniteSourceAtomDerivative_of_clockV5 D hClock H ζ color σ j hx
    (actualRoundedClockAtom_hasDerivAt D hClock η color H σ j G sameMeets support hx).hasDerivWithinAt

theorem actualNativeInteriorAtomHeat (D : Trial) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) : NativeInteriorAtomHeat D := by
  intro k H hk ζ color σ j x hx
  obtain ⟨G,_,hm,hs,price⟩ := actualFiniteTraceBalance D hN clock H hk ζ color σ j x hx
  have h := actualFiniteSourceGaussianAtom_hasDerivAt D clock H G ζ color σ j hm hs hx
  dsimp only at h ⊢
  rw [price] at h
  exact h

theorem actualInteriorNumeratorHeat (D : Trial) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) : ActualInteriorNumeratorHeatOn D := by
  intro choices realized k H hk ζ color P j x hx
  classical
  let η := sourceAxis ζ color x
  let M := sourceMesh H.original
  let A := choices k H
  let atom := sourceSpinAtomV4 D (k := k)
  let R := M.row (twoProbeRow D η) j
  let F := fun T => roundedWithinEvaluation D A η color T M j
  let Z := rootNormalizer R * (incidentVariance D/2)
  have hr := (rows_of_clockGeometry D clock).1 η
  have hass (σ : Fin k → SourceSpin D) :
      HasDerivAt (profileMoment D H ζ color (atom σ) j) (Z * F (atom σ)) x := by
    have h := actualNativeInteriorAtomHeat D hN clock H hk ζ color σ j x hx
    have he := roundedWithinEvaluation_eq_nativeFive D H hk j η color (atom σ) A (realized k H hk).1
      (gridSource D H j) (gridSource_geometry D H j) (admissible_rounded _ hr M j)
    dsimp only at h he
    rw [← he] at h
    simpa only [Z,F,mul_assoc,R,η,M,atom] using h
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => (hass σ).const_mul (P σ))
  have hs : F P = ∑ σ, P σ * F (atom σ) :=
    roundedWithinEvaluation_eq_sum_atoms D A η color P M j hr
      (fun σ => actualRoundedWithinSections D clock choices realized H hk η color (atom σ))
  have hEq (y : ℝ) : profileMoment D H ζ color P j y =
      ∑ σ, P σ * profileMoment D H ζ color (atom σ) j y :=
    profileMoment_eq_sum_atomsV4 D H ζ color P j y
      ((rows_of_clockGeometry D clock).1 (sourceAxis ζ color y))
  have hfun : (fun y => ∑ σ, P σ * profileMoment D H ζ color (atom σ) j y) =
      profileMoment D H ζ color P j := (funext hEq).symm
  rw [hfun] at hd
  change HasDerivAt (profileMoment D H ζ color P j) (rootNormalizer R * (incidentVariance D/2 * F P)) x
  rw [← mul_assoc, ← show Z = rootNormalizer R * (incidentVariance D / 2) from rfl, hs, Finset.mul_sum]
  exact hd.congr_deriv (Finset.sum_congr rfl fun σ _ => by ring)

theorem actualCompensatedSourceDerivative (D : Trial) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) : ActualSourceAxisDerivativeOn D :=
  actualRawDerivative D clock (actualSourceRootHeat D hN clock)
    (actualSourceNumeratorHeat_of_interior D clock (actualInteriorNumeratorHeat D hN clock))

end
end SKSharp
