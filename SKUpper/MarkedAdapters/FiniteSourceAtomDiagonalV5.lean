module
public import SKUpper.MarkedAdapters.FiniteIncidentGaussianAtomV5
public import SKUpper.MarkedAdapters.FiniteGaussianDiagonalHeatV5
import SKUpper.MarkedAdapters.FiniteSignedCascadeRegularityV4
import SKUpper.MarkedAdapters.FiniteProfileTreeMeshV3
import all SKUpper.MarkedAdapters.FiniteProfileSignedAmplitudeV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon FiniteCascadeGenealogy QuantitativePaper
open scoped ContDiff Topology Classical

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private sourceSignedFieldMap_sqrtV4 sourceAxis_bondGaussian_eq_smul_directionV4
  from SKUpper.MarkedAdapters.FiniteProfileSignedAmplitudeV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

private theorem incidentOnlyRow_split_clock (D : Trial) (ζ : SourceParameters) (color : Fin 2) (x y : ℝ) :
    incidentOnlyRow D (sourceAxis ζ color y) color x =
      compensatingOnlyRow D (sourceAxis ζ color x) color y := by
  simp only [incidentOnlyRow,compensatingOnlyRow,sourceAxis,Function.update_idem]
  rfl

private def atomAmplitudeProduct (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (x y : ℝ) : ℝ :=
  let R := (sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color 0)) j
  finiteGaussianSpinNumeratorV4 (rowEnergy R 0 0)
    (fun i => Paper.parisiCDF R.μ (G.level (i+1)))
    (fun i => sourceSignedFieldMapV4 D ζ color (G.level (i+1)) (G.level i) y)
    R.s G.tree (rowBondGaussianInput R + x • sourceIncidentGaussianDirectionV4 D ζ color)
    (finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ))

private theorem finiteIncidentGaussianAtom_eq_amplitudes (D : Trial) {k : ℕ} (H : HistoryTree k)
    (G : OriginalTree k) (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    finiteIncidentGaussianAtomV5 D H G (sourceAxis ζ color y) color σ j x =
      atomAmplitudeProduct D H G ζ color σ j (Real.sqrt x) (Real.sqrt y) := by
  let M := sourceMesh H.original
  let R := M.row (incidentOnlyRow D (sourceAxis ζ color y) color x) j
  let S := M.row (twoProbeRow D (sourceAxis ζ color 0)) j
  have hE : rowEnergy R 0 0 = rowEnergy S 0 0 := by
    funext τ
    simp [R,S,RetainedMesh.row,incidentOnlyRow,twoProbeRow,rowEnergy]
  have hB : rowBondGaussianInput R = rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color x)) := by
    unfold R RetainedMesh.row incidentOnlyRow
    simp only [sourceAxis,Function.update_idem]
    rfl
  have hL (i : ℕ) : rowGaussianInput R (G.level (i+1)) (G.level i) =
      sourceSignedFieldMapV4 D ζ color (G.level (i+1)) (G.level i) (Real.sqrt y) :=
    (sourceSignedFieldMap_sqrtV4 D ζ color _ _ hy).symm
  unfold finiteIncidentGaussianAtomV5 atomAmplitudeProduct
  change finiteGaussianSpinNumeratorV4 (rowEnergy R 0 0)
    (fun i => Paper.parisiCDF S.μ (G.level (i+1))) (fun i => rowGaussianInput R (G.level (i+1)) (G.level i))
    S.s G.tree (rowBondGaussianInput R) _ = _
  rw [hE,funext hL,hB,sourceAxis_bondGaussian_eq_smul_directionV4 D ζ color hx]
  rfl

theorem finiteSourceAtomDerivative_of_clockV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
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
    ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color 0)) M j
  have ha (i : ℕ) : 0 < a i := hr.1.1.trans_le
    (scalarFloor_cdf_lower hr.2.1 (G.level (i+1)).property.1)
  have hP : Measurable P :=
    (show Measurable (sourceSpinAtomV4 D σ) from Measurable.of_discrete).comp
      (Measurable.of_eval fun i => measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i)))
  have hb (z : Samples (SourceSpin D) G.tree.asGenealogy) : |P z| ≤ 1 := by
    unfold P finiteProfileLabeledTestV4 sourceSpinAtomV4
    split <;> simp
  obtain ⟨r₁,hr₁,hF⟩ := finiteSignedCascade_exponentialSmoothV4 D K tag domain ζ color G V a ha
  obtain ⟨r₂,hr₂,hL⟩ := finiteProfileSignedFieldMaps_smoothV4 D K tag domain ζ color G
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
      (PartialVarianceDirection.incident.admissible D K tag domain _ color u) hMeet hM).trans
      (finiteIncidentGaussianAtom_eq_amplitudes D H G ζ color σ j hu hv)
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2*τ) τ := by
    convert hasDerivAt_pow 2 τ using 1 <;> ring
  have hNear : ∀ᶠ u in 𝓝 τ, u ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ⟨hτ₀,hτ₁⟩
  let d := finiteIncidentAtomTraceV5 D H (sourceAxis ζ color x) color σ j x
  have hi₀ := (finiteIncidentAtomHeatV5 D K tag domain H (sourceAxis ζ color x) color σ j hx').hasDerivAt hn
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
  field_simp [hτ'] <;> ring

end SKUpper.Marked.IncidentSpatial
