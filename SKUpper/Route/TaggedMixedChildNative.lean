module
public import SKUpper.Route.TaggedMixedChildRank
public import SKUpper.Statements.I.HardTrialGeometry
public import SKUpper.Statements.I.MiddleTrialConstruction
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import SKUpper.MarkedAdapters.RoundedRankGeometryV4
import Mathlib.Probability.Kernel.MeasurableIntegral
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SKUpper.Route
open Marked
open private varianceMap_order responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private rowTailSpins probability_rowTailSpins measurable_gibbs_at from SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
open private children child_spec through_child meet_gt tagged_trial_freeLawDensity
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

private theorem scalarTerminalMean_measurable (R : CascadeRow 1) (hR : AdmissibleRow R)
    (g : Couplings 1) :
    Measurable (fun z : Level × (Fin 1 → ℝ) => taggedScalarTerminalMean R g z.1 z.2) := by
  let endFields : Kernel (Level × (Fin 1 → ℝ)) (Fin 1 → ℝ) :=
    ⟨fun z => edgeEndpoint R g z.1 1 z.2,
      (measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
        (measurable_const.prodMk
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))⟩
  let endSpins : Kernel (Fin 1 → ℝ) (Configuration 1) :=
    ⟨rowGibbs R g, measurable_gibbs_at normalizedRowLawsV3.1 R hR g⟩
  let _ : IsMarkovKernel endFields := ⟨fun z =>
    ((normalizedRowLawsV3.2.2 1 R hR).2 g z.1 1 z.2 z.1.property.2).1⟩
  let _ : IsMarkovKernel endSpins := ⟨(normalizedRowLawsV3.1 1 R hR).2.2.1 g⟩
  let K := endSpins ∘ₖ endFields
  have hK (z : Level × (Fin 1 → ℝ)) : K z = rowTailSpins R g z.1 z.2 := by
    rw [show K = endSpins ∘ₖ endFields from rfl, Kernel.comp_apply]
    rfl
  have hI := measurable_scalarSign.stronglyMeasurable.integral_kernel (κ := K)
  unfold taggedScalarTerminalMean
  simpa only [hK] using hI.measurable

private theorem scalarTerminalMean_bound (R : CascadeRow 1) (hR : AdmissibleRow R)
    (g : Couplings 1) (s : Level) (x : Fin 1 → ℝ) :
    |taggedScalarTerminalMean R g s x| ≤ 1 := by
  let μ := rowTailSpins R g s x
  let _ : IsProbabilityMeasure μ := probability_rowTailSpins normalizedRowLawsV3.1 R hR g s x
  change |∫ σ, scalarSign σ ∂μ| ≤ 1
  calc
    _ ≤ ∫ σ, |scalarSign σ| ∂μ := abs_integral_le_integral_abs
    _ = 1 := by simp only [scalarSign_abs, integral_const, probReal_univ, one_smul]

def taggedMixedChildMeetValue (D : Trial) (g : Couplings 1) (s : Level) (x : Fin 1 → ℝ)
    (t : Level) : ℝ :=
  taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s)
    (max (varianceMap D s) (varianceMap D t)) x

theorem taggedMixedChildMeetValue_measurable (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) (x : Fin 1 → ℝ) :
    Measurable (taggedMixedChildMeetValue D g s x) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  let p := varianceMap D s
  let t := fun q : Level => max p (varianceMap D q)
  have ht : Measurable t := measurable_const.max ((varianceMap_order D hρ).1.monotone.measurable)
  let K : Kernel Level (Fin 1 → ℝ) :=
    ⟨fun q => edgeEndpoint R g p (t q) x,
      (measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
        (measurable_const.prodMk
          (measurable_const.prodMk (ht.prodMk measurable_const)))⟩
  let _ : IsMarkovKernel K := ⟨fun q =>
    ((normalizedRowLawsV3.2.2 1 R hR).2 g p (t q) x (le_max_left _ _)).1⟩
  have hF : Measurable (Function.uncurry
     (fun q y => taggedScalarTerminalMean R g (t q) y ^ 2)) :=
    ((scalarTerminalMean_measurable R hR g).comp ((ht.comp measurable_fst).prodMk measurable_snd)).pow_const 2
  exact (hF.stronglyMeasurable.integral_kernel_prod_right (κ := K)).measurable

private theorem taggedMixedChildMeetValue_bound (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) (x : Fin 1 → ℝ) (t : Level) :
    |taggedMixedChildMeetValue D g s x t| ≤ 1 := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  let a := varianceMap D s
  let p := max a (varianceMap D t)
  let μ := edgeEndpoint R g a p x
  let _ : IsProbabilityMeasure μ :=
    ((normalizedRowLawsV3.2.2 1 R hR).2 g a p x (le_max_left _ _)).1
  let f := fun y => taggedScalarTerminalMean R g p y ^ 2
  have hf : Measurable f :=
    ((scalarTerminalMean_measurable R hR g).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  have hF (y : Fin 1 → ℝ) : |f y| ≤ 1 := by
    dsimp only [f]
    rw [abs_pow, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (scalarTerminalMean_bound R hR g p y) 2
  have hi : Integrable f μ := integrable_of_unit hf hF
  change |∫ y, f y ∂μ| ≤ 1
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const (1 : ℝ)) hF

theorem taggedMixedChildMeetValue_of_le (D : Trial) (hρ : 0 < D.ρ) (g : Couplings 1)
    (s t : Level) (hst : s ≤ t) (x : Fin 1 → ℝ) :
    taggedMixedChildMeetValue D g s x t =
      taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s) (varianceMap D t) x := by
  unfold taggedMixedChildMeetValue
  rw [max_eq_right ((varianceMap_order D hρ).1.monotone hst)]

theorem taggedNativeRetainedChildRank {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (child : Fin (v+1)) (hchild : child ≠ 0)
    (j : Fin k) (hj : onAncestry T child (T.terminal j)) (g : Couplings 1) (x : Fin 1 → ℝ) :
    let s := T.level (T.parent child)
    let f := taggedMixedChildMeetValue D g s x
    let F := fun a : TreeAddress v => if onAncestry T child a.1 then
      f (addressMeet T a (T.terminal j,1)) else 0
    (∑ i : Fin k, if i = j then 1 else F (T.terminal i,1)) -
      (∫ b, F (choiceAddress D T b) ∂addressRankMeasure D T) =
      1 - ∫ t in Ioi s, taggedScalarPairFrom (responseScalarRow D) g
        (varianceMap D s) (varianceMap D t) x ∂freeMeasure D := by
  let s := T.level (T.parent child)
  let f := taggedMixedChildMeetValue D g s x
  let F := fun a : TreeAddress v => if onAncestry T child a.1 then
    f (addressMeet T a (T.terminal j,1)) else 0
  let _ := finite_addressRankMeasure D T
  let _ : IsFiniteMeasure (addressMeasure D T) := by
    rw [← addressRankMeasure_map D T]
    exact Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hf : Measurable f := taggedMixedChildMeetValue_measurable D hρ g s x
  have hF : Measurable F := by
    have hOn : MeasurableSet {a : TreeAddress v | onAncestry T child a.1} :=
      measurable_fst (Set.to_countable {i : Fin (v+1) | onAncestry T child i}).measurableSet
    exact Measurable.ite hOn
      (hf.comp ((FiveScore.measurable_addressMeetV4 T).comp (measurable_id.prodMk measurable_const)))
      measurable_const
  have hBound (q : Level) : |f q| ≤ 1 := taggedMixedChildMeetValue_bound D hρ g s x q
  have hFBound (a : TreeAddress v) : |F a| ≤ 1 := by
    unfold F
    split
    · exact hBound _
    · norm_num
  change (∑ i : Fin k, if i = j then 1 else F (T.terminal i,1)) -
    (∫ b, F (choiceAddress D T b) ∂addressRankMeasure D T) = _
  rw [taggedRetainedChildRankWithReuse D T child hchild j hj f (integrable_of_unit hf hBound)
    (integrable_of_unit hF hFBound)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
    taggedMixedChildMeetValue_of_le D hρ g s t ht.le x)

theorem taggedMixedChildMeetValue_at_legalAddress {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (child : Fin (v+1)) (hc : child ≠ 0)
    (j : Fin k) (hj : onAncestry T child (T.terminal j))
    (a : TreeAddress v) (ha : legalAddress T a) (hah : onAncestry T child a.1)
    (g : Couplings 1) (x : Fin 1 → ℝ) :
    let s := T.level (T.parent child)
    let t := addressMeet T a (T.terminal j,1)
    taggedMixedChildMeetValue D g s x t =
      taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s) (varianceMap D t) x := by
  let q := T.parent child
  have hC : child ∈ children T q := (child_spec T).mpr ⟨hc,rfl⟩
  have hJ : legalAddress T (T.terminal j, 1) := Or.inl (T.ends j).symm
  have hApos := (through_child T ha hC hah).1
  have hJpos := (through_child T hJ hC hj).1
  have h := (meet_gt T q ha hJ hApos hJpos).mpr ⟨child,hC,hah,hj⟩
  exact taggedMixedChildMeetValue_of_le D hρ g _ _ h.le x

theorem taggedHardMiddleFreeAtomless (hard : HardTrialGeometryStatement)
    (middle : MiddleTrialConstructionStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hTag : tag ≠ .ordinary) (hTrial : SectionFive D K tag) (r : Level) :
    (freeMeasure D) {r} = 0 := by
  have hDensity := tagged_trial_freeLawDensity hard middle D K tag hTag hTrial
  rw [hDensity.2.1 r]

end SKUpper.Route
