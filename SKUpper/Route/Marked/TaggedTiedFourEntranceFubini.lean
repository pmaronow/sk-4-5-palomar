module
public import SKUpper.Assemblies.III.TaggedEarlierV3
public import SKUpper.Assemblies.III.ScalarColumnFlowBasics
import SKUpper.Marked.ComparisonJetMass
import SKUpper.Marked.GenealogyRanks
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon QuantitativeFollowup
open scoped Classical BigOperators

namespace SKUpper.Route

open TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem integral_boundedRows {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ B) : Integrable f ν :=
  (integrable_const B).mono' hf.aestronglyMeasurable (.of_forall hb)

private theorem oldAndCurrentIntegral_integral_comm {D : Trial} {k : ℕ} {X : Type} [MeasurableSpace X]
    (H : HistoryTree k) (μ : Measure X) [IsFiniteMeasure μ] {F : WithinMove H.vertices k → X → ℝ}
    {B : ℝ} (bound : ∀ u x, ‖F u x‖ ≤ B)
    (old : ∀ i j h, Measurable (F (.oldPair i j h)))
    (fresh : ∀ i, Measurable (fun z : X × AddressChoice H.vertices => F (.oldFresh i z.2) z.1))
    (separate : Measurable (fun z : X × (AddressChoice H.vertices × AddressChoice H.vertices) =>
      F (.separate z.2.1 z.2.2) z.1))
    (same : Measurable (fun z : X × AddressChoice H.vertices => F (.same z.2) z.1)) :
    oldAndCurrentIntegral (D := D) H (fun u => ∫ x, F u x ∂μ) =
      ∫ x, oldAndCurrentIntegral (D := D) H (fun u => F u x) ∂μ := by
  let Y := AddressChoice H.vertices
  let ω := addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let c (a : Y) := cdf D (choiceAddress D H.skeleton a).2
  have cMeas : Measurable c := (Paper.parisiCDF_monotone D.profile.val).measurable.comp
    (measurable_subtype_coe.comp (measurable_choiceAddress D H.skeleton).snd)
  have cB (a : Y) : ‖c a‖ ≤ 1 := by
    change ‖Paper.parisiCDF D.profile.val ((choiceAddress D H.skeleton a).2 : ℝ)‖ ≤ 1
    rw [Real.norm_of_nonneg (Paper.parisiCDF_nonneg D.profile.val _)]
    exact Paper.parisiCDF_le_one D.profile.val _
  let P (i j : Fin k) (x : X) := if h : i ≠ j then F (.oldPair i j h) x else 0
  have hP (i j : Fin k) : Integrable (P i j) μ := by
    by_cases h : i ≠ j
    · simpa only [P, dite_eq_left h] using integral_boundedRows μ (old i j h) (bound (.oldPair i j h))
    · simpa only [P, dite_eq_right h] using (integrable_const (0 : ℝ) : Integrable (fun _ : X => (0 : ℝ)) μ)
  let N (i : Fin k) (z : X × Y) := F (.oldFresh i z.2) z.1
  have hN (i : Fin k) : Integrable (N i) (μ.prod ω) :=
    integral_boundedRows _ (fresh i) (fun z => bound _ _)
  let S (z : X × (Y × Y)) := F (.separate z.2.1 z.2.2) z.1
  have hS : Integrable S (μ.prod (ω.prod ω)) :=
    integral_boundedRows _ separate (fun z => bound _ _)
  let T (z : X × Y) := c z.2 * F (.same z.2) z.1
  have hT : Integrable T (μ.prod ω) := integral_boundedRows _
    ((cMeas.comp measurable_snd).mul same) (fun z => by
      rw [norm_mul]
      exact (mul_le_mul (cB _) (bound _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul B))
  have sepSlice (x : X) : Integrable (S ∘ fun z => (x,z)) (ω.prod ω) :=
    integral_boundedRows _ (separate.comp (measurable_const.prodMk measurable_id)) (fun z => bound _ _)
  have sepLeft (x : X) : (∫ a, ∫ b, F (.separate a b) x ∂ω ∂ω) =
      ∫ z, S (x,z) ∂ω.prod ω :=
    (integral_prod _ (sepSlice x)).symm
  have sepProd : Integrable (fun z => ∫ x, S (x,z) ∂μ) (ω.prod ω) :=
    hS.integral_prod_right
  have sepExchange : (∫ a, ∫ b, ∫ x, F (.separate a b) x ∂μ ∂ω ∂ω) =
      ∫ x, (∫ z, S (x,z) ∂ω.prod ω) ∂μ := by
    calc
      _ = ∫ z, (∫ x, S (x,z) ∂μ) ∂ω.prod ω := (integral_prod _ sepProd).symm
      _ = _ := (integral_integral_swap hS).symm
  have freshExchange (i : Fin k) : (∫ a, ∫ x, F (.oldFresh i a) x ∂μ ∂ω) =
      ∫ x, (∫ a, N i (x,a) ∂ω) ∂μ := (integral_integral_swap (hN i)).symm
  have sameExchange : (∫ a, c a * ∫ x, F (.same a) x ∂μ ∂ω) =
      ∫ x, (∫ a, T (x,a) ∂ω) ∂μ := by
    simp only [← integral_const_mul]
    exact (integral_integral_swap hT).symm
  have oldExchange (i j : Fin k) : (if h : i ≠ j then ∫ x, F (.oldPair i j h) x ∂μ else 0) =
      ∫ x, P i j x ∂μ := by
    by_cases h : i ≠ j
    · simp only [P, dite_eq_left h]
    · simp only [P, dite_eq_right h, integral_zero]
  change (∑ i, ∑ j, if h : i ≠ j then ∫ x, F (.oldPair i j h) x ∂μ else 0) -
      2 * (∑ i, ∫ a, ∫ x, F (.oldFresh i a) x ∂μ ∂ω) +
      (∫ a, ∫ b, ∫ x, F (.separate a b) x ∂μ ∂ω ∂ω) +
      (∫ a, c a * ∫ x, F (.same a) x ∂μ ∂ω) =
      ∫ x, (∑ i, ∑ j, P i j x) - 2 * (∑ i, ∫ a, N i (x,a) ∂ω) +
        (∫ a, ∫ b, F (.separate a b) x ∂ω ∂ω) + (∫ a, T (x,a) ∂ω) ∂μ
  simp_rw [oldExchange,freshExchange,sepExchange,sameExchange,sepLeft]
  have iP (i : Fin k) : Integrable (fun x => ∑ j, P i j x) μ :=
    integrable_finsetSum _ fun j _ => hP i j
  have iPP := integrable_finsetSum Finset.univ (fun i _ => iP i)
  have iN (i : Fin k) : Integrable (fun x => ∫ a, N i (x,a) ∂ω) μ :=
    (hN i).integral_prod_left
  have iNN := (integrable_finsetSum Finset.univ (fun i _ => iN i)).const_mul (2 : ℝ)
  have splitT := integral_add ((iPP.sub iNN).add hS.integral_prod_left) hT.integral_prod_left
  have splitS := integral_add (iPP.sub iNN) hS.integral_prod_left
  have splitN := integral_sub iPP iNN
  simp only [Pi.add_apply, Pi.sub_apply] at splitT splitS splitN
  rw [splitT, splitS, splitN, integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => iP i),
    integral_finsetSum Finset.univ (fun i _ => iN i)]
  simp_rw [fun i => integral_finsetSum Finset.univ (fun j _ => hP i j)]
  rfl

theorem oldAndCurrentIntegral_scalarEntranceFubini {D : Trial} {k : ℕ}
    (H : HistoryTree k) (a : Level) (hd : 0 < scalarSpeed D)
    {F : WithinMove H.vertices k → ℝ → ℝ} {B : ℝ} (bound : ∀ u x, ‖F u x‖ ≤ B)
    (old : ∀ i j h, Measurable (F (.oldPair i j h)))
    (fresh : ∀ i, Measurable (fun z : ℝ × AddressChoice H.vertices => F (.oldFresh i z.2) z.1))
    (separate : Measurable (fun z : ℝ × (AddressChoice H.vertices × AddressChoice H.vertices) =>
      F (.separate z.2.1 z.2.2) z.1))
    (same : Measurable (fun z : ℝ × AddressChoice H.vertices => F (.same z.2) z.1)) :
    oldAndCurrentIntegral (D := D) H (fun u => scalarColumnTransition D 0 a (F u) 0) =
      scalarColumnTransition D 0 a (fun x => oldAndCurrentIntegral (D := D) H (fun u => F u x)) 0 := by
  let β := Real.sqrt (scalarSpeed D)
  let P := imageProfile D
  let W := C(Paper.Overlap,ℝ)
  let Y (w : W) := parisiPhysicalRestartEndpoint β P (0 : Level) a a.property.1 (0,w)
  let μ : Measure W := Paper.canonicalWienerMeasure
  have hY : Measurable Y := (measurable_parisiPhysicalRestartEndpoint β (Real.sqrt_pos.2 hd).ne'
    P (0 : Level) a a.property.1).comp (measurable_const.prodMk measurable_id)
  change oldAndCurrentIntegral (D := D) H (fun u => scalarColumnTransition D (↑(0 : Level)) a (F u) 0) =
    scalarColumnTransition D (↑(0 : Level)) a (fun x => oldAndCurrentIntegral (D := D) H (fun u => F u x)) 0
  simp only [scalarColumnTransition_eq_pinned D (0 : Level) a a.property.1,
    scalarTransitionExpectation]
  exact oldAndCurrentIntegral_integral_comm H μ
    (F := fun u w => F u (Y w)) (fun u w => bound u (Y w)) (fun i j h => (old i j h).comp hY)
    (fun i => (fresh i).comp ((hY.comp measurable_fst).prodMk measurable_snd))
    (separate.comp ((hY.comp measurable_fst).prodMk measurable_snd))
    (same.comp ((hY.comp measurable_fst).prodMk measurable_snd))

end SKUpper.Route
