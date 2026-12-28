module
public import SKUpper.Route.TaggedOriginalOldPairs
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.RouteTiedTaggedSixSpins
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical BigOperators
namespace SKUpper.Route
open Marked
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3
open private imageOriginal from SKUpper.Assemblies.III.RouteSingleForkScalarProduct
open private sixSchedule sixSchedule_antitone from SKUpper.Assemblies.III.RouteTiedTaggedSixSpins

abbrev TaggedFourSpins := (Configuration 1 × Configuration 1) × (Configuration 1 × Configuration 1)
abbrev FourOldPair := {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}

def fourOldSpinVector (s : TaggedFourSpins) : Fin 4 → Configuration 1 := ![s.1.1,s.1.2,s.2.1,s.2.2]

def fourOldOddCount (u v : FourOldPair) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 =>
    Odd ([0,1,u.val.1,u.val.2,v.val.1,v.val.2].count i)).card

def TaggedFourOldParityTableV1Statement : Prop :=
  ∀ x : ℝ, (∑ u : FourOldPair, ∑ v : FourOldPair, x ^ fourOldOddCount u v) =
    16 + 112 * x ^ 2 + 16 * x ^ 4

def TaggedFourIndependentParityV1Statement : Prop :=
  ∀ (ν : Measure (Configuration 1)) [IsProbabilityMeasure ν] (u v : FourOldPair),
    (∫ s : TaggedFourSpins, signedOldLabels 0 1 u.val.1 u.val.2 v.val.1 v.val.2 (fourOldSpinVector s)
      ∂((ν.prod ν).prod (ν.prod ν))) =
      (∫ s, Paper.spinSign (s 0) ∂ν) ^ fourOldOddCount u v

private abbrev fourArm : FiniteTerminalGenealogy 1 := .advance .leaf
private abbrev fourPair : FiniteTerminalGenealogy 1 := .fork fourArm fourArm
private abbrev fourStar : FiniteTerminalGenealogy 2 := .advance (.fork fourPair fourPair)

private def fourStarLabels : Fin 4 ≃ SpinAddress fourStar where
  toFun i := if i = 0 then .inl (.inl ()) else if i = 1 then .inl (.inr ())
    else if i = 2 then .inr (.inl ()) else .inr (.inr ())
  invFun
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr (.inl _) => 2
    | .inr (.inr _) => 3
  left_inv i := by fin_cases i <;> decide
  right_inv z := by rcases z with (i|i)|(i|i) <;> cases i <;> rfl

private def fourStarOriginal (a : Level) : OriginalTree 4 :=
  ⟨2,fourStar,sixSchedule a,⟨sixSchedule_antitone a,rfl,rfl⟩,fourStarLabels⟩

private theorem fourStar_meet (a : Level) (i j : Fin 4) :
    pairMeet (fourStarOriginal a) (i,j) = if i=j then 1 else a := by
  fin_cases i <;> fin_cases j <;> rfl

theorem taggedOriginalTie_fourChildren {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (A : protectedAppendsChoice D p p)
    (f : (Fin 4 → Configuration 1) → ℝ) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let T := rowTerminalFromV3 R a
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    (∫ s, f s ∂taggedOriginalSpinLaw D A.val.base.original) =
      ∫ x, (∫ s : TaggedFourSpins, f (fourOldSpinVector s) ∂(((T x).prod (T x)).prod ((T x).prod (T x)))) ∂μ := by
  let R := responseScalarRow D
  let a := varianceMap D p
  let G := A.val.base.original
  let G' := imageOriginal D G clock.1.2.2.2.2.1.monotone clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1
  let hR := responseScalarRow_admissible D clock
  have hre (i j : Fin 4) : pairMeet G' (i,j) = pairMeet (fourStarOriginal a) (i,j) := by
    rw [fourStar_meet]
    obtain ⟨h,hG⟩ := A.property.1
    change varianceMap D (pairMeet A.val.base.original (i,j)) = _
    rw [hG]
    fin_cases i <;> fin_cases j <;> first | exact clock.1.2.2.2.2.2.2.1 | rfl
  have hsame := selectedTerminalLaw_eq_of_meets R hR G' (fourStarOriginal a) id id (by decide)
    (fun _ _ => Iff.rfl) hre
  let T := rowTerminalFromV3 R a
  let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
  let P := T ×ₖ T
  let K := P ×ₖ P
  let U := rawLaw R (sixSchedule a) fourStar
  let _ := rootEntranceLaw_probability R hR
  let _ : IsMarkovKernel (rowFieldEndpointV3 R 0 a) := rowEndpoint_markov R hR a.property.1
  let _ := rowTerminalFromV3_markov R hR a
  have law : U.map (fun z => spins fourStar z.2) = K ∘ₘ μ := by
    rw [show U = rawLaw R (sixSchedule a) fourStar from rfl,
      rawLaw_map_spins R hR (sixSchedule a) (sixSchedule_antitone a)]
    have hm := Subdivision.rowScheduleKernel_markov_admissible R hR _ (sixSchedule_antitone a)
    simp only [fourStar,fourPair,fourArm,rowSpinKernel_advance_fixed R hR (sixSchedule a) (sixSchedule_antitone a),
      rowSpinKernel_fork R (sixSchedule a) _ hm,rowSpinKernel_leaf]
    rw [Measure.comp_assoc]
    rfl
  have hm : Measurable (fun (z : RawSample 1 fourStar) => spins fourStar z.2) := (measurable_spins fourStar).comp measurable_snd
  have hmap : selectedTerminalLaw R (fourStarOriginal a) id = (K ∘ₘ μ).map fourOldSpinVector := by
    rw [← law,Measure.map_map (measurable_of_finite fourOldSpinVector) hm]
    change U.map (fun (x : RawSample 1 fourStar) i => spinAt (fourStarLabels i) x.2) = U.map _
    apply congrArg (fun g => U.map g)
    funext x i
    fin_cases i <;> rfl
  change (∫ s, f s ∂selectedTerminalLaw R G' id) = _
  rw [hsame,hmap,integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_measureComp _ _ (Integrable.of_finite (f := fun s => f (fourOldSpinVector s)))]
  simp only [K,P,Kernel.prod_apply]
  rfl

def tiedFourOldContribution {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) : ℝ :=
  ∑ u : FourOldPair, ∑ v : FourOldPair,
    let first : A.val.FirstChoice := .oldPair u.val.1 u.val.2 u.property
    scalarPairMoment D (A.val.summand first (taggedSecondOldPair A.val first v.val.1 v.val.2 v.property))
      0 1 {0,1,2}

theorem tiedFourOldContribution_eq {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (A : protectedAppendsChoice D p p)
    (parity : TaggedFourIndependentParityV1Statement) (table : TaggedFourOldParityTableV1Statement) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let T := rowTerminalFromV3 R a
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    let m := fun x => ∫ s, Paper.spinSign (s 0) ∂T x
    tiedFourOldContribution A = ∫ x, 16 + 112 * m x ^ 2 + 16 * m x ^ 4 ∂μ := by
  let R := responseScalarRow D
  let a := varianceMap D p
  let T := rowTerminalFromV3 R a
  let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
  let m := fun x => ∫ s, Paper.spinSign (s 0) ∂T x
  let hR := responseScalarRow_admissible D clock
  let _ := rootEntranceLaw_probability R hR
  let _ : IsMarkovKernel (rowFieldEndpointV3 R 0 a) := rowEndpoint_markov R hR a.property.1
  let _ := rowTerminalFromV3_markov R hR a
  have hm : Measurable m := ((measurable_of_finite (fun s : Configuration 1 => Paper.spinSign (s 0))).stronglyMeasurable.integral_kernel (κ := T)).measurable
  have bound (x) : |m x| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := T x) (f := fun s => Paper.spinSign (s 0)) (C := 1)
      (.of_forall fun s => by cases hs : s 0 <;> simp [Paper.spinSign,hs])
    simpa [m,Real.norm_eq_abs] using h
  have hi (u v : FourOldPair) : Integrable (fun x => m x ^ fourOldOddCount u v) μ :=
    (integrable_const (1:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bound x))
  have each (u v : FourOldPair) :
      let first : A.val.FirstChoice := .oldPair u.val.1 u.val.2 u.property
      scalarPairMoment D (A.val.summand first (taggedSecondOldPair A.val first v.val.1 v.val.2 v.property))
        0 1 {0,1,2} = ∫ x, m x ^ fourOldOddCount u v ∂μ := by
    apply (scalarMoment_twoOldPairs clock A.val 0 1 u.val.1 u.val.2 v.val.1 v.val.2 u.property v.property).trans
    apply (taggedOriginalTie_fourChildren clock A _).trans
    exact integral_congr_ae (.of_forall fun x => parity (T x) u v)
  unfold tiedFourOldContribution
  simp_rw [each]
  calc
    ∑ u : FourOldPair, ∑ v : FourOldPair, (∫ x, m x ^ fourOldOddCount u v ∂μ) =
        ∫ x, ∑ u : FourOldPair, ∑ v : FourOldPair, m x ^ fourOldOddCount u v ∂μ := by
          rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
          exact Finset.sum_congr rfl fun u _ => (integral_finsetSum _ (fun v _ => hi u v)).symm
    _ = _ := integral_congr_ae (.of_forall fun x => table (m x))

end SKUpper.Route
