module
public import SKUpper.Route.TaggedFourOldPrice
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.RouteTiedTaggedSixSpins
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

abbrev TiedForkSixSpins := TaggedFourSpins × (Configuration 1 × Configuration 1)

def tiedForkSixVector (s : TiedForkSixSpins) : Fin 6 → Configuration 1 :=
  ![s.1.1.1,s.1.1.2,s.1.2.1,s.1.2.2,s.2.1,s.2.2]

private abbrev arm : FiniteTerminalGenealogy 1 := .advance .leaf
private abbrev pairArm : FiniteTerminalGenealogy 1 := .fork arm arm
private abbrev starSix : FiniteTerminalGenealogy 2 := .advance (.fork (.fork pairArm pairArm) pairArm)

private def starSixLabels : Fin 6 ≃ SpinAddress starSix where
  toFun i := if i = 0 then .inl (.inl (.inl ())) else if i = 1 then .inl (.inl (.inr ()))
    else if i = 2 then .inl (.inr (.inl ())) else if i = 3 then .inl (.inr (.inr ()))
    else if i = 4 then .inr (.inl ()) else .inr (.inr ())
  invFun
    | .inl (.inl (.inl _)) => 0
    | .inl (.inl (.inr _)) => 1
    | .inl (.inr (.inl _)) => 2
    | .inl (.inr (.inr _)) => 3
    | .inr (.inl _) => 4
    | .inr (.inr _) => 5
  left_inv i := by fin_cases i <;> decide
  right_inv z := by rcases z with ((z|z)|(z|z))|(z|z) <;> cases z <;> rfl

private def starSixOriginal (p : Level) : OriginalTree 6 :=
  ⟨2,starSix,sixSchedule p,⟨sixSchedule_antitone p,rfl,rfl⟩,starSixLabels⟩

private theorem pairMeet_starSix (p : Level) (i j : Fin 6) :
    pairMeet (starSixOriginal p) (i,j) = if i = j then 1 else p := by
  fin_cases i <;> fin_cases j <;> rfl

def tiedForkSelectedSpinLaw {k n : ℕ} (D : Trial) (G : OriginalTree k)
    (pick : Fin n → Fin k) : Measure (Fin n → Configuration 1) :=
  (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map
    (fun (x : RawSample 1 G.tree) j => spinAt (G.labels (pick j)) x.2)

theorem tiedForkSix_conditionalLaw {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    {k : ℕ} (G : OriginalTree k) (pick : Fin 6 ↪ Fin k)
    (meets : ∀ i j, i ≠ j → pairMeet G (pick i,pick j) = p)
    (f : (Fin 6 → Configuration 1) → ℝ) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let T := rowTerminalFromV3 R a
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    (∫ s, f s ∂tiedForkSelectedSpinLaw D G pick) =
      ∫ x, (∫ s : TiedForkSixSpins, f (tiedForkSixVector s)
        ∂(((T x).prod (T x)).prod ((T x).prod (T x))).prod ((T x).prod (T x))) ∂μ := by
  let R := responseScalarRow D
  let a := varianceMap D p
  let G' := imageOriginal D G clock.1.2.2.2.2.1.monotone clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1
  let hR := responseScalarRow_admissible D clock
  let T := rowTerminalFromV3 R a
  let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
  have hMeet (i j : Fin 6) : pairMeet G' (pick i,pick j) = pairMeet (starSixOriginal a) (i,j) := by
    rw [pairMeet_starSix]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      simp [pairMeet,meetLevel,observationCommonLevel_self,G'.schedule.2.1]
    · rw [ite_eq_right hij]
      change varianceMap D (pairMeet G (pick i,pick j)) = a
      rw [meets i j hij]
  have hsame := selectedTerminalLaw_eq_of_meets R hR G' (starSixOriginal a) pick id
    (by decide) (fun _ _ => pick.injective.eq_iff) hMeet
  let P := T ×ₖ T
  let K := (P ×ₖ P) ×ₖ P
  let U := rawLaw R (sixSchedule a) starSix
  let _ := rootEntranceLaw_probability R hR
  let _ : IsMarkovKernel (rowFieldEndpointV3 R 0 a) := rowEndpoint_markov R hR a.property.1
  let _ := rowTerminalFromV3_markov R hR a
  have law : U.map (fun z => spins starSix z.2) = K ∘ₘ μ := by
    rw [show U = rawLaw R (sixSchedule a) starSix from rfl,
      rawLaw_map_spins R hR (sixSchedule a) (sixSchedule_antitone a)]
    have hm := Subdivision.rowScheduleKernel_markov_admissible R hR _ (sixSchedule_antitone a)
    simp only [starSix,pairArm,arm,rowSpinKernel_advance_fixed R hR (sixSchedule a) (sixSchedule_antitone a),
      rowSpinKernel_fork R (sixSchedule a) _ hm,rowSpinKernel_leaf]
    rw [Measure.comp_assoc]
    rfl
  have hm : Measurable (fun (z : RawSample 1 starSix) => spins starSix z.2) :=
    (measurable_spins starSix).comp measurable_snd
  have hmap : selectedTerminalLaw R (starSixOriginal a) id = (K ∘ₘ μ).map tiedForkSixVector := by
    rw [← law,Measure.map_map (measurable_of_finite tiedForkSixVector) hm]
    change U.map (fun (z : RawSample 1 starSix) i => spinAt (starSixLabels i) z.2) = U.map _
    apply congrArg (fun g => U.map g)
    funext z i
    fin_cases i <;> rfl
  change (∫ s, f s ∂selectedTerminalLaw R G' pick) = _
  rw [hsame,hmap,integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_measureComp _ _ (Integrable.of_finite (f := fun s => f (tiedForkSixVector s)))]
  simp only [K,P,Kernel.prod_apply]
  rfl

end SKUpper.Route
