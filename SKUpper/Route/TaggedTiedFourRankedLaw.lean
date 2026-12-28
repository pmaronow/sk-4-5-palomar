module
public import SKUpper.Route.TaggedTiedFourConditional
public import SKUpper.MarkedAdapters.NativeCanonicalFutureArmV4
import all SKUpper.Route.TaggedTiedFourConditional
import all SKUpper.Assemblies.III.TaggedLaterV3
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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev linearOne : FiniteTerminalGenealogy 1 := .advance .leaf
private abbrev linearTwo : FiniteTerminalGenealogy 2 := .advance linearOne
private abbrev linearThree : FiniteTerminalGenealogy 3 := .advance linearTwo
private abbrev firstArm : FiniteTerminalGenealogy 3 := .advance (.fork linearTwo linearTwo)
private abbrev secondArm : FiniteTerminalGenealogy 3 := .advance (.advance (.fork linearOne linearOne))
private abbrev rankedStar : FiniteTerminalGenealogy 4 :=
  .advance (.fork (.fork firstArm secondArm) (.fork linearThree linearThree))

private def rankedSchedule (s p q : Level) : ℕ → Level
  | 0 => 1
  | 1 => q
  | 2 => p
  | 3 => s
  | _ + 4 => 0

private theorem rankedSchedule_antitone {s p q : Level} (hs : s ≤ p) (hp : p ≤ q) :
    Antitone (rankedSchedule s p q) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact q.property.2
  | 1 => exact hp
  | 2 => exact hs
  | 3 => exact s.property.1
  | _+4 => exact le_rfl

private def rankedOriginal {s p q : Level} (hs : s ≤ p) (hp : p ≤ q) : OriginalTree 6 :=
  ⟨4,rankedStar,rankedSchedule s p q,⟨rankedSchedule_antitone hs hp,rfl,rfl⟩,starSixLabels⟩

def tiedFourRankMeet (s p q : Level) (i j : Fin 6) : Level :=
  if i = j then 1 else if i.val < 2 ∧ j.val < 2 then p
    else if (2 ≤ i.val ∧ i.val < 4) ∧ (2 ≤ j.val ∧ j.val < 4) then q else s

private theorem rankedOriginal_meets {s p q : Level} (hs : s ≤ p) (hp : p ≤ q)
    (i j : Fin 6) :
    pairMeet (rankedOriginal hs hp) (i,j) = tiedFourRankMeet s p q i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem rowLinearOne (R : CascadeRow 1) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) :
    rowSpinKernel R q (rowScheduleKernel R q) linearOne = rowTerminalFromV3 R (q 1) := by
  rw [rowSpinKernel_advance_fixed R hR q hq,rowSpinKernel_leaf,h0]
  rfl

private theorem rowLinearTwo (R : CascadeRow 1) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) :
    rowSpinKernel R q (rowScheduleKernel R q) linearTwo = rowTerminalFromV3 R (q 2) := by
  have hi : q 1 ≤ 1 := h0 ▸ hq (by decide : 0 ≤ 1)
  rw [rowSpinKernel_advance_fixed R hR q hq,rowLinearOne R hR q hq h0,
    rowTerminalFromV3,Kernel.comp_assoc,rowFieldEndpointV3_comp R hR _ _ _ (hq (by decide : 1 ≤ 2)) hi]
  rfl

private theorem rowLinearThree (R : CascadeRow 1) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) :
    rowSpinKernel R q (rowScheduleKernel R q) linearThree = rowTerminalFromV3 R (q 3) := by
  have hi : q 2 ≤ 1 := h0 ▸ hq (by decide : 0 ≤ 2)
  rw [rowSpinKernel_advance_fixed R hR q hq,rowLinearTwo R hR q hq h0,
    rowTerminalFromV3,Kernel.comp_assoc,rowFieldEndpointV3_comp R hR _ _ _ (hq (by decide : 2 ≤ 3)) hi]
  rfl

private theorem rowFirstArm (R : CascadeRow 1) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) :
    rowSpinKernel R q (rowScheduleKernel R q) firstArm =
      nativeFuturePairKernelV4 R (q 3) (q 2) := by
  rw [rowSpinKernel_advance_fixed R hR q hq,
    rowSpinKernel_fork R q _ (Subdivision.rowScheduleKernel_markov_admissible R hR q hq),
    rowLinearTwo R hR q hq h0]
  rfl

private theorem rowSecondArm (R : CascadeRow 1) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) :
    rowSpinKernel R q (rowScheduleKernel R q) secondArm =
      nativeFuturePairKernelV4 R (q 3) (q 1) := by
  rw [rowSpinKernel_advance_fixed R hR q hq,rowSpinKernel_advance_fixed R hR q hq,
    rowSpinKernel_fork R q _ (Subdivision.rowScheduleKernel_markov_admissible R hR q hq),
    rowLinearOne R hR q hq h0,Kernel.comp_assoc,
    rowFieldEndpointV3_comp R hR _ _ _ (hq (by decide : 2 ≤ 3)) (hq (by decide : 1 ≤ 2))]
  rfl

theorem tiedForkSix_conditionalRankedLaw {D : Trial} {s p q : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (hs : s ≤ p) (hp : p ≤ q) {k : ℕ} (G : OriginalTree k) (pick : Fin 6 ↪ Fin k)
    (meets : ∀ i j, pairMeet G (pick i,pick j) = tiedFourRankMeet s p q i j)
    (f : (Fin 6 → Configuration 1) → ℝ) :
    let R := responseScalarRow D
    let a := varianceMap D s
    let b := varianceMap D p
    let c := varianceMap D q
    let T := rowTerminalFromV3 R a
    let P := nativeFuturePairKernelV4 R a b
    let Q := nativeFuturePairKernelV4 R a c
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    (∫ z, f z ∂tiedForkSelectedSpinLaw D G pick) =
      ∫ x, (∫ z : TiedForkSixSpins, f (tiedForkSixVector z)
        ∂((P x).prod (Q x)).prod ((T x).prod (T x))) ∂μ := by
  let R := responseScalarRow D
  let mono := clock.1.2.2.2.2.1.monotone
  let a := varianceMap D s
  let b := varianceMap D p
  let c := varianceMap D q
  let G' := imageOriginal D G mono clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1
  let hR := responseScalarRow_admissible D clock
  have hab : a ≤ b := mono hs
  have hbc : b ≤ c := mono hp
  let Q₀ := rankedSchedule a b c
  have hQ : Antitone Q₀ := rankedSchedule_antitone hab hbc
  have h0 : Q₀ 0 = 1 := rfl
  let T := rowTerminalFromV3 R a
  let P := nativeFuturePairKernelV4 R a b
  let Q := nativeFuturePairKernelV4 R a c
  let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
  have hMeet (i j : Fin 6) :
      pairMeet G' (pick i,pick j) = pairMeet (rankedOriginal hab hbc) (i,j) := by
    rw [rankedOriginal_meets]
    change varianceMap D (pairMeet G (pick i,pick j)) = _
    rw [meets i j]
    unfold tiedFourRankMeet
    split_ifs with h
    · exact clock.1.2.2.2.2.2.2.1
    all_goals rfl
  have hsame := selectedTerminalLaw_eq_of_meets R hR G' (rankedOriginal hab hbc)
    pick id (by decide) (fun _ _ => pick.injective.eq_iff) hMeet
  let K := (P ×ₖ Q) ×ₖ (T ×ₖ T)
  let U := rawLaw R Q₀ rankedStar
  let _ := rootEntranceLaw_probability R hR
  let _ : IsMarkovKernel (rowFieldEndpointV3 R 0 a) := rowEndpoint_markov R hR a.property.1
  let _ := rowTerminalFromV3_markov R hR a
  let _ := nativeFuturePairKernelV4_markov R hR a b hab
  let _ := nativeFuturePairKernelV4_markov R hR a c (hab.trans hbc)
  have law : U.map (fun z => spins rankedStar z.2) = K ∘ₘ μ := by
    rw [show U = rawLaw R Q₀ rankedStar from rfl,rawLaw_map_spins R hR Q₀ hQ]
    have hm := Subdivision.rowScheduleKernel_markov_admissible R hR Q₀ hQ
    rw [rowSpinKernel_advance_fixed R hR Q₀ hQ,← Measure.comp_assoc]
    change rowSpinKernel R Q₀ (rowScheduleKernel R Q₀)
      (.fork (.fork firstArm secondArm) (.fork linearThree linearThree)) ∘ₘ μ = K ∘ₘ μ
    apply congrArg (fun κ : Kernel (RowEntrance 1) TiedForkSixSpins => κ ∘ₘ μ)
    rw [rowSpinKernel_fork R Q₀ _ hm,rowSpinKernel_fork R Q₀ _ hm,rowSpinKernel_fork R Q₀ _ hm,
      rowFirstArm R hR Q₀ hQ h0,rowSecondArm R hR Q₀ hQ h0,rowLinearThree R hR Q₀ hQ h0]
    rfl
  have hm : Measurable (fun (z : RawSample 1 rankedStar) => spins rankedStar z.2) :=
    (measurable_spins rankedStar).comp measurable_snd
  have hmap : selectedTerminalLaw R (rankedOriginal hab hbc) id = (K ∘ₘ μ).map tiedForkSixVector := by
    rw [← law,Measure.map_map (measurable_of_finite tiedForkSixVector) hm]
    change U.map (fun (z : RawSample 1 rankedStar) i => spinAt (T := rankedStar) (starSixLabels i) z.2) = U.map _
    apply congrArg (fun g => U.map g)
    funext z i
    fin_cases i <;> rfl
  change (∫ z, f z ∂selectedTerminalLaw R G' pick) = _
  rw [hsame,hmap,integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_measureComp _ _ (Integrable.of_finite (f := fun z => f (tiedForkSixVector z)))]
  simp only [K,Kernel.prod_apply]
  rfl

end SKUpper.Route
