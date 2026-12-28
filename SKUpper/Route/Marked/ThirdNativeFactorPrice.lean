module
public import SKUpper.Route.Marked.ThirdNativeFactorPath
public import SKUpper.Route.Marked.ThirdNativeFactorEndpoint
public import SKUpper.Route.Marked.ThirdNativeEnvelopeSection
public import SKUpper.Route.Marked.ThirdNativeTerminalPathComparison
public import SKUpper.Route.Marked.ThirdNativeQuadraticEnvelope
public import SKUpper.Route.Marked.ThirdNativeJetTape
public import SKUpper.Route.Marked.ThirdNativeTopTape
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private cube_nonneg from SKUpper.Route.Marked.ThirdNativeRankPrice

private theorem factorRate_eq_prod {D p color} (ds : List (FactorTests D p color)) :
    factorRate ds = ∏ t : Fin ds.length, (ds.get t).rate := by
  rw [factorRate,← List.ofFn_getElem_eq_map,List.prod_ofFn]
  rfl

set_option maxHeartbeats 500000 in
private theorem decorated_path_price {D : Trial} {v : ℝ} {p q : Level} {color : Fin 3 → Fin 2}
    {src : SourceChoices D} (factors : FactorEndpointOn D) (hp : v ≤ cdf D p) (hq : v ≤ cdf D q)
    (geometry : RealizedSourceChoices D src) (ds : List (FactorTests D p color))
    (empty : ∀ i, factorTally ds i = 0) {r : Fin 6 → ℝ} {a : ℝ} {ys}
    (initial : ∀ Y ∈ ds.map FactorTests.raw, NativeRankState D p q r ∅ 1 Y.history)
    (path : TerminalPath src [color 0,color 1,color 2] (ds.map FactorTests.raw) r a ys)
    (hR : 0 ≤ factorRate ds) {M : ℝ} (hM : 1 ≤ M) (hm : ∀ z, cube D z ≤ M) :
    |a * endpointFactors ys| ≤ factorRate ds * tapeTopExtension D (M^3) (terminalEnvelope D v p q) r := by
  obtain ⟨es,he,hr,pay,ha⟩ := factorTests_all_three path ds rfl empty
  subst ys
  have allocated t i := ha i t
  have rate : (∏ t : Fin es.length, (es.get t).rate) = factorRate ds := (factorRate_eq_prod es).symm.trans hr
  obtain ⟨phys,low⟩ := factors es pay allocated
  rw [rate] at phys
  by_cases ok : TapeNoActiveTop D r
  · rw [tapeTopExtension,ite_eq_left ok]
    apply path.weighted_meets_le_envelope geometry hp hq hR ok initial
      (fun i => (es.get (pay i)).raw) (fun i => List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩)
      (fun i => factorTestsPair es (pay i) i) (factorTestsPair_distinct es pay allocated) phys
    intro z equal hz
    simpa only [rate] using low z equal (low_strictly_before_band D hz hp)
  · rw [tapeTopExtension,ite_eq_right ok,abs_mul,abs_of_nonneg path.unit.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) path.unit.2).trans
    apply phys.trans
    apply mul_le_mul_of_nonneg_left _ hR
    exact (Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (cube_nonneg D _) _)
        (fun i _ => cubeRoot_le_of_bound hM (hm _))).trans_eq (by simp)

def splitThirdConstant (β : ℝ) : ℝ := thirdStepConstant β ^ 3 * terminalEnvelopeConstant 6

set_option maxHeartbeats 700000 in

theorem splitThird_price {D : Trial} {Δ v A : ℝ} (budget : UniformBudgetOn D Δ v A)
    (hA : 0 ≤ A) (htop : freeMeasure D {1} = 0) (hMap : Measurable (varianceMap D))
    (factors : FactorEndpointOn D) {p q : Level} (hp : v ≤ cdf D p) (hq : v ≤ cdf D q)
    (color : Fin 3 → Fin 2) (src : SourceChoices D) (geometry : RealizedSourceChoices D src)
    (ds : List (FactorTests D p color)) (empty : ∀ i, factorTally ds i = 0)
    (initial : ∀ (r : Fin 6 → ℝ) Y, Y ∈ ds.map FactorTests.raw → NativeRankState D p q r ∅ 1 Y.history)
    (count : ds.length ≤ 2) (arity : ∀ Y ∈ ds, Y.raw.arity ≤ 10) :
    |splitSourceJet src 1 true [color 0,color 1,color 2] (ds.map FactorTests.raw)| ≤
      splitThirdConstant D.β * factorRate ds * (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v A) := by
  let E : (Fin 6 → ℝ) → ℝ := terminalEnvelope D v p q
  let R := factorRate ds
  have hR : 0 ≤ R := by
    rw [show R = factorRate ds from rfl,factorRate_eq_prod]
    exact Finset.prod_nonneg fun i _ => (ds.get i).rate_nonneg
  obtain ⟨M,hM,hm⟩ := cube_uniform_bound D budget.time_pos
  obtain ⟨B,hB⟩ := terminalEnvelope_bounded D v p q 6 budget.time_pos
  let T := M^3
  let read := fun r : Fin 6 → ℝ => R * tapeTopExtension D T E r
  have em : Measurable E := terminalEnvelope_section D v p q 6 budget.time_pos hMap
  have rm : Measurable read := measurable_const.mul (tapeTopExtension_measurable T em)
  have rn (r) : 0 ≤ read r := by
    apply mul_nonneg hR
    unfold tapeTopExtension
    split_ifs
    · exact terminalEnvelope_nonneg D v p q r
    · exact pow_nonneg (zero_le_one.trans hM) _
  have rb (r) : read r ≤ R * max B T := by
    apply mul_le_mul_of_nonneg_left _ hR
    unfold tapeTopExtension
    split_ifs
    · exact (hB r).trans (le_max_left _ _)
    · exact le_max_right _ _
  have J := splitJet_tape_bound src [color 0,color 1,color 2] (ds.map FactorTests.raw) 1 read rm rn rb
    (by simp only [List.length_map,List.length_cons,List.length_nil]; omega)
    (by
      intro Y hy
      obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hy
      have := arity X hX
      simp only [List.length_cons,List.length_nil]
      omega) (by
        intro r a ys path
        rw [one_mul]
        exact decorated_path_price factors hp hq geometry ds empty (initial r) path hR hM hm)
  have eq : (∫ r, read r ∂tapeLaw D 6) = R * ∫ r, E r ∂tapeLaw D 6 := by
    unfold read
    rw [integral_const_mul,integral_congr_ae (tapeTopExtension_ae_eq htop T E)]
  have C : 0 ≤ thirdStepConstant D.β ^ 3 := by unfold thirdStepConstant; positivity
  change |1 * _| ≤ thirdStepConstant D.β ^ 3 * ∫ r, read r ∂tapeLaw D 6 at J
  rw [one_mul,eq] at J
  refine J.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (budget.terminalEnvelope_integral_le hA p q 6).2 hR) C).trans_eq ?_)
  dsimp only [R,splitThirdConstant]
  ring

end SKUpper.Route.MarkedHeat.ThirdNative
