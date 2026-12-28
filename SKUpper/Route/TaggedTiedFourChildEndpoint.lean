module
public import SKUpper.Route.TaggedTiedFourChildRankLaw
public import SKUpper.Route.TaggedTiedFourPairSuffixScore
import all SKUpper.Route.TaggedTiedFourOldSeparatePrice
import all SKUpper.Assemblies.VI.ReservedAddressRankIntegralV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route

open private tiedFourRankName_embedding from SKUpper.Route.TaggedTiedFourOldSeparatePrice
open private addressChoice_singletons from SKUpper.Assemblies.VI.ReservedAddressRankIntegralV4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem tiedFour_twoLeafChild_centeredEndpoint_of_sections {D : Trial}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    {v k : ℕ} (T : MarkedSkeleton v k) (root split : Fin (v+1)) (l r : Fin k)
    (child : TiedFourTwoLeafChild T root split l r)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ T.level split)
    (x : ℝ) (F : AddressChoice v → ℝ)
    (intF : Integrable F ((addressRankMeasure D T).restrict (tiedFourChildRankCone D T split)))
    (readSplit :
      let a := varianceMap D (T.level root)
      let b := varianceMap D (T.level split)
      F (.inl split) = scalarColumnTransition D a b (fun y => scalarColumnGradient D b y ^ 3) x)
    (readStem :
      let s := T.level root
      let t := T.level split
      let a := varianceMap D s
      let b := varianceMap D t
      ∀ᵐ w ∂(freeRanks D.s).restrict {w | s < freeQuantile D w ∧ freeQuantile D w < t},
        let q := varianceMap D (freeQuantile D w)
        F (.inr (split,w)) = scalarColumnTransition D a q
          (fun y => scalarColumnGradient D q y * tiedFourPairContinuation D q b y) x)
    (readEnds :
      let a := varianceMap D (T.level root)
      let t := T.level split
      let b := varianceMap D t
      ∀ i ∈ ({l,r} : Finset (Fin k)),
        ∀ᵐ w ∂(freeRanks D.s).restrict {w | t < freeQuantile D w},
          let q := varianceMap D (freeQuantile D w)
          F (.inr (T.terminal i,w)) = scalarColumnTransition D a b
            (fun y => scalarColumnGradient D b y * tiedFourPairContinuation D b q y) x) :
    let s := T.level root
    let t := T.level split
    let a := varianceMap D s
    let b := varianceMap D t
    let u := scalarColumnGradient D
    (∑ i : Fin k, if onAncestry T split (T.terminal i) then u a x else 0) -
      (∫ z in tiedFourChildRankCone D T split, F z ∂addressRankMeasure D T) -
      cdf D s * u a x * tiedFourPairContinuation D a b x =
      deriv (tiedFourPairContinuation D a b) x := by
  intro s t a b u
  let stem := {w | s < freeQuantile D w ∧ freeQuantile D w < t}
  let ends := {w | t < freeQuantile D w}
  let M := (addressRankMeasure D T).restrict (tiedFourChildRankCone D T split)
  let E := ENNReal.ofReal (cdf D t) • Measure.dirac (.inl split : AddressChoice v)
  let I := ((freeRanks D.s).restrict stem).map (fun w => (Sum.inr (split,w) : AddressChoice v))
  let R (i : Fin k) := ((freeRanks D.s).restrict ends).map
    (fun w => (Sum.inr (T.terminal i,w) : AddressChoice v))
  let h := fun w => varianceMap D (freeQuantile D w)
  let yStem := fun w => scalarColumnTransition D a (h w)
    (fun y => u (h w) y * tiedFourPairContinuation D (h w) b y) x
  let yEnd := fun w => scalarColumnTransition D a b
    (fun y => u b y * tiedFourPairContinuation D b (h w) y) x
  let ySplit := scalarColumnTransition D a b (fun y => u b y^3) x
  have hM : M = (E + I) + (R l + R r) := tiedFour_twoLeafChild_rankLaw D T root split l r child hatom
  change Integrable F M at intF
  rw [hM] at intF
  obtain ⟨hEI,hR⟩ := integrable_add_measure.mp intF
  obtain ⟨hE,hI⟩ := integrable_add_measure.mp hEI
  obtain ⟨hL,hR'⟩ := integrable_add_measure.mp hR
  have read_E : (∫ z, F z ∂E) = cdf D t * ySplit := by
    let _ := addressChoice_singletons v
    have hc : 0 ≤ cdf D t := Paper.parisiCDF_nonneg _ _
    have hRead : F (.inl split) = ySplit := readSplit
    change (∫ z, F z ∂(ENNReal.ofReal (cdf D t) • Measure.dirac (.inl split))) = _
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc,integral_dirac,smul_eq_mul,hRead]
  have read_I : (∫ z, F z ∂I) = ∫ w in stem, yStem w ∂freeRanks D.s :=
    ((tiedFourRankName_embedding split).integral_map F).trans (integral_congr_ae readStem)
  have read_R (i : Fin k) (hi : i ∈ ({l,r} : Finset (Fin k))) :
      (∫ z, F z ∂(R i)) = ∫ w in ends, yEnd w ∂freeRanks D.s :=
    ((tiedFourRankName_embedding (T.terminal i)).integral_map F).trans
      (integral_congr_ae (readEnds i hi))
  have readMeasure : (∫ z, F z ∂M) =
      cdf D t * ySplit + (∫ w in stem, yStem w ∂freeRanks D.s) +
        2 * (∫ w in ends, yEnd w ∂freeRanks D.s) := by
    rw [hM,integral_add_measure hEI hR,integral_add_measure hE hI,
      integral_add_measure hL hR',read_E,read_I,read_R l (by simp),read_R r (by simp)]
    ring
  have old (i : Fin k) : onAncestry T split (T.terminal i) ↔ i ∈ ({l,r} : Finset (Fin k)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hi
      rcases child.exhaustive (T.terminal i) hi with he|he|he
      · have hn : T.level split = 1 := he ▸ T.ends i
        exact (child.split_below_terminal.ne hn).elim
      · exact Or.inl (child.left_name i he)
      · exact Or.inr (child.right_name i he)
    · rintro (hn|hn)
      · rw [hn]
        have h := Subdivision.ancestry_parent T (T.terminal l)
        rwa [child.left_parent] at h
      · rw [hn]
        have h := Subdivision.ancestry_parent T (T.terminal r)
        rwa [child.right_parent] at h
  have hlr : l ≠ r := fun e => child.distinct (congrArg T.terminal e)
  have oldPrice : (∑ i : Fin k, if onAncestry T split (T.terminal i) then u a x else 0) =
      2 * u a x := by
    simp_rw [old]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (· ∈ ({l,r} : Finset (Fin k))) = {l,r} := by
      ext i
      simp
    rw [he,Finset.sum_pair hlr]
    ring
  have hs : s < t := by
    have h := (T.parentEarlier split child.split_nonroot).2
    rwa [child.split_parent] at h
  have hD := tiedFourPairContinuation_deriv_eq_allRankRows clock flow hN hs x
  change _ = 2 * u a x - cdf D t * ySplit - 2 * (∫ w in ends, yEnd w ∂freeRanks D.s) -
    cdf D s * u a x * tiedFourPairContinuation D a b x - ∫ w in stem, yStem w ∂freeRanks D.s at hD
  change (_ - ∫ z, F z ∂M) - _ = _
  rw [oldPrice,readMeasure,hD]
  ring

end SKUpper.Route
