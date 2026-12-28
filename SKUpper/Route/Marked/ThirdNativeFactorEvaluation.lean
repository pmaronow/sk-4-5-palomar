module
public import SKUpper.Route.Marked.ThirdNativeFactorTests
public import SKUpper.Route.Marked.ThirdNativeLast
public import SKUpper.Route.Marked.ThirdNativeRankPrice

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

def factorTestsPair {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (t : Fin ds.length) (i : Fin 3) :
    EndPair (ds.get t).raw.arity :=
  ((ds.get t).slots i).getD (⟨0,(ds.get t).pos⟩,⟨0,(ds.get t).pos⟩)

theorem factorTestsPair_some {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (t : Fin ds.length) (i : Fin 3)
    (h : ((ds.get t).slots i).isSome = true) : (ds.get t).slots i = some (factorTestsPair ds t i) := by
  unfold factorTestsPair
  cases e : (ds.get t).slots i <;> simp_all

theorem factorTestsPair_distinct {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (pay : Fin 3 → Fin ds.length)
    (allocated : ∀ t i, ((ds.get t).slots i).isSome = true ↔ t = pay i) (i : Fin 3) :
    (factorTestsPair ds (pay i) i).1 ≠ (factorTestsPair ds (pay i) i).2 :=
  (ds.get (pay i)).distinct _ _ (factorTestsPair_some ds _ _ ((allocated _ _).2 rfl))

private theorem factorTestsSlot_none {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (pay : Fin 3 → Fin ds.length)
    (allocated : ∀ t i, ((ds.get t).slots i).isSome = true ↔ t = pay i)
    (t : Fin ds.length) (i : Fin 3) (h : t ≠ pay i) : (ds.get t).slots i = none := by
  cases e : (ds.get t).slots i with
  | none => rfl
  | some p => exact (h ((allocated t i).1 (by rw [e]; rfl))).elim

def factorTagPairs {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (X : FactorTests D original color) (c : Fin 2) : List (EndPair X.raw.arity) :=
  if c = 0 then X.tag.toList else []

theorem factorTagPairs_level {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (X : FactorTests D original color) (c : Fin 2) {e : EndPair X.raw.arity}
    (he : e ∈ factorTagPairs X c) : pairMeet X.raw.history.original e = original := by
  unfold factorTagPairs at he
  split_ifs at he
  · exact X.tagMeet e (by simpa using he)
  · exact (List.not_mem_nil he).elim

private def probePairValue (D : Trial) {k : ℕ} (c : Fin 2) (σ : Fin k → SourceSpin D) (p : EndPair k) : ℝ :=
  sourceProbeFeature D c (σ p.1) * sourceProbeFeature D c (σ p.2)

private theorem allocated_color_product {I : Type*} [DecidableEq I] {D : Trial} {k : ℕ}
    (pay : Fin 3 → I) (t : I) (p : Fin 3 → EndPair k) (color : Fin 3 → Fin 2)
    (high : Fin 2 → List (EndPair k)) (c : Fin 2) (σ : Fin k → SourceSpin D) :
    pairBitProduct (allocatedRoster pay t p color high c) (fun j => σ j (probeSite D c)) =
      (∏ i : Fin 3, if pay i = t ∧ color i = c then probePairValue D c σ (p i) else 1) *
        pairBitProduct (high c) (fun j => σ j (probeSite D c)) := by
  let L := ((allocatedIndices pay t).filter fun i => decide (color i = c))
  let f (i : Fin 3) := probePairValue D c σ (p i)
  have nodup : L.Nodup := by
    apply List.Nodup.filter
    apply List.Nodup.filter
    decide
  have eq : L.toFinset = Finset.univ.filter (fun i => pay i = t ∧ color i = c) := by
    ext i
    simp only [List.mem_toFinset, L, allocatedIndices, List.mem_filter, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have mem : i ∈ ([0,1,2] : List (Fin 3)) := by fin_cases i <;> decide
    simp only [mem, true_and]
  unfold allocatedRoster pairBitProduct
  rw [List.map_append,List.prod_append,List.map_map]
  change (L.map f).prod * _ = _
  rw [← List.prod_toFinset f nodup,eq,Finset.prod_filter]

set_option maxHeartbeats 850000 in
theorem factor_scalar_eq_allocated {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (pay : Fin 3 → Fin ds.length)
    (allocated : ∀ t i, ((ds.get t).slots i).isSome = true ↔ t = pay i) (t : Fin ds.length) :
    originalTestValue D (sourceFace 0 0) (ds.get t).raw.history.original (ds.get t).raw.scalarTest =
      scalarFactorValue D (ds.get t).raw.history
        (allocatedRoster pay t (factorTestsPair ds t) color (factorTagPairs (ds.get t))) := by
  let X := ds.get t
  apply congrArg (originalTestValue D (sourceFace 0 0) X.raw.history.original)
  funext σ
  have hx (i : Fin 3) : bitSlot D (color i) (X.slots i) σ =
      (if pay i = t ∧ color i = 0 then probePairValue D 0 σ (factorTestsPair ds t i) else 1) *
      (if pay i = t ∧ color i = 1 then probePairValue D 1 σ (factorTestsPair ds t i) else 1) := by
    by_cases h : t = pay i
    · have e : X.slots i = some (factorTestsPair ds t i) := factorTestsPair_some ds t i ((allocated t i).2 h)
      rw [e]
      have hp : pay i = t := h.symm
      generalize hc : color i = c
      fin_cases c <;> simp [hp,bitSlot,probePairValue]
    · have e : X.slots i = none := factorTestsSlot_none ds pay allocated t i h
      rw [e]
      simp [bitSlot,Ne.symm h]
  have tag₀ : pairBitProduct (factorTagPairs X 0) (fun j => σ j (probeSite D 0)) = bitSlot D 0 X.tag σ := by
    cases h : X.tag <;> simp [factorTagPairs,h,bitSlot,pairBitProduct,sourceProbeFeature]
  have tag₁ : pairBitProduct (factorTagPairs X 1) (fun j => σ j (probeSite D 1)) = 1 := by
    simp [factorTagPairs,show (1 : Fin 2) ≠ 0 by decide,pairBitProduct]
  rw [X.scalar]
  simp_rw [hx]
  rw [Finset.prod_mul_distrib]
  change _ = pairBitProduct (allocatedRoster pay t (factorTestsPair ds t) color (factorTagPairs X) 0) _ *
    pairBitProduct (allocatedRoster pay t (factorTestsPair ds t) color (factorTagPairs X) 1) _
  rw [allocated_color_product,allocated_color_product,tag₀,tag₁,mul_one]
  ring

theorem factor_slot_product_bound {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (pay : Fin 3 → Fin ds.length)
    (allocated : ∀ t i, ((ds.get t).slots i).isSome = true ↔ t = pay i)
    (σ : ∀ t : Fin ds.length, Fin (ds.get t).raw.arity → SourceSpin D) :
    let δ (i : Fin 3) := let p := factorTestsPair ds (pay i) i
      |restoredDefect D true (pairMeet (ds.get (pay i)).raw.history.original p)
        (σ (pay i) p.1) (σ (pay i) p.2)|
    |∏ t : Fin ds.length, (ds.get t).raw.restTest (σ t)| ≤
      (∏ t : Fin ds.length, (ds.get t).rate) * (δ 0 * (δ 1 * δ 2)) := by
  intro δ
  let g (t : Fin ds.length) (i : Fin 3) := restSlot D (ds.get t).raw.history ((ds.get t).slots i) (σ t)
  have h (i : Fin 3) : (∏ t : Fin ds.length, g t i) = δ i := by
    rw [Finset.prod_eq_single (pay i)]
    · simp only [g, factorTestsPair_some ds (pay i) i ((allocated _ _).2 rfl), restSlot, Option.elim_some]
      rfl
    · intro t _ ht
      change restSlot D (ds.get t).raw.history ((ds.get t).slots i) (σ t) = 1
      rw [factorTestsSlot_none ds pay allocated t i ht]
      rfl
    · exact fun bad => (bad (Finset.mem_univ _)).elim
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    fun t _ => (ds.get t).rest (σ t)).trans_eq ?_
  change (∏ t, (ds.get t).rate * ∏ i, g t i) = _
  rw [Finset.prod_mul_distrib,Finset.prod_comm]
  simp only [h,Fin.prod_univ_three,mul_assoc]

private theorem factorTests_toList_length {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (X : FactorTests D original color) (c : Fin 2) : (factorTagPairs X c).length ≤ 1 := by
  unfold factorTagPairs
  split_ifs
  · cases X.tag <;> simp
  · simp

theorem factorTests_color_length {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (pay : Fin 3 → Fin ds.length) (t : Fin ds.length) (c : Fin 2) :
    (allocatedRoster pay t (factorTestsPair ds t) color (factorTagPairs (ds.get t)) c).length ≤ 4 := by
  unfold allocatedRoster
  rw [List.length_append,List.length_map]
  have hl : (allocatedIndices pay t).length ≤ 3 := List.length_filter_le ..
  have hF := (List.length_filter_le (fun i => decide (color i = c)) (allocatedIndices pay t)).trans hl
  have hTag := factorTests_toList_length (ds.get t) c
  omega

theorem factorEndpoint_finprod {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) :
    endpointFactors (ds.map FactorTests.raw) = ∏ t : Fin ds.length, (ds.get t).raw.value 1 := by
  rw [endpointFactors,List.map_map,← List.ofFn_getElem_eq_map,List.prod_ofFn]
  rfl

set_option maxHeartbeats 950000 in

theorem factorTests_endpoint {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (endpoint : PhysicalSourceEndpointStatement) {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (pay : Fin 3 → Fin ds.length)
    (allocated : ∀ t i, ((ds.get t).slots i).isSome = true ↔ t = pay i) :
    let R := ∏ t : Fin ds.length, (ds.get t).rate
    let value := endpointFactors (ds.map FactorTests.raw)
    let meets := fun i => pairMeet (ds.get (pay i)).raw.history.original (factorTestsPair ds (pay i) i)
    (|value| ≤ R * ∏ i, cube D (meets i) ^ (1/3 : ℝ)) ∧
      ∀ z, (∀ i, meets i = z) → z < original →
        |value| ≤ R * ((cutCost D 8 * (varianceMap D z : ℝ)) * cube D z) ∨
          ∃ Y ∈ ds.map FactorTests.raw, ThreeChildrenAt Y.history.original.level Y.history.original.tree z := by
  intro R value meets
  let k := fun t : Fin ds.length => (ds.get t).raw.arity
  let H := fun t : Fin ds.length => (ds.get t).raw.history
  let f := fun t : Fin ds.length => (ds.get t).raw.restTest
  let pairs := factorTestsPair ds
  let high := fun t : Fin ds.length => factorTagPairs (ds.get t)
  let P := fun t : Fin ds.length => allocatedRoster pay t (pairs t) color (high t)
  have hR : 0 ≤ R := Finset.prod_nonneg fun t _ => (ds.get t).rate_nonneg
  have read : value = ∏ t : Fin ds.length,
      scalarFactorValue D (H t) (P t) * originalTestValue D (sourceFace 0 1) (H t).original (f t) := by
    rw [show value = endpointFactors (ds.map FactorTests.raw) from rfl,factorEndpoint_finprod]
    apply Finset.prod_congr rfl
    intro t _
    exact congrArg (· * _) (factor_scalar_eq_allocated ds pay allocated t)
  have hRest := physical_product_three dom endpoint k H pay
    (fun j => (pairs (pay j) j).1) (fun j => (pairs (pay j) j).2)
    (factorTestsPair_distinct ds pay allocated) f hR (by
      intro σ
      simpa only [f,H,pairs,Prod.mk.eta] using factor_slot_product_bound ds pay allocated σ)
  constructor
  · rw [read,Finset.prod_mul_distrib,abs_mul]
    have hUnit : |∏ t : Fin ds.length, scalarFactorValue D (H t) (P t)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun t _ => abs_nonneg _) fun t _ => scalarFactor_abs_le_one dom clock mass _ _
    apply (mul_le_of_le_one_left (abs_nonneg _) hUnit).trans
    simpa only [cube, meets,H,pairs,Prod.mk.eta,Fin.prod_univ_three,mul_assoc] using hRest
  · intro z equal above
    have higher (t : Fin ds.length) (c : Fin 2) (e : EndPair (k t)) (he : e ∈ high t c) :
        z < pairMeet (H t).original e := (factorTagPairs_level (ds.get t) c he).symm ▸ above
    have bound := allocatedEndpoint_low_or_threeChildren dom clock mass endpoint k H pay pairs color high z
      (factorTestsPair_distinct ds pay allocated) equal higher (factorTests_color_length ds pay) f hR (by
        intro σ
        have h := factor_slot_product_bound ds pay allocated σ
        simpa only [meets,f,H,pairs,equal] using h)
    rw [read]
    apply bound.imp
    · intro h
      simpa only [cube,mul_left_comm,mul_assoc] using h
    · rintro ⟨t,h⟩
      exact ⟨(ds.get t).raw,List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩,h⟩

private theorem factorEndpoint_abs_split {D : Trial} {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) :
    |endpointFactors (ds.map FactorTests.raw)| =
      |∏ t : Fin ds.length, originalTestValue D (sourceFace 0 0) (ds.get t).raw.history.original
        (ds.get t).raw.scalarTest| *
      |∏ t : Fin ds.length, originalTestValue D (sourceFace 0 1) (ds.get t).raw.history.original
        (ds.get t).raw.restTest| := by
  rw [factorEndpoint_finprod]
  simp only [SplitRawTreeTest.value,Finset.prod_mul_distrib,abs_mul]

set_option maxHeartbeats 950000 in

theorem factorTests_endpoint_of_cut {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (endpoint : PhysicalSourceEndpointStatement)
    {original : Level} {color : Fin 3 → Fin 2}
    (ds : List (FactorTests D original color)) (pay : Fin 3 → Fin ds.length)
    (allocated : ∀ t i, ((ds.get t).slots i).isSome = true ↔ t = pay i)
    (unit : |∏ t : Fin ds.length, originalTestValue D (sourceFace 0 0) (ds.get t).raw.history.original
      (ds.get t).raw.scalarTest| ≤ 1)
    (cut : ∀ z, (∀ i, pairMeet (ds.get (pay i)).raw.history.original (factorTestsPair ds (pay i) i) = z) →
      z < original →
      |∏ t : Fin ds.length, originalTestValue D (sourceFace 0 0) (ds.get t).raw.history.original
        (ds.get t).raw.scalarTest| ≤ cutCost D 8 * (varianceMap D z : ℝ) ∨
        ∃ Y ∈ ds.map FactorTests.raw, ThreeChildrenAt Y.history.original.level Y.history.original.tree z) :
    let R := ∏ t : Fin ds.length, (ds.get t).rate
    let value := endpointFactors (ds.map FactorTests.raw)
    let meets := fun i => pairMeet (ds.get (pay i)).raw.history.original (factorTestsPair ds (pay i) i)
    (|value| ≤ R * ∏ i, cube D (meets i) ^ (1/3 : ℝ)) ∧
      ∀ z, (∀ i, meets i = z) → z < original →
        |value| ≤ R * ((cutCost D 8 * (varianceMap D z : ℝ)) * cube D z) ∨
          ∃ Y ∈ ds.map FactorTests.raw, ThreeChildrenAt Y.history.original.level Y.history.original.tree z := by
  intro R value meets
  let k := fun t : Fin ds.length => (ds.get t).raw.arity
  let H := fun t : Fin ds.length => (ds.get t).raw.history
  let f := fun t : Fin ds.length => (ds.get t).raw.restTest
  let pairs := factorTestsPair ds
  have hR : 0 ≤ R := Finset.prod_nonneg fun t _ => (ds.get t).rate_nonneg
  have rest : |∏ t : Fin ds.length, originalTestValue D (sourceFace 0 1) (H t).original (f t)| ≤
      R * ∏ i, cube D (meets i) ^ (1/3 : ℝ) := by
    have h := physical_product_three dom endpoint k H pay
      (fun j => (pairs (pay j) j).1) (fun j => (pairs (pay j) j).2)
      (factorTestsPair_distinct ds pay allocated) f hR (by
        intro σ
        simpa only [f,H,pairs,Prod.mk.eta] using factor_slot_product_bound ds pay allocated σ)
    simpa only [cube,meets,H,pairs,Prod.mk.eta,Fin.prod_univ_three,mul_assoc] using h
  have ev := factorEndpoint_abs_split ds
  constructor
  · change |endpointFactors (ds.map FactorTests.raw)| ≤ _
    rw [ev]
    exact (mul_le_of_le_one_left (abs_nonneg _) unit).trans rest
  · intro z same above
    refine (cut z same above).imp_left ?_
    intro sc
    change |endpointFactors (ds.map FactorTests.raw)| ≤ _
    rw [ev]
    have hn : 0 ≤ cube D z := MeasureTheory.integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
    have exp : (∏ _ : Fin 3, cube D z ^ (1/3 : ℝ)) = cube D z := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.rpow_natCast,← Real.rpow_mul hn]
      norm_num
    simp_rw [same] at rest
    rw [exp] at rest
    exact (mul_le_mul sc rest (abs_nonneg _) ((abs_nonneg _).trans sc)).trans_eq (by ring)

end SKUpper.Route.MarkedHeat.ThirdNative
