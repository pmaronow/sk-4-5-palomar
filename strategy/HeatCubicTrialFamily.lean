module
public import HeatCubicEndpointFamily

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal CompactShape CompactTree MarkedNames Cavity Placement

variable {O Z : Type} [Fintype O] [MeasurableSpace Z] {n : ℕ}

omit [Fintype O] in
def productEndpointFamily (D : Trial) (φ : ℝ → ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) : EndpointObservable D.N (Name O) :=
  fun t c z =>
    G (old (readName t z))*∏ i∈A,φ (markedFluctuation D i (CompactShape.realize t c) (readName t z))

omit [Fintype O] in
theorem productEndpointFamily_measurable (D : Trial) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (G : Z → (O → Configuration D.N) → ℝ) (hG : ∀ z,Measurable fun x => G x z)
    (A : Labels) (t : CompactShape (Name O)) (z : Outcome (Configuration D.N) t) :
    Measurable (fun p : Z×clocks t => productEndpointFamily D φ (G p.1) A t p.2 z) := by
  have hMean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ := clockBorel t
  let _ := clockSecondCountable t
  unfold productEndpointFamily
  apply Measurable.mul ((hG _).comp measurable_fst)
  apply Finset.measurable_prod
  intro i _
  apply hφ.comp
  simp only [markedFluctuation,shareLeaf_realize]
  split
  · exact measurable_const
  · exact measurable_const.sub ((hMean.comp (continuous_sharedLevel _ _ t)).measurable.comp measurable_snd)

omit [Fintype O] in
def endpointProductMoment (D : Trial) (ht : 0<D.ρ) (φ : ℝ→ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O)) : ℝ :=
  endpointValue (trialCompleted D ht) D.profile.val D.s id (productEndpointFamily D φ G A) T

omit [Fintype O] in
theorem endpointProductMoment_measurable (D : Trial) (ht : 0<D.ρ) (φ : ℝ→ℝ) (hφ : Measurable φ)
    (G : Z → (O → Configuration D.N) → ℝ) (hG : ∀ z,Measurable fun x => G x z)
    (A : Labels) :
    TreeTestMeasurable (fun x => endpointProductMoment D ht φ (G x) A) :=
  endpointValue_family_measurable _ _ _ _ (productEndpointFamily_measurable D φ hφ G hG A)

omit [Fintype O] in
theorem endpointProductMoment_ordered (D : Trial) (ht : 0<D.ρ) (φ : ℝ→ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O)) (hT : T.orderedForks) :
    endpointProductMoment D ht φ G A T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun z => G (old z)*∏ i∈A,φ (markedFluctuation D i T z)) := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  have ho : clockOrdered 0 t c := Sites.forward 0 T (Deletion.from_strict hT)
  conv_lhs => rw [←he,endpointProductMoment,endpointValue_ordered _ _ _ _ _ _ _ ho,mapClocks_id]
  conv_rhs => rw [←he,CompactTree.namedEval_realize]
  rfl

omit [Fintype O] in
theorem endpointProductMoment_bound (D : Trial) (ht : 0<D.ρ) (φ : ℝ→ℝ)
    {B C : ℝ} (_hB : 0≤B) (hC : 0≤C) (hφ : ∀ x,|x|≤2 → |φ x|≤B)
    (G : (O → Configuration D.N) → ℝ) (hG : ∀ z,|G z|≤C)
    (A : Labels) (T : CompactTree (Name O)) :
    ‖endpointProductMoment D ht φ G A T‖≤C*B^A.card := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  rw [←he,endpointProductMoment,endpointValue_realize,mapClocks_id]
  let _ := spinLaw_probability (trialCompleted D ht) D.profile.val D.s t (CompactShape.clip 0 t c)
  refine (norm_integral_le_of_norm_le_const
    (μ := spinLaw (trialCompleted D ht) D.profile.val D.s t (CompactShape.clip 0 t c))
    (.of_forall fun z => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  unfold productEndpointFamily
  rw [Real.norm_eq_abs,abs_mul,Finset.abs_prod,← Finset.prod_const]
  exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => hφ _ (markedFluctuation_abs_le_two D _ i _))) (by positivity) hC

def endpointCubicTest (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n) (φ : ℝ→ℝ)
    (G : (O → Configuration D.N) → ℝ) (L : (O→Bool)→ℝ) (A : Labels) (T : CompactTree (Name O)) : ℝ :=
  scalarFactor Q D.profile.val L A T * endpointProductMoment D ht φ G A T

omit [Fintype O] in
theorem endpointCubicTest_measurable (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n) (φ : ℝ→ℝ) (hφ : Measurable φ)
    (G : Z → (O → Configuration D.N) → ℝ) (hG : ∀ z,Measurable fun x => G x z)
    (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1) (A : Labels) :
    TreeTestMeasurable (fun x => endpointCubicTest D ht Q φ (G x) L A) := by
  intro t
  exact (((scalar_admissible Q D.profile.val L hL A).meas t).comp measurable_snd).mul
    (endpointProductMoment_measurable D ht φ hφ G hG A t)

omit [Fintype O] in
theorem endpointCubicTest_bound (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n) (φ : ℝ→ℝ)
    {B C : ℝ} (_hB : 0≤B) (hC : 0≤C) (hφ : ∀ x,|x|≤2 → |φ x|≤B)
    (G : (O → Configuration D.N) → ℝ) (hG : ∀ z,|G z|≤C)
    (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1) (A : Labels) (T : CompactTree (Name O)) :
    ‖endpointCubicTest D ht Q φ G L A T‖≤cumulantBound A*(C*B^A.card) := by
  unfold endpointCubicTest
  rw [norm_mul,Real.norm_eq_abs (scalarFactor _ _ _ _ _)]
  exact mul_le_mul (abs_scalarFactor _ _ _ hL _ _)
    (endpointProductMoment_bound D ht φ _hB hC hφ G hG A T) (norm_nonneg _) (by positivity)

omit [Fintype O] in
theorem endpointCubicTest_run (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (L : (O→Bool)→ℝ) (A : Labels)
    (T : CompactTree (Name O)) (hT : T.orderedForks) :
    T.run (.ofFree D.s (freeMeasure D)) 0 (tags marks A) (endpointCubicTest D ht Q id G L A) =
      productResponse D ht Q G L T A := by
  unfold productResponse
  apply Sites.run_congr (keep := fun _ => False) _ (fun _ _ => id) _ _ hT
  intro U ho _ _
  simp only [endpointCubicTest,endpointProductMoment_ordered D ht id G A U ho,productMoment,id_eq]

end
end SKSharp.Heat.Sites
