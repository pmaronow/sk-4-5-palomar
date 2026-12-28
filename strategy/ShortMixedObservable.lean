module
public import SitesMoving
public import ShortMixedPerm
public import HeatPruneEndpoint
public import EnergyTrimClock

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule SpinGlass.Targets Thermal

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n : ℕ}

def jointPhysicalTest (D : Trial) (G : (O → Configuration D.N) → ℝ) (A : Labels) :
    EndpointObservable D.N (Name O) :=
  fun t c σ => G (old (readName t σ)) * ∏ i ∈ A,
    if coincide (mark i false) (mark i true) t then 0 else
      atPair i (readName t σ) -
        expectedSelfOverlap D ((CompactShape.realize t c).sharedLevel (mark i false) (mark i true))

theorem jointPhysicalTest_continuous (D : Trial) (G : (O → Configuration D.N) → ℝ) (A : Labels)
    (t : CompactShape (Name O)) (σ : Outcome (Configuration D.N) t) :
    Continuous (fun c => jointPhysicalTest D G A t c σ) := by
  have hg : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold jointPhysicalTest
  apply Continuous.mul continuous_const
  apply continuous_finsetProd
  intro i _
  split
  · exact continuous_const
  · exact continuous_const.sub (hg.comp (continuous_sharedLevel (mark i false) (mark i true) t))

theorem jointPhysicalTest_bound (D : Trial) (G : (O → Configuration D.N) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C) (A : Labels) (t : CompactShape (Name O)) (c : clocks t)
    (σ : Outcome (Configuration D.N) t) : ‖jointPhysicalTest D G A t c σ‖ ≤ C * 2^A.card := by
  have hb (i : ℕ) :
      ‖if coincide (mark i false) (mark i true) t then 0 else
          atPair i (readName t σ) -
            expectedSelfOverlap D ((CompactShape.realize t c).sharedLevel (mark i false) (mark i true))‖ ≤ 2 := by
    split_ifs
    · norm_num
    · rw [Real.norm_eq_abs]
      have h₁ : |atPair i (readName t σ)| ≤ 1 := abs_overlap_le_one D.positiveSize _ _
      let q := (CompactShape.realize t c).sharedLevel (mark i false) (mark i true)
      obtain ⟨hl,hu⟩ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) q
      have h₂ : |expectedSelfOverlap D q| ≤ 1 := (abs_of_nonneg hl).trans_le hu
      exact (abs_sub _ _).trans (by linarith)
  unfold jointPhysicalTest
  rw [norm_mul,norm_prod]
  exact mul_le_mul (hG _) ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hb i)).trans_eq (Finset.prod_const _)) (by positivity) hC

theorem jointPhysicalTest_realize (D : Trial) (G : (O → Configuration D.N) → ℝ) (A : Labels)
    (t : CompactShape (Name O)) (c : clocks t) (σ : Outcome (Configuration D.N) t) :
    jointPhysicalTest D G A t c σ = G (old (readName t σ)) *
      ∏ i ∈ A, markedFluctuation D i (CompactShape.realize t c) (readName t σ) := by
  simp only [jointPhysicalTest,markedFluctuation,shareLeaf_realize]

def clippedProductMoment (D : Trial) (ht : 0 < D.ρ) (μ : Paper.ParisiMeasure)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O)) : ℝ :=
  endpointValue (trialCompleted D ht) μ D.s id (jointPhysicalTest D G A) T

theorem clippedProductMoment_eq (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O)) (hT : T.forward 0) :
    clippedProductMoment D ht D.profile.val G A T = productMoment D ht G A T := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  have ho : clockOrdered 0 t c := hT
  rw [← he,clippedProductMoment,endpointValue_ordered _ _ _ _ _ _ _ ho,productMoment,
    CompactTree.namedEval_realize,mapClocks_id]
  exact integral_congr_ae (.of_forall (jointPhysicalTest_realize D G A t c))

theorem clippedProductMoment_bound (D : Trial) (ht : 0 < D.ρ) (μ : Paper.ParisiMeasure)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C)
    (A : Labels) (T : CompactTree (Name O)) :
    ‖clippedProductMoment D ht μ G A T‖ ≤ C * 2^A.card := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  rw [← he,clippedProductMoment,endpointValue_realize,mapClocks_id]
  let _ := spinLaw_probability (trialCompleted D ht) μ D.s t (CompactShape.clip 0 t c)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := spinLaw (trialCompleted D ht) μ D.s t (CompactShape.clip 0 t c))
    (.of_forall (jointPhysicalTest_bound D G hC hG A t c))

def productEndpointTests (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    {μs : ℕ → Paper.ParisiMeasure} {μ : Paper.ParisiMeasure} (hμ : Tendsto μs atTop (𝓝 μ))
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Labels) : TreeTests (atTop : Filter ℕ) (Name O) :=
  (TreeTests.scalarCumulant (Q.scalarTests hμ L le_rfl hL) A zero_le_one
    (fun k t U _ => Q.abs_m (μs k) L le_rfl hL true U t)
    (fun k t U _ => Q.abs_m (μs k) (fun _ => 1) le_rfl (fun _ => by simp) false U t)).mul
  (endpointTests (trialCompleted D ht) D.s hμ monotone_id rfl continuous_id
    (fun _ => jointPhysicalTest D G A) (jointPhysicalTest D G A)
    (fun _ => jointPhysicalTest_continuous D G A)
    (fun _ => ⟨C * 2^A.card,by positivity,fun _ t _ => jointPhysicalTest_bound D G hC hG A t⟩)
    (fun t _ _ hq σ => (jointPhysicalTest_continuous D G A t σ).continuousAt.tendsto.comp
      ((clockTendsto_iff t _ _).mp hq)))

theorem productEndpointTests_grid (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    {μs : ℕ → Paper.ParisiMeasure} {μ : Paper.ParisiMeasure} (hμ : Tendsto μs atTop (𝓝 μ))
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Labels) (k : ℕ) (T : CompactTree (Name O)) :
    (productEndpointTests D ht Q hμ G hC hG L hL A).grid k T =
      scalarFactor Q (μs k) L A T*clippedProductMoment D ht (μs k) G A T := rfl

theorem productEndpointTests_limit (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    {μs : ℕ → Paper.ParisiMeasure} {μ : Paper.ParisiMeasure} (hμ : Tendsto μs atTop (𝓝 μ))
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Labels) (T : CompactTree (Name O)) :
    (productEndpointTests D ht Q hμ G hC hG L hL A).limit T =
      scalarFactor Q μ L A T*clippedProductMoment D ht μ G A T := rfl

theorem clippedProductMoment_admissible (D : Trial) (ht : 0 < D.ρ) (μ : Paper.ParisiMeasure)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C) (A : Labels) :
    Admissible (clippedProductMoment D ht μ G A) :=
  Admissible.endpoint (μ := μ) (C := C*2^A.card) (trialCompleted D ht) D.s id monotone_id rfl continuous_id
    (jointPhysicalTest D G A)
    (jointPhysicalTest_continuous D G A) (by positivity)
    (fun t c σ => by simpa only [← Real.norm_eq_abs] using jointPhysicalTest_bound D G hC hG A t c σ)

end
end SKSharp.Heat.Sites
