module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKSharp SKSharp.Low
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Heat.CompactShape
open SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

set_option maxHeartbeats 600000

private theorem product_L1_of_L2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F G : Ω → ℝ) (B ε : ℝ)
    (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (h : Integrable (fun z => F z ^ 2) μ ∧
      (∫ z, F z ^ 2 ∂μ) ≤ B ∧
      Integrable (fun z => (F z - G z) ^ 2) μ ∧
      (∫ z, (F z - G z) ^ 2 ∂μ) ≤ B * ε ^ 2) :
    (∫ z, |F z| ∂μ) ≤ B ∧ (∫ z, |F z - G z| ∂μ) ≤ B * ε := by
  have hOneI : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hOne : (∫ z, (1 : ℝ) ∂μ) = 1 := by simp
  have hOne0 : 0 ≤ᵐ[μ] (fun _ : Ω => (1 : ℝ)) := ae_of_all _ fun _ => by norm_num
  have hF0 : 0 ≤ᵐ[μ] (fun z => F z ^ 2) := ae_of_all _ fun z => sq_nonneg _
  have hD0 : 0 ≤ᵐ[μ] (fun z => (F z - G z) ^ 2) := ae_of_all _ fun z => sq_nonneg _
  have hFpoint : ∀ᵐ z ∂μ, |F z| ≤ Real.sqrt (F z ^ 2) * Real.sqrt (1 : ℝ) :=
    ae_of_all _ fun z => by simp [Real.sqrt_sq_eq_abs]
  have hDpoint : ∀ᵐ z ∂μ, |F z - G z| ≤
      Real.sqrt ((F z - G z) ^ 2) * Real.sqrt (1 : ℝ) :=
    ae_of_all _ fun z => by simp [Real.sqrt_sq_eq_abs]
  have hFcs := SKSharp.Energy.integral_abs_le_sqrt_mul h.1 hOneI hF0 hOne0 hFpoint
  have hDcs := SKSharp.Energy.integral_abs_le_sqrt_mul h.2.2.1 hOneI hD0 hOne0 hDpoint
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hsqrtB : Real.sqrt B ≤ B := by
    have hs := Real.sq_sqrt hB0
    nlinarith [hB]
  have hDroot : Real.sqrt (B * ε ^ 2) ≤ B * ε := by
    have hroot := Real.sq_sqrt (mul_nonneg hB0 (sq_nonneg ε))
    have hmul : B * ε ^ 2 ≤ (B * ε) ^ 2 := by
      have := mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg ε)
      nlinarith
    have hright : 0 ≤ B * ε := mul_nonneg hB0 hε
    nlinarith
  refine ⟨?_, ?_⟩
  · calc
      (∫ z, |F z| ∂μ) ≤ Real.sqrt (∫ z, F z ^ 2 ∂μ) * Real.sqrt (∫ z, (1 : ℝ) ∂μ) := hFcs
      _ = Real.sqrt (∫ z, F z ^ 2 ∂μ) := by rw [hOne, Real.sqrt_one, mul_one]
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt h.2.1
      _ ≤ B := hsqrtB
  · calc
      (∫ z, |F z - G z| ∂μ) ≤
          Real.sqrt (∫ z, (F z - G z) ^ 2 ∂μ) * Real.sqrt (∫ z, (1 : ℝ) ∂μ) := hDcs
      _ = Real.sqrt (∫ z, (F z - G z) ^ 2 ∂μ) := by rw [hOne, Real.sqrt_one, mul_one]
      _ ≤ Real.sqrt (B * ε ^ 2) := Real.sqrt_le_sqrt h.2.2.2
      _ ≤ B * ε := hDroot

private theorem int_abs_sum_le_finite {Ω I : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
    (c : I → ℝ) (Q : I → Ω → ℝ)
    (B : I → ℝ) (hB : ∀ i, (∫ z, |Q i z| ∂μ) ≤ B i) :
    (∫ z, |∑ i, c i * Q i z| ∂μ) ≤ ∑ i, |c i| * B i := by
  have hpt : ∀ z, |∑ i, c i * Q i z| ≤ ∑ i, |c i| * |Q i z| := by
    intro z
    calc
      |∑ i, c i * Q i z| ≤ ∑ i, |c i * Q i z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |c i| * |Q i z| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul]
  calc
    (∫ z, |∑ i, c i * Q i z| ∂μ) ≤ ∫ z, ∑ i, |c i| * |Q i z| ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      exact hpt
    _ = ∑ i, |c i| * ∫ z, |Q i z| ∂μ := by
      have : Fintype Ω := Fintype.ofFinite Ω
      rw [integral_finsetSum Finset.univ (fun i _ => Integrable.of_finite)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_const_mul]
    _ ≤ ∑ i, |c i| * B i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)

private theorem growthTree_ordered {j : ℕ} (D : Trial) (x : JointTimes j)
    (hx : x ∈ jointDomain D j (· < ·)) : (jointTree x).orderedForks := by
  have hp := hx.1
  have hpos : ∀ q ∈ List.ofFn x.1 ++ [x.2], (0 : Level) < q := by
    intro q hq
    exact (hx.2 q hq).1.1
  have hp0 : List.Pairwise (· < ·) (0 :: (List.ofFn x.1 ++ [x.2])) := by
    rw [List.pairwise_cons]
    exact ⟨hpos, hp⟩
  have hobs : (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
    simp [jointPast, Function.comp_def]
  have hp' : List.Pairwise (· < ·) (0 :: ((jointPast x.1).map Prod.fst ++ [x.2])) := by
    simpa only [hobs] using hp0
  have hstrict : Heat.Placement.StrictAt 0 (jointTree x) := by
    rw [jointTree, Heat.Placement.comb_order]
    exact hp'
  exact hstrict.2

private theorem radius_product {n : ℕ} (hn : 2 ≤ n) :
    0 < radius n ∧ radius n ≤ 1 ∧ (n : ℝ) * radius n ^ 5 = 1 := by
  have h5 : radius n ^ 5 = (n : ℝ)⁻¹ := radius_five n
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨radius_pos (by omega), radius_le (by omega), ?_⟩
  rw [h5, mul_inv_cancel₀ hn0]

public theorem GrowthSite : SKSharp.Low.GrowthSiteStatement := by
  intro hProduct P g p
  obtain ⟨Cprod, hProduct⟩ := hProduct ((2 : ℝ) ^ g) (one_le_pow₀ (by norm_num)) 7
  let Csite := p + 4 * Cprod + ⌈(2 + P.β ^ 2)⌉₊
  refine ⟨Csite, ?_⟩
  intro X hGeo hCharts hFrames hPoly hsmall s hs e
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hn1 : 0 < X.n - 1 := by have := X.hn; omega
  have hrFacts := radius_product (by have := X.hn; omega)
  have hr : 0 < X.r := by simpa [Sample.r] using hrFacts.1
  have hrle : X.r ≤ 1 := by simpa [Sample.r] using hrFacts.2.1
  have hNr : (X.n : ℝ) * X.r ^ 5 = 1 := by simpa [Sample.r] using hrFacts.2.2
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; omega
  have hdepth : depth s ≤ X.d := by unfold depth; omega
  have hmeas : MeasurableSet X.region :=
    LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  filter_upwards [ae_restrict_mem hmeas] with x hx
  have htimes : X.times s e x ∈ jointDomain X.D s.length (· < ·) :=
    hCharts.strict s hdepth e x hx
  have htree : (X.growthTree s e x).orderedForks := by
    simpa [Sample.growthTree] using growthTree_ordered X.D (X.times s e x) htimes
  have hstage := hCharts.stages s hdepth
  have hcoeff := hPoly s hs x hx
  rcases hcoeff with ⟨hTest, c, hc, hrep⟩
  let k := s.length
  let ncut := X.n - 1
  let T := X.growthTree s e x
  have hncut : 0 < ncut := by dsimp [ncut]; omega
  have hNcut : X.D.N = ncut + 1 := by dsimp [ncut]; exact hN
  have hncutcast : ncut + 1 = X.n := by dsimp [ncut]; omega
  let G0 : (SKSharp.JointName k → Configuration (X.n - 1 + 1)) → ℝ :=
    X.atSize (X.n - 1 + 1) s x
  let F0 : (SKSharp.JointName k → Configuration (X.n - 1)) → ℝ := X.atSize (X.n - 1) s x
  let G1 : (SKSharp.JointName k → Configuration X.D.N) → ℝ := X.atSize X.D.N s x
  have hCastTest := hCharts.cast s x
  have hGcast : ∀ w : SKSharp.JointName k → Configuration X.D.N,
      G0 (CompactRow.castConfiguration hN ∘ w) = G1 w := by
    intro w
    calc
      G0 (CompactRow.castConfiguration hN ∘ w) = X.test s x w := hCastTest.1 w
      _ = G1 w := (congrFun hTest w).symm
  let errFull : (SKSharp.JointName k → Configuration (ncut + 1)) → ℝ :=
    Sites.errorTest X.Q F0 G0
  let errCast : (SKSharp.JointName k → Configuration X.D.N) → ℝ :=
    fun w => errFull (CompactRow.castConfiguration hN ∘ w)
  have hErrCast : Sites.Casts X.D hN errFull errCast := by
    intro w
    rfl
  let μ := spinLaw (SKSharp.Thermal.trialCompleted X.D X.ht.1)
    X.D.profile.val X.D.s (shapeOf T).1 (shapeOf T).2
  let Φ : Outcome (Configuration X.D.N) (shapeOf T).1 → SKSharp.JointName k → Configuration X.D.N := fun σ =>
    Sites.old (readName (shapeOf T).1 σ)
  let _ := outcomeSingleton (S := Configuration X.D.N) (shapeOf T).1
  have : IsProbabilityMeasure μ := SKSharp.Heat.CompactShape.spinLaw_probability _ _ _ _ _
  have hrepr : ∀ G : (SKSharp.JointName k → Configuration X.D.N) → ℝ,
      jointExpect X.D X.ht.1 T G = ∫ σ, G (Φ σ) ∂μ := by
    intro G
    rfl
  let fullAt : Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun σ => G1 (Φ σ)
  let cutAt : Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun σ => F0 (fun o =>
    SKRow.restConfiguration (CompactRow.castConfiguration hN (Φ σ o)))
  let fullProd (a : Fin (k + 1)) (σ : Outcome (Configuration X.D.N) (shapeOf T).1) :=
    ∏ i : Fin k, if a.val ≤ i.val then
      X.growthFactor X.D.N s i x (Φ σ) else 1
  let cutProd (a : Fin (k + 1)) (σ : Outcome (Configuration X.D.N) (shapeOf T).1) :=
    ∏ i : Fin k, if a.val ≤ i.val then
      X.growthFactor ncut s i x (fun o =>
        SKRow.restConfiguration (CompactRow.castConfiguration hN (Φ σ o))) else 1
  have hfitdepth : Sides.Fits X.r (depth s) P.η :=
    ⟨hGeo.fits.1, fun j hj => hGeo.fits.2 j (hj.trans hdepth)⟩
  have hAlpha : X.Q.alpha ≤ P.β ^ 2 := by
    change (CompactRow.ofTrial X.D (show 0 < X.n - 1 by have := X.hn; omega)
      X.ht X.hc).alpha ≤ P.β ^ 2
    rw [CompactRow.ofTrial_alpha X.D hn1 hN X.ht X.hc]
    have hNpos : 0 < (X.D.N : ℝ) := by exact_mod_cast X.D.positiveSize
    have htime : 0 ≤ oldTime X.D := sub_nonneg.mpr X.D.timeRange.2
    have htime1 : oldTime X.D ≤ 1 := oldTimeBound X.D
    have hratio : ((X.D.N : ℝ) - 1) / X.D.N ≤ 1 :=
      (div_le_one hNpos).2 (by linarith)
    calc
      incidentVariance X.D = X.D.β ^ 2 * oldTime X.D *
          (((X.D.N : ℝ) - 1) / X.D.N) := by unfold incidentVariance; ring
      _ ≤ X.D.β ^ 2 * oldTime X.D :=
        mul_le_of_le_one_right (by positivity) hratio
      _ ≤ X.D.β ^ 2 := mul_le_of_le_one_right (sq_nonneg _) htime1
      _ = P.β ^ 2 := by rw [X.hβ]
  have hInvN : (X.n : ℝ)⁻¹ = X.r ^ 5 := by
    have hnreal : (X.n : ℝ) ≠ 0 := by exact_mod_cast (show X.n ≠ 0 by omega)
    calc
      (X.n : ℝ)⁻¹ = (X.n : ℝ)⁻¹ * ((X.n : ℝ) * X.r ^ 5) := by rw [hNr]; ring
      _ = X.r ^ 5 := by field_simp
  have hAlphaN : X.Q.alpha / (X.n : ℝ) ≤ P.β ^ 2 * X.r ^ 4 := by
    have hr40 : 0 ≤ X.r ^ 4 := by positivity
    have hr5le : X.r ^ 5 ≤ X.r ^ 4 := by
      rw [show X.r ^ 5 = X.r ^ 4 * X.r by ring]
      nlinarith [mul_nonneg hr40 (sub_nonneg.mpr hrle)]
    calc
      X.Q.alpha / (X.n : ℝ) = X.Q.alpha * X.r ^ 5 := by rw [div_eq_mul_inv, hInvN]
      _ ≤ P.β ^ 2 * X.r ^ 5 := mul_le_mul_of_nonneg_right hAlpha (by positivity)
      _ ≤ P.β ^ 2 * X.r ^ 4 := mul_le_mul_of_nonneg_left hr5le (sq_nonneg P.β)
  have hnReal : (0 : ℝ) < X.n := by exact_mod_cast hn0
  let eps : ℝ := 2 * X.r ^ 4
  have heps0 : 0 ≤ eps := by dsimp [eps]; positivity
  have heps1 : eps ≤ 1 := by dsimp [eps]; exact hsmall
  have hBbase : 1 ≤ (2 : ℝ) ^ g * ((2 * (k + 1) : ℕ) : ℝ) ^ 7 := by
    have hk : 1 ≤ ((2 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hk)
  have hBbound : ∀ a : Fin (k + 1),
      (∫ σ, |fullProd a σ| ∂μ) ≤ (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) ∧
      (∫ σ, |cutProd a σ - fullProd a σ| ∂μ) ≤
        (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * eps := by
    intro a
    let u : Fin k → Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun i σ =>
      if a.val ≤ i.val then X.growthFactor X.D.N s i x (Φ σ) else 1
    let v : Fin k → Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun i σ =>
      if a.val ≤ i.val then
        X.growthFactor ncut s i x (fun o => SKRow.restConfiguration
        (CompactRow.castConfiguration hN (Φ σ o))) else 1
    have hdata : ∀ i, Measurable (u i) ∧ Measurable (v i) ∧
        Integrable (fun σ => |u i σ| ^ (2 * (k + 1))) μ ∧
        (∫ σ, |u i σ| ^ (2 * (k + 1)) ∂μ) ≤
          (((2 : ℝ) ^ g * ((2 * (k + 1) : ℕ) : ℝ) ^ 7) ^ (2 * (k + 1))) := by
      intro i
      have hmU : Measurable (u i) := measurable_of_finite _
      have hmV : Measurable (v i) := measurable_of_finite _
      have hiU : Integrable (fun σ => |u i σ| ^ (2 * (k + 1))) μ := Integrable.of_finite
      refine ⟨hmU, hmV, hiU, ?_⟩
      by_cases hia : a.val ≤ i.val
      · simp only [u, hia, ↓reduceIte]
        have hmoment := (hFrames s hs e).2 x hx i (2 * (k + 1)) (by omega)
        change jointExpect X.D X.ht.1 T
          (fun z => |X.charge s i x z| ^ (2 * (k + 1))) ≤ _ at hmoment
        rw [hrepr] at hmoment
        simpa [Sample.growthFactor, Sample.charge, Sites.old] using hmoment
      · simp only [u, hia, ↓reduceIte, abs_one, one_pow]
        have hconst : (∫ σ, (1 : ℝ) ∂μ) = 1 := by simp
        rw [hconst]
        exact one_le_pow₀ hBbase
    have hdiff : ∀ᵐ σ ∂μ, ∀ i, |u i σ - v i σ| ≤ eps := by
      apply ae_of_all
      intro σ i
      by_cases hia : a.val ≤ i.val
      · simp only [u, v, hia, ↓reduceIte]
        have hstageAd := (hstage.1 i).admissible hr hfitdepth
        have hwidthr : X.r ≤ X.widths s i := hstageAd.1
        have hwidth : 0 < X.widths s i := lt_of_lt_of_le hr hwidthr
        have hrest := SKRow.restOverlap_error hn1
          (CompactRow.castConfiguration hN (Φ σ (some i, false)))
          (CompactRow.castConfiguration hN (Φ σ (some i, true)))
        have hrest' : |overlap ncut (SKRow.restConfiguration
              (CompactRow.castConfiguration hN (Φ σ (some i, false))))
              (SKRow.restConfiguration
              (CompactRow.castConfiguration hN (Φ σ (some i, true)))) -
            overlap X.D.N (Φ σ (some i, false)) (Φ σ (some i, true))| ≤
            2 / (X.n : ℝ) := by
          rw [CompactRow.overlap_cast hN] at hrest
          have hnat : X.n - 1 + 1 = X.n := by omega
          have hh : ((X.n - 1 : ℕ) : ℝ) + 1 = (X.n : ℝ) := by
            have hc := congrArg (fun q : ℕ => (q : ℝ)) hnat
            simpa only [Nat.cast_add, Nat.cast_one] using hc
          rw [← hh]
          exact hrest
        have hquot :
            |X.growthFactor ncut s i x (fun o => SKRow.restConfiguration
                (CompactRow.castConfiguration hN (Φ σ o))) -
              X.growthFactor X.D.N s i x (Φ σ)| ≤
            (2 / (X.n : ℝ)) / X.widths s i := by
          dsimp [Sample.growthFactor]
          have heq :
              ((overlap ncut (SKRow.restConfiguration
                  (CompactRow.castConfiguration hN (Φ σ (some i, false))))
                  (SKRow.restConfiguration
                  (CompactRow.castConfiguration hN (Φ σ (some i, true)))) -
                expectedSelfOverlap X.D (X.past s x i)) / X.widths s i) -
              ((overlap X.D.N (Φ σ (some i, false)) (Φ σ (some i, true)) -
                expectedSelfOverlap X.D (X.past s x i)) / X.widths s i) =
              (overlap ncut (SKRow.restConfiguration
                (CompactRow.castConfiguration hN (Φ σ (some i, false))))
                  (SKRow.restConfiguration
                  (CompactRow.castConfiguration hN (Φ σ (some i, true)))) -
                overlap X.D.N (Φ σ (some i, false)) (Φ σ (some i, true))) /
                X.widths s i := by ring
          rw [heq, abs_div, abs_of_pos hwidth]
          exact div_le_div_of_nonneg_right hrest' hwidth.le
        have hcoord : (2 / (X.n : ℝ)) / X.widths s i ≤ eps := by
          dsimp [eps]
          rw [div_div, div_le_iff₀ (mul_pos hnReal hwidth)]
          have hmul : (X.n : ℝ) * X.r ≤ (X.n : ℝ) * X.widths s i :=
            mul_le_mul_of_nonneg_left hwidthr hnReal.le
          have heq : 2 * X.r ^ 4 * ((X.n : ℝ) * X.r) = 2 := by
            calc
              2 * X.r ^ 4 * ((X.n : ℝ) * X.r) = 2 * ((X.n : ℝ) * X.r ^ 5) := by ring
              _ = 2 := by rw [hNr]; norm_num
          nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * X.r ^ 4)]
        simpa [abs_sub_comm] using hquot.trans hcoord
      · simpa [u, v, hia] using heps0
    let F : Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun σ => ∏ i : Fin k, u i σ
    let G : Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun σ => ∏ i : Fin k, v i σ
    have hRaw := hProduct _ μ k u v eps ⟨heps0, heps1⟩ hdata hdiff
    have hRaw' : Integrable (fun σ => F σ ^ 2) μ ∧
        (∫ σ, F σ ^ 2 ∂μ) ≤ (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) ∧
        Integrable (fun σ => (F σ - G σ) ^ 2) μ ∧
        (∫ σ, (F σ - G σ) ^ 2 ∂μ) ≤
          (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * eps ^ 2 := by
      simpa [F, G] using hRaw
    have hL1 := product_L1_of_L2 F G
      ((2 : ℝ) ^ (Cprod * (k + 1) ^ 2)) eps
      (one_le_pow₀ (by norm_num)) heps0 hRaw'
    constructor
    · simpa [F, fullProd, u] using hL1.1
    · simpa [F, G, cutProd, fullProd, u, v, abs_sub_comm] using hL1.2
  let fullTest : Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun σ => X.atSize X.D.N s x (Φ σ)
  let cutTest : Outcome (Configuration X.D.N) (shapeOf T).1 → ℝ := fun σ => X.atSize ncut s x
    (fun o => SKRow.restConfiguration (CompactRow.castConfiguration hN (Φ σ o)))
  have hRepFull (σ : Outcome (Configuration X.D.N) (shapeOf T).1) : fullTest σ =
      ∑ a : Fin (k + 1), c a * fullProd a σ := by
    exact hrep X.D.N (Φ σ)
  have hRepCut (σ : Outcome (Configuration X.D.N) (shapeOf T).1) : cutTest σ =
      ∑ a : Fin (k + 1), c a * cutProd a σ := by
    exact hrep ncut (fun o => SKRow.restConfiguration
      (CompactRow.castConfiguration hN (Φ σ o)))
  have hDiffPoly (σ : Outcome (Configuration X.D.N) (shapeOf T).1) : cutTest σ - fullTest σ =
      ∑ a : Fin (k + 1), c a * (cutProd a σ - fullProd a σ) := by
    rw [hRepCut σ, hRepFull σ, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hCoef0 : 0 ≤ ∑ a : Fin (k + 1), |c a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hPolyDiff :
      (∫ σ, |cutTest σ - fullTest σ| ∂μ) ≤
        (∑ a : Fin (k + 1), |c a|) *
          ((2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * eps) := by
    calc
      _ = ∫ σ, |∑ a : Fin (k + 1), c a * (cutProd a σ - fullProd a σ)| ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with σ
        rw [hDiffPoly]
      _ ≤ ∑ a : Fin (k + 1), |c a| *
          ((2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * eps) :=
        int_abs_sum_le_finite μ c (fun a σ => cutProd a σ - fullProd a σ)
          (fun _ => (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * eps)
          (fun a => by simpa [abs_sub_comm] using (hBbound a).2)
      _ = _ := by rw [← Finset.sum_mul]
  have hPolyFull :
      (∫ σ, |fullTest σ| ∂μ) ≤
        (∑ a : Fin (k + 1), |c a|) * (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) := by
    calc
      _ = ∫ σ, |∑ a : Fin (k + 1), c a * fullProd a σ| ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with σ
        rw [hRepFull]
      _ ≤ ∑ a : Fin (k + 1), |c a| * (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) :=
        int_abs_sum_le_finite μ c (fun a σ => fullProd a σ)
          (fun _ => (2 : ℝ) ^ (Cprod * (k + 1) ^ 2))
          (fun a => (hBbound a).1)
      _ = _ := by rw [← Finset.sum_mul]
  have hsiteEq : X.growthSite s e x =
      ∫ σ, |cutTest σ - fullTest σ| +
        (X.Q.alpha / (X.n : ℝ)) * |fullTest σ| ∂μ := by
    unfold Sample.growthSite Sites.siteError
    have hNamed := Sites.original_named X.D hn1 X.ht X.hc hN
      errFull errCast hErrCast T htree
    change Sites.original (CompactRow.ofTrial X.D hn1 X.ht X.hc)
      X.D.profile.val errFull T = _
    rw [hNamed]
    unfold CompactTree.namedEval
    change (∫ σ, errCast (Sites.old (readName (shapeOf T).1 σ))
        ∂spinLaw (SKSharp.Thermal.trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
          (shapeOf T).1 (shapeOf T).2) = _
    apply integral_congr_ae
    apply ae_of_all
    intro σ
    have hfull := hGcast (Φ σ)
    dsimp [errCast, errFull, Sites.errorTest, cutTest, fullTest, Φ, Sites.old]
    have hcr : ((ncut : ℝ) + 1) = (X.n : ℝ) := by exact_mod_cast hncutcast
    rw [hfull, hcr]
    rfl
  have hsite : X.growthSite s e x ≤
      (∑ a : Fin (k + 1), |c a|) *
        (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * (eps + X.Q.alpha / (X.n : ℝ)) := by
    rw [hsiteEq]
    have hIadd : Integrable (fun σ => |cutTest σ - fullTest σ|) μ := Integrable.of_finite
    have hIfull : Integrable (fun σ => |fullTest σ|) μ := Integrable.of_finite
    have hAlphaN0 : 0 ≤ X.Q.alpha / (X.n : ℝ) :=
      div_nonneg X.Q.alpha_pos.le (by positivity)
    calc
      ∫ σ, |cutTest σ - fullTest σ| +
          (X.Q.alpha / (X.n : ℝ)) * |fullTest σ| ∂μ
        = (∫ σ, |cutTest σ - fullTest σ| ∂μ) +
          (X.Q.alpha / (X.n : ℝ)) * (∫ σ, |fullTest σ| ∂μ) := by
            rw [integral_add hIadd (hIfull.const_mul _), integral_const_mul]
      _ ≤ (∑ a : Fin (k + 1), |c a|) *
          ((2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * eps) +
          (X.Q.alpha / (X.n : ℝ)) *
            ((∑ a : Fin (k + 1), |c a|) * (2 : ℝ) ^ (Cprod * (k + 1) ^ 2)) := by
          exact add_le_add hPolyDiff
            (mul_le_mul_of_nonneg_left hPolyFull hAlphaN0)
      _ = (∑ a : Fin (k + 1), |c a|) *
          (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) *
            (eps + X.Q.alpha / (X.n : ℝ)) := by ring
  have hsmallterm : eps + X.Q.alpha / (X.n : ℝ) ≤
      (2 + P.β ^ 2) * X.r ^ 4 := by
    dsimp [eps]
    nlinarith [hAlphaN]
  have hExponent : Cprod * (k + 1) ^ 2 ≤
      (4 * Cprod) * (depth s + 1) ^ 2 := by
    have hlen : k + 1 ≤ 2 * (depth s + 1) := by
      dsimp [k, depth]
      omega
    have hlenSq : (k + 1) ^ 2 ≤ 4 * (depth s + 1) ^ 2 := by
      have := Nat.mul_le_mul hlen hlen
      nlinarith
    calc
      Cprod * (k + 1) ^ 2 ≤ Cprod * (4 * (depth s + 1) ^ 2) :=
        Nat.mul_le_mul_left Cprod hlenSq
      _ = (4 * Cprod) * (depth s + 1) ^ 2 := by ring
  have hBprice : (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) ≤
      Sides.price (depth s) (4 * Cprod) := by
    change (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) ≤
      (2 : ℝ) ^ ((4 * Cprod) * (depth s + 1) ^ 2)
    exact pow_le_pow_right₀ (by norm_num) hExponent
  have hMprice : (∑ a : Fin (k + 1), |c a|) ≤ Sides.price (depth s) p := hc
  have hMprice0 : 0 ≤ ∑ a : Fin (k + 1), |c a| := hCoef0
  have hBprice0 : 0 ≤ (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) := by positivity
  have hCoefB :
      (∑ a : Fin (k + 1), |c a|) * (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) ≤
        Sides.price (depth s) (p + 4 * Cprod) := by
    calc
      _ ≤ Sides.price (depth s) p * Sides.price (depth s) (4 * Cprod) :=
        mul_le_mul hMprice hBprice hBprice0 (Sides.price_pos _ _).le
      _ = Sides.price (depth s) (p + 4 * Cprod) := by
        simp [Sides.price, Nat.add_mul, pow_add]
  have hBetaPrice : 2 + P.β ^ 2 ≤ Sides.price (depth s) ⌈(2 + P.β ^ 2)⌉₊ :=
    (Sides.Small.fixed (depth s) (by positivity)).2
  have hCoefTotal :
      (∑ a : Fin (k + 1), |c a|) * (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) *
          (2 + P.β ^ 2) ≤ Sides.price (depth s) Csite := by
    calc
      _ ≤ Sides.price (depth s) (p + 4 * Cprod) *
          Sides.price (depth s) ⌈(2 + P.β ^ 2)⌉₊ :=
        mul_le_mul hCoefB hBetaPrice (by positivity) (Sides.price_pos _ _).le
      _ = Sides.price (depth s) Csite := by
        simp [Csite, Sides.price, Nat.add_mul, pow_add]
  calc
    X.growthSite s e x ≤
        (∑ a : Fin (k + 1), |c a|) *
          (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * (eps + X.Q.alpha / (X.n : ℝ)) := hsite
    _ ≤ (∑ a : Fin (k + 1), |c a|) *
          (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * ((2 + P.β ^ 2) * X.r ^ 4) :=
        mul_le_mul_of_nonneg_left hsmallterm (mul_nonneg hMprice0 hBprice0)
    _ = ((∑ a : Fin (k + 1), |c a|) *
          (2 : ℝ) ^ (Cprod * (k + 1) ^ 2) * (2 + P.β ^ 2)) * X.r ^ 4 := by ring
    _ ≤ Sides.price (depth s) Csite * X.r ^ 4 :=
        mul_le_mul_of_nonneg_right hCoefTotal (by positivity)

end SKSharp.Lower.Proofs
