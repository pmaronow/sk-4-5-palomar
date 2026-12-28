module
public import SX.Short.Statements.MeanHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.MarkedNames SKSharp.Thermal

private theorem ev_integrable {n : ℕ} {O : Type} [Fintype O] (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree (Name O))
    (F : (Name O → Configuration n) → ℝ) :
    Integrable (fun σ => F (readName (shapeOf T).1 σ))
      (spinLaw D μ s (shapeOf T).1 (shapeOf T).2) := by
  let _ := outcomeSingleton (S := Configuration n) (shapeOf T).1
  let _ := spinLaw_probability D μ s (shapeOf T).1 (shapeOf T).2
  exact Integrable.of_finite

private theorem ev_add {n : ℕ} {O : Type} [Fintype O] (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree (Name O))
    (F G : (Name O → Configuration n) → ℝ) :
    T.namedEval D μ s (fun w => F w + G w) = T.namedEval D μ s F + T.namedEval D μ s G := by
  dsimp only [CompactTree.namedEval]
  exact integral_add (ev_integrable D μ s T F) (ev_integrable D μ s T G)

private theorem ev_sum {n : ℕ} {O : Type} [Fintype O] (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree (Name O)) (S : Finset ℕ)
    (F : ℕ → (Name O → Configuration n) → ℝ) :
    T.namedEval D μ s (fun w => ∑ j ∈ S, F j w) = ∑ j ∈ S, T.namedEval D μ s (F j) := by
  dsimp only [CompactTree.namedEval]
  exact integral_finsetSum S (fun j _ => ev_integrable D μ s T (F j))

private theorem ev_abs_le {n : ℕ} {O : Type} [Fintype O] (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree (Name O))
    (F G : (Name O → Configuration n) → ℝ)
    (h : ∀ w, |F w| ≤ G w) : |T.namedEval D μ s F| ≤ T.namedEval D μ s G := by
  dsimp only [CompactTree.namedEval]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono (ev_integrable D μ s T (fun w => |F w|)) (ev_integrable D μ s T G)
    (fun σ => h _)

public theorem MeanBlocks : SKSharp.Mean.BlocksStatement := by
  unfold SKSharp.Mean.BlocksStatement
  intro hY hP s n x f a c ha R hmix hgeo i hloc u hsmall
  unfold SKSharp.Mean.YoungStatement at hY
  unfold SKSharp.Mean.PowersStatement at hP
  unfold SKSharp.Mean.blocks
  intro p hp σ
  unfold SKSharp.Mean.localAt at hloc
  obtain ⟨hi, hslot⟩ := hloc
  unfold SKSharp.Mean.smallPanel at hsmall
  unfold SKSharp.Mean.geometry at hgeo
  have hRc : R ∈ c.rs := by
    unfold SKSharp.ShortPanel.mixed at hmix
    exact hmix.1
  have hcoeffB : |c.coeff f R (SKSharp.Mean.chart p) σ| ≤ (2:ℝ) ^ u :=
    hsmall.2 R hRc p σ
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hApos : 0 < x.A := zero_lt_one.trans_le x.one
  have hstar : 0 < x.star := by
    unfold SKSharp.ShortCase.star
    exact mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hWpos : 0 < x.W := by
    unfold SKSharp.ShortCase.W UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hWne : x.W ≠ 0 := hWpos.ne'
  have hRM : 0 ≤ SKSharp.Path.replicaMoment x.D p 1 3 := by
    unfold SKSharp.Path.replicaMoment
    exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hread : SKSharp.Mean.reading f c R (p, σ) =
      c.coeff f R (SKSharp.Mean.chart p) σ * c.phys f R (SKSharp.Mean.chart p) (fun _ => 1) σ := by
    unfold SKSharp.Mean.reading
    dsimp only
    simp only [hp, ↓reduceIte]
  unfold SKSharp.Mean.pointCap
  by_cases hleg : c.legal R (SKSharp.Mean.chart p) σ
  ·
    have hPow := hP f c R hmix hgeo p hp σ hleg
    dsimp only at hPow
    obtain ⟨hP3, hP2⟩ := hPow
    obtain ⟨T, hT⟩ : ∃ T, c.tree R (SKSharp.Mean.chart p) σ = T := ⟨_, rfl⟩
    rw [hT] at hP3 hP2
    have hPM : c.phys f R (SKSharp.Mean.chart p) (fun _ => 1) σ =
        T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (fun w => ∏ j ∈ Finset.range a, SKSharp.Heat.Sites.markedFluctuation x.D j T w) := by
      unfold SKSharp.ShortPanel.phys SKSharp.Heat.Sites.productMoment
      rw [hT]
      simp only [one_mul]
    have hJsub : SKSharp.Mean.charged c R ⊆ Finset.range a := by
      unfold SKSharp.Mean.charged
      exact Finset.filter_subset _ _
    have hiJ : i ∉ SKSharp.Mean.charged c R := by
      intro h
      unfold SKSharp.Mean.charged at h
      have h2 := (Finset.mem_filter.mp h).2
      unfold SKSharp.ShortPanel.charged at h2
      exact hslot h2.2
    have hpt : ∀ w, |∏ j ∈ Finset.range a, SKSharp.Heat.Sites.markedFluctuation x.D j T w| ≤
        2 * (∑ j ∈ Finset.range a \ SKSharp.Mean.charged c R,
            |SKSharp.Heat.Sites.markedFluctuation x.D j T w| ^ 3) +
        ∑ j ∈ SKSharp.Mean.charged c R,
          (x.star * (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2 +
            (1 / x.star) * ((SKSharp.Heat.Sites.markedFluctuation x.D i T w) ^ 2 *
              (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2)) := by
      intro w
      have h1 := hY a ha (SKSharp.Mean.charged c R) hJsub i hi hiJ x.star hstar
        (fun j => SKSharp.Heat.Sites.markedFluctuation x.D j T w)
        (fun j _ => SKSharp.Heat.Sites.markedFluctuation_abs_le_two x.D T j w)
      try dsimp only at h1
      have h2 : ∑ j ∈ SKSharp.Mean.charged c R,
            (x.star + (SKSharp.Heat.Sites.markedFluctuation x.D i T w) ^ 2 / x.star) *
              (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2 =
          ∑ j ∈ SKSharp.Mean.charged c R,
            (x.star * (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2 +
              (1 / x.star) * ((SKSharp.Heat.Sites.markedFluctuation x.D i T w) ^ 2 *
                (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2)) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      linarith [h1, h2]
    have hEabs := ev_abs_le (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s T _ _ hpt

    have hTC : ∀ j, c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2 =
        T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (fun w => |SKSharp.Heat.Sites.markedFluctuation x.D i T w / x.W| ^ 2 *
            (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2) := by
      intro j
      unfold SKSharp.ShortPanel.taggedCross
      simp only [hleg, ↓reduceIte]
      rw [hT]
    have hXX : ∀ j, T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (fun w => (SKSharp.Heat.Sites.markedFluctuation x.D i T w) ^ 2 *
            (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2) =
        x.W ^ 2 * T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (fun w => |SKSharp.Heat.Sites.markedFluctuation x.D i T w / x.W| ^ 2 *
            (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2) := by
      intro j
      rw [← CompactTree.namedEval_const_mul]
      congr 1
      funext w
      rw [sq_abs, div_pow]
      field_simp
    have hJterm : ∀ j ∈ SKSharp.Mean.charged c R,
        T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (fun w => x.star * (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2 +
            (1 / x.star) * ((SKSharp.Heat.Sites.markedFluctuation x.D i T w) ^ 2 *
              (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2)) =
        x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
          x.W ^ 2 * c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2 / x.star := by
      intro j hj
      rw [ev_add, CompactTree.namedEval_const_mul, CompactTree.namedEval_const_mul,
        hP2 j hj, hXX j, hTC j]
      ring
    have hcard : ((Finset.range a \ SKSharp.Mean.charged c R).card : ℝ) ≤ 4 := by
      have h1 : (Finset.range a \ SKSharp.Mean.charged c R).card ≤ (Finset.range a).card :=
        Finset.card_le_card Finset.sdiff_subset
      rw [Finset.card_range] at h1
      have h4 : a ≤ 4 := (Finset.mem_Icc.mp ha).2
      exact_mod_cast (h1.trans h4)
    have hG : T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
        (fun w => 2 * (∑ j ∈ Finset.range a \ SKSharp.Mean.charged c R,
            |SKSharp.Heat.Sites.markedFluctuation x.D j T w| ^ 3) +
          ∑ j ∈ SKSharp.Mean.charged c R,
            (x.star * (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2 +
              (1 / x.star) * ((SKSharp.Heat.Sites.markedFluctuation x.D i T w) ^ 2 *
                (SKSharp.Heat.Sites.markedFluctuation x.D j T w) ^ 2))) =
        2 * (((Finset.range a \ SKSharp.Mean.charged c R).card : ℝ) *
          SKSharp.Path.replicaMoment x.D p 1 3) +
        ∑ j ∈ SKSharp.Mean.charged c R,
          (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
            x.W ^ 2 * c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2 / x.star) := by
      rw [ev_add, CompactTree.namedEval_const_mul]
      congr 1
      · congr 1
        rw [ev_sum]
        calc _ = ∑ j ∈ Finset.range a \ SKSharp.Mean.charged c R,
              SKSharp.Path.replicaMoment x.D p 1 3 :=
              Finset.sum_congr rfl (fun j hj => hP3 j hj)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      · rw [ev_sum]
        exact Finset.sum_congr rfl hJterm
    have hPMle : |c.phys f R (SKSharp.Mean.chart p) (fun _ => 1) σ| ≤
        2 * (((Finset.range a \ SKSharp.Mean.charged c R).card : ℝ) *
          SKSharp.Path.replicaMoment x.D p 1 3) +
        ∑ j ∈ SKSharp.Mean.charged c R,
          (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
            x.W ^ 2 * c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2 / x.star) := by
      rw [hPM]
      exact hEabs.trans (le_of_eq hG)
    have hcardR : ((Finset.range a \ SKSharp.Mean.charged c R).card : ℝ) *
        SKSharp.Path.replicaMoment x.D p 1 3 ≤ 4 * SKSharp.Path.replicaMoment x.D p 1 3 :=
      mul_le_mul_of_nonneg_right hcard hRM
    have hbound : |c.phys f R (SKSharp.Mean.chart p) (fun _ => 1) σ| ≤
        8 * SKSharp.Path.replicaMoment x.D p 1 3 +
        ∑ j ∈ SKSharp.Mean.charged c R,
          (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
            x.W ^ 2 * c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2 / x.star) := by
      linarith [hPMle, hcardR]
    rw [hread, abs_mul]
    calc |c.coeff f R (SKSharp.Mean.chart p) σ| *
          |c.phys f R (SKSharp.Mean.chart p) (fun _ => 1) σ|
        ≤ (2:ℝ) ^ u * |c.phys f R (SKSharp.Mean.chart p) (fun _ => 1) σ| :=
          mul_le_mul_of_nonneg_right hcoeffB (abs_nonneg _)
      _ ≤ (2:ℝ) ^ u * (8 * SKSharp.Path.replicaMoment x.D p 1 3 +
          ∑ j ∈ SKSharp.Mean.charged c R,
            (x.star * SKSharp.replicaVariance x.D (σ (SKSharp.Mean.slot R j)) +
              x.W ^ 2 * c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2 / x.star)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
  ·
    have h0 : c.coeff f R (SKSharp.Mean.chart p) σ = 0 := (hgeo.2.2.2 p hp σ).1 hleg
    have hTC0 : ∀ j, c.taggedCross f R (SKSharp.Mean.chart p) σ i j 2 = 0 := by
      intro j
      unfold SKSharp.ShortPanel.taggedCross
      simp only [hleg, ↓reduceIte]
    rw [hread, h0, zero_mul, abs_zero]
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · linarith [hRM]
    · apply Finset.sum_nonneg
      intro j _
      rw [hTC0 j, mul_zero, zero_div, add_zero]
      exact mul_nonneg hstar.le (SKSharp.replicaVariance_nonneg x.D _)

end SKSharp.Short.Proofs
