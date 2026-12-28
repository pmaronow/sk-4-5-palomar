module
public import SX.EarlyLong.Statements.Cubic
public import HeatCubicProductMoment

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter ProbabilityTheory
open SKSharp SKSharp.Thermal SKSharp.Path SKSharp.Heat
open SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.MarkedNames
open SKSharp.Heat.CompactRow SKSharp.Heat.Sites SKUpper QuantitativePaper
open scoped Classical BigOperators

set_option maxHeartbeats 400000

private theorem cubicCubeHolder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z) (hh₀ : ∀ z, 0 ≤ h z)
    (hf₃ : Integrable (fun z => f z ^ 3) μ) (hg₃ : Integrable (fun z => g z ^ 3) μ)
    (hh₃ : Integrable (fun z => h z ^ 3) μ) :
    (∫ z, f z * (g z * h z) ∂μ) ≤
      (∫ z, f z ^ 3 ∂μ) ^ (1 / 3 : ℝ) *
      ((∫ z, g z ^ 3 ∂μ) ^ (1 / 3 : ℝ) * (∫ z, h z ^ 3 ∂μ) ^ (1 / 3 : ℝ)) := by
  have conjugate : (3 : ℝ).HolderConjugate (3 / 2) := by norm_num [Real.holderConjugate_iff]
  have two : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have lp {u : Ω → ℝ} (hu : Measurable u) (hn : ∀ z, 0 ≤ u z)
      (hi : Integrable (fun z => u z ^ 3) μ) : MemLp u (ENNReal.ofReal 3) μ := by
    refine (integrable_norm_rpow_iff hu.aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).mp ?_
    have ht : (ENNReal.ofReal 3).toReal = ((3 : ℕ) : ℝ) := by norm_num
    simpa only [ht, Real.norm_of_nonneg (hn _), Real.rpow_natCast] using hi
  have hfg : MemLp (fun z => g z * h z) (ENNReal.ofReal (3 / 2)) μ := by
    let := (show Real.HolderTriple 3 3 (3 / 2) by norm_num [Real.holderTriple_iff]).ennrealOfReal
    exact (lp hg hg₀ hg₃).mul (lp hh hh₀ hh₃)
  have hfirst := integral_mul_le_Lp_mul_Lq_of_nonneg conjugate
    (ae_of_all _ hf₀) (ae_of_all _ fun z => mul_nonneg (hg₀ z) (hh₀ z)) (lp hf hf₀ hf₃) hfg
  have lpTwo {u : Ω → ℝ} (hu : Measurable u) (hn : ∀ z, 0 ≤ u z)
      (hi : Integrable (fun z => u z ^ 3) μ) : MemLp (fun z => u z ^ (3 / 2 : ℝ)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hu.pow_const _).aestronglyMeasurable).2
    convert hi using 1
    funext z
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hn z)]
    norm_num
  have hsecond := integral_mul_le_Lp_mul_Lq_of_nonneg two
    (ae_of_all _ fun z => Real.rpow_nonneg (hg₀ z) _)
    (ae_of_all _ fun z => Real.rpow_nonneg (hh₀ z) _)
    (by simpa using lpTwo hg hg₀ hg₃) (by simpa using lpTwo hh hh₀ hh₃)
  simp only [← Real.mul_rpow (hg₀ _) (hh₀ _)] at hsecond
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = x ^ (3 : ℕ) := by
    rw [← Real.rpow_mul hx, show (3 : ℝ) / 2 * 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [hpow _ (hg₀ _), hpow _ (hh₀ _)] at hsecond
  have hgint : 0 ≤ ∫ z, g z ^ 3 ∂μ := integral_nonneg fun z => pow_nonneg (hg₀ z) _
  have hhint : 0 ≤ ∫ z, h z ^ 3 ∂μ := integral_nonneg fun z => pow_nonneg (hh₀ z) _
  have hrs : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  rw [hrs] at hfirst
  have hrealCube (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by exact Real.rpow_natCast x 3
  simp only [hrealCube] at hfirst
  have hthird : (1 : ℝ) / 2 * (2 / 3) = 1 / 3 := by norm_num
  refine hfirst.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
    (integral_nonneg (μ := μ) (f := fun z => f z ^ (3 : ℕ)) fun z => pow_nonneg (hf₀ z) _) _))
  calc
    (∫ z, (g z * h z) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) ≤
          ((∫ z, g z ^ 3 ∂μ) ^ (1 / 2 : ℝ) * (∫ z, h z ^ 3 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg (μ := μ) fun z =>
          Real.rpow_nonneg (mul_nonneg (hg₀ z) (hh₀ z)) _) hsecond (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hgint _) (Real.rpow_nonneg hhint _),
        ← Real.rpow_mul hgint, ← Real.rpow_mul hhint, hthird]

private theorem cubicTripleMoment {O : Type} [Fintype O] (s : SKSharp.EL.Site)
    (T : CompactTree (Name O)) (A : Finset ℕ) {a b c : ℕ}
    (hA : A = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : T.labels = (active (O := O) A).val) (ho : T.orderedForks)
    (na : ¬ T.shareLeaf (mark a false) (mark a true))
    (nb : ¬ T.shareLeaf (mark b false) (mark b true))
    (nc : ¬ T.shareLeaf (mark c false) (mark c true)) :
    |productMoment s.D s.time.1 (fun _ => 1) A T| ≤
      momentPower s.D (T.sharedLevel (mark a false) (mark a true)) .overlap 3 ^ (1/3:ℝ) *
      (momentPower s.D (T.sharedLevel (mark b false) (mark b true)) .overlap 3 ^ (1/3:ℝ) *
       momentPower s.D (T.sharedLevel (mark c false) (mark c true)) .overlap 3 ^ (1/3:ℝ)) := by
  subst hA
  have ha : a ∈ ({a, b, c} : Finset ℕ) := by simp
  have hb : b ∈ ({a, b, c} : Finset ℕ) := by simp
  have hc : c ∈ ({a, b, c} : Finset ℕ) := by simp
  have hexp : ∀ w : Name O → Configuration s.D.N,
      ∏ i ∈ ({a, b, c} : Finset ℕ), markedFluctuation s.D i T w =
        markedFluctuation s.D a T w * (markedFluctuation s.D b T w * markedFluctuation s.D c T w) := by
    intro w
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  have hclock : WeakClock s.D := WeakClock.of_upper s.clock
  have hν : ∀ q, freeMeasure s.D {q} = 0 := fun q => actualFree_atomless s.clock s.transport q
  let t := (shapeOf T).1
  let P := spinLaw (trialCompleted s.D s.time.1) s.D.profile.val s.D.s t (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration s.D.N) t
  have hP : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  have key : ∀ x : ℕ, x ∈ ({a, b, c} : Finset ℕ) → ¬ T.shareLeaf (mark x false) (mark x true) →
      ∫ z, |markedFluctuation s.D x T (readName t z)| ^ 3 ∂P =
        momentPower s.D (T.sharedLevel (mark x false) (mark x true)) .overlap 3 := by
    intro x hx nx
    have h := fluctuationPower_read s.D s.hm s.size s.time hclock hν T ho hT hx
      (by norm_num : (3:ℕ) ≠ 0)
    have e : ∫ z, |markedFluctuation s.D x T (readName t z)| ^ 3 ∂P =
        T.namedEval (trialCompleted s.D s.time.1) s.D.profile.val s.D.s
          (fun z => |markedFluctuation s.D x T z| ^ 3) := rfl
    rw [e, h, productReplicaPower, ite_eq_right nx]
    simp only [replicaMoment, momentPower, div_one]
  have hPM : productMoment s.D s.time.1 (fun _ => 1) ({a, b, c} : Finset ℕ) T =
      ∫ z, markedFluctuation s.D a T (readName t z) *
        (markedFluctuation s.D b T (readName t z) * markedFluctuation s.D c T (readName t z)) ∂P := by
    change ∫ z, (1:ℝ) * ∏ i ∈ ({a, b, c} : Finset ℕ), markedFluctuation s.D i T (readName t z) ∂P = _
    simp only [one_mul, hexp]
  have hint : |productMoment s.D s.time.1 (fun _ => 1) ({a, b, c} : Finset ℕ) T| ≤
      ∫ z, |markedFluctuation s.D a T (readName t z)| *
        (|markedFluctuation s.D b T (readName t z)| * |markedFluctuation s.D c T (readName t z)|) ∂P := by
    rw [hPM]
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    simp only [abs_mul]
  have hH : ∫ z, |markedFluctuation s.D a T (readName t z)| *
        (|markedFluctuation s.D b T (readName t z)| * |markedFluctuation s.D c T (readName t z)|) ∂P ≤
      (∫ z, |markedFluctuation s.D a T (readName t z)| ^ 3 ∂P) ^ (1 / 3 : ℝ) *
      ((∫ z, |markedFluctuation s.D b T (readName t z)| ^ 3 ∂P) ^ (1 / 3 : ℝ) *
        (∫ z, |markedFluctuation s.D c T (readName t z)| ^ 3 ∂P) ^ (1 / 3 : ℝ)) :=
    cubicCubeHolder (μ := P)
      (f := fun z => |markedFluctuation s.D a T (readName t z)|)
      (g := fun z => |markedFluctuation s.D b T (readName t z)|)
      (h := fun z => |markedFluctuation s.D c T (readName t z)|)
      (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
      (fun z => abs_nonneg _) (fun z => abs_nonneg _) (fun z => abs_nonneg _)
      Integrable.of_finite Integrable.of_finite Integrable.of_finite
  rw [key a ha na, key b hb nb, key c hc nc] at hH
  exact hint.trans hH

public theorem CubicHolder : SKSharp.EL.CubicHolderStatement := by
  unfold SKSharp.EL.CubicHolderStatement
  intro s r σ hshape hlive
  have hl : ∀ i ∈ r.A, ¬ (r.tree σ).shareLeaf (mark i false) (mark i true) :=
    hlive
  obtain ⟨a, b, c, hab, hac, hbc, hA⟩ := Finset.card_eq_three.mp r.card
  have ha : a ∈ r.A := by rw [hA]; simp
  have hb : b ∈ r.A := by rw [hA]; simp
  have hc : c ∈ r.A := by rw [hA]; simp
  have hprod : ∏ i ∈ r.A, SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) i) =
      SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) a) *
      (SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) b) *
        SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) c)) := by
    rw [hA, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  rw [hprod]
  exact cubicTripleMoment s (r.tree σ) r.A hA hab hac hbc hshape.names hshape.order
    (hl a ha) (hl b hb) (hl c hc)

end SKSharp.EarlyLong.Proofs
