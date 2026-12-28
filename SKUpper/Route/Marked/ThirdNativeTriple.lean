module
public import SKUpper.Assemblies.III.TaylorOverlapTransport
public import SKUpper.Definitions.Local.III.ActiveRow
import all SKUpper.Route.BothFreshFingerprint
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.Route.pairMeet_keep from SKUpper.Route.BothFreshFingerprint

private theorem cube_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

theorem physical_triple_bound (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {k : ℕ} (hk : 0 < k) (G : OriginalTree k) (i j : Fin 3 → Fin k)
    (distinct : ∀ a, i a ≠ j a) (F : SourceTest D k) {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ σ, |F σ| ≤ R) :
    let ζ := sourceAxis (fun _ => 0) 1 1
    let z := fun a => pairMeet G (i a, j a)
    let d := fun a (σ : Fin k → SourceSpin D) =>
      sourceFullOverlap D 1 (σ (i a)) (σ (j a)) - expectedSelfOverlap D (z a)
    |originalTestValue D ζ G (fun σ => F σ * (d 0 σ * (d 1 σ * d 2 σ)))| ≤
      R * ((momentPower D (z 0) .overlap 3) ^ (1 / 3 : ℝ) *
        ((momentPower D (z 1) .overlap 3) ^ (1 / 3 : ℝ) * (momentPower D (z 2) .overlap 3) ^ (1 / 3 : ℝ))) := by
  intro ζ z d
  let μ := rawLaw (twoProbeRow D ζ) G.level G.tree
  let read (x : TaylorSourceRecord D G) (a : Fin k) :=
    spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels a) x.2
  let g (a : Fin 3) (x : TaylorSourceRecord D G) := |d a (read x)|
  have hmoment (a : Fin 3) := sourceEndpoint_overlapMoment 3 endpoint domain hk G
    (i a) (j a) (distinct a) 1
  have : IsProbabilityMeasure μ := (hmoment 0).1
  have hr : Measurable read := Measurable.of_eval fun a =>
    (measurable_observationLeafSpin G.tree (G.labels a)).comp measurable_snd
  have hg (a : Fin 3) : Measurable (g a) :=
    (measurable_of_finite (fun σ : Fin k → SourceSpin D => |d a σ|)).comp hr
  have hfinite (P : (Fin k → SourceSpin D) → ℝ) : Integrable (P ∘ read) μ :=
    (Integrable.of_finite : Integrable P (μ.map read)).comp_measurable hr
  have hi (a : Fin 3) : Integrable (fun x => g a x ^ 3) μ := hfinite (fun σ => |d a σ| ^ 3)
  have hprod : Integrable (fun x => g 0 x * (g 1 x * g 2 x)) μ :=
    hfinite (fun σ => |d 0 σ| * (|d 1 σ| * |d 2 σ|))
  have heq (a : Fin 3) : (∫ x, g a x ^ 3 ∂μ) = momentPower D (z a) .overlap 3 := (hmoment a).2
  have h₀ (a : Fin 3) (x : TaylorSourceRecord D G) : 0 ≤ g a x := abs_nonneg _
  calc
    _ ≤ ∫ x, R * (g 0 x * (g 1 x * g 2 x)) ∂μ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hprod.const_mul R)
      exact ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hF (read x)) (by positivity [h₀ 0 x, h₀ 1 x, h₀ 2 x])
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hR
      rw [← heq 0, ← heq 1, ← heq 2]
      exact cube_holder (hg 0) (hg 1) (hg 2) (h₀ 0) (h₀ 1) (h₀ 2) (hi 0) (hi 1) (hi 2)

theorem threeInserts_bound {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H) (V : AddressedAppend U.after)
    (W : AddressedAppend V.after) (F : SourceTest D k) {R : ℝ}
    (hR : 0 ≤ R) (hF : ∀ σ, |F σ| ≤ R) :
    let z₁ := pairMeet U.after.original (U.first,U.second)
    let z₂ := pairMeet V.after.original (V.first,V.second)
    let z₃ := pairMeet W.after.original (W.first,W.second)
    let d := restoredDefect D true
    |originalTestValue D (sourceFace 0 1) W.after.original
      (insertedTest W (insertedTest V (insertedTest U F d) d) d)| ≤
      R * ((momentPower D z₁ .overlap 3) ^ (1/3:ℝ) *
        ((momentPower D z₂ .overlap 3) ^ (1/3:ℝ) * (momentPower D z₃ .overlap 3) ^ (1/3:ℝ))) := by
  intro z₁ z₂ z₃ d
  let i : Fin 3 → Fin W.arity := ![W.keep.spin (V.keep.spin U.first), W.keep.spin V.first, W.first]
  let j : Fin 3 → Fin W.arity := ![W.keep.spin (V.keep.spin U.second), W.keep.spin V.second, W.second]
  have hij (a : Fin 3) : i a ≠ j a := by
    fin_cases a
    · exact W.keep.spin_injective.ne (V.keep.spin_injective.ne U.distinct)
    · exact W.keep.spin_injective.ne V.distinct
    · exact W.distinct
  let f : SourceTest D W.arity := fun σ => F (((σ ∘ W.keep.spin) ∘ V.keep.spin) ∘ U.keep.spin)
  have h := physical_triple_bound endpoint dom (Nat.zero_lt_of_lt W.first.isLt) W.after.original
    i j hij f hR (fun σ => hF _)
  have hζ : sourceFace 0 1 = sourceAxis (fun _ => 0) 1 1 := by
    funext t
    fin_cases t <;> simp [sourceAxis,sourceFace,sourceParameter,projIcc,Fin.isValue]
  rw [hζ]
  dsimp only at h
  have hz₁ : pairMeet W.after.original (i 0,j 0) = z₁ :=
    (SKUpper.Route.pairMeet_keep W _ _).trans (SKUpper.Route.pairMeet_keep V _ _)
  have hz₂ : pairMeet W.after.original (i 1,j 1) = z₂ := SKUpper.Route.pairMeet_keep W _ _
  have hz₃ : pairMeet W.after.original (i 2,j 2) = z₃ := rfl
  rw [hz₁,hz₂,hz₃] at h
  let val (σ : Fin W.arity → SourceSpin D) (a : Fin 3) (z : Level) :=
    sourceFullOverlap D 1 (σ (i a)) (σ (j a)) - expectedSelfOverlap D z
  have he : insertedTest W (insertedTest V (insertedTest U F d) d) d =
      fun σ => f σ * (val σ 0 z₁ * (val σ 1 z₂ * val σ 2 z₃)) := by
    funext σ
    change ((f σ * val σ 0 z₁) * val σ 1 z₂) * val σ 2 z₃ = _
    simp only [mul_assoc]
  rw [he]
  exact h

theorem protectedThreeInserts_bound {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (endpoint : PhysicalSourceEndpointStatement)
    (q : Level) {H : HistoryTree 4} (U : AddressedAppend H) (V : AddressedAppend U.after)
    (W : AddressedAppend V.after) :
    let z₁ := pairMeet U.after.original (U.first,U.second)
    let z₂ := pairMeet V.after.original (V.first,V.second)
    let z₃ := pairMeet W.after.original (W.first,W.second)
    let d := restoredDefect D true
    let f : SourceTest D 4 := fun σ => rawProtectedTest D q true (σ 2) (σ 3)
    |originalTestValue D (sourceFace 0 1) W.after.original
      (insertedTest W (insertedTest V (insertedTest U f d) d) d)| ≤
      (2 * endpointWidth D.N) * ((momentPower D z₁ .overlap 3) ^ (1/3:ℝ) *
        ((momentPower D z₂ .overlap 3) ^ (1/3:ℝ) * (momentPower D z₃ .overlap 3) ^ (1/3:ℝ))) := by
  exact threeInserts_bound dom endpoint U V W _ (by unfold endpointWidth; positivity)
    (fun σ => rawProtectedTest_abs_le D q true (σ 2) (σ 3))

end SKUpper.Route.MarkedHeat.ThirdNative
