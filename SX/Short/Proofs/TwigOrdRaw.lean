module
public import SX.Short.Statements.TwigOrdered

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper QuantitativePaper
open scoped InnerProductSpace

private lemma kernel_integral_measurable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : ProbabilityTheory.Kernel Ω Y) [IsMarkovKernel K] (B : Ω → Y → ℝ)
    (hB : Measurable (Function.uncurry B)) :
    Measurable fun ω => ∫ y, B ω y ∂K ω :=
  (hB.stronglyMeasurable.integral_kernel_prod_right).measurable

private lemma kernel_integral_bdd {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : ProbabilityTheory.Kernel Ω Y) [IsMarkovKernel K] (B : Ω → Y → ℝ) (C : ℝ)
    (hBC : ∀ ω y, |B ω y| ≤ C) (ω : Ω) : |∫ y, B ω y ∂K ω| ≤ C := by
  have h : ‖∫ y, B ω y ∂K ω‖ ≤ ∫ _y, C ∂K ω :=
    norm_integral_le_of_norm_le (integrable_const C)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hBC ω y)
  rw [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at h
  exact h

private lemma outer_integrable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (K : ProbabilityTheory.Kernel Ω Y) [IsMarkovKernel K]
    (B : Ω → Y → ℝ) (hB : Measurable (Function.uncurry B)) (C : ℝ)
    (hBC : ∀ ω y, |B ω y| ≤ C) :
    Integrable (fun ω => ∫ y, B ω y ∂K ω) P :=
  Integrable.of_bound (kernel_integral_measurable K B hB).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact kernel_integral_bdd K B C hBC ω)

private lemma inner_integrable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (K : ProbabilityTheory.Kernel Ω Y) [IsMarkovKernel K] (B : Ω → Y → ℝ)
    (hB : Measurable (Function.uncurry B)) (C : ℝ) (hBC : ∀ ω y, |B ω y| ≤ C) (ω : Ω) :
    Integrable (B ω) (K ω) := by
  have hm : Measurable (B ω) := hB.comp (measurable_prodMk_left (x := ω))
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hBC ω y)

private lemma integrated_abs_le {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (K : ProbabilityTheory.Kernel Ω Y) [IsMarkovKernel K]
    (F B : Ω → Y → ℝ) (hB : Measurable (Function.uncurry B)) (C : ℝ)
    (hBC : ∀ ω y, |B ω y| ≤ C) (hFB : ∀ ω y, |F ω y| ≤ B ω y) :
    |∫ ω, ∫ y, F ω y ∂K ω ∂P| ≤ ∫ ω, ∫ y, B ω y ∂K ω ∂P := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (outer_integrable P K B hB C hBC) (ae_of_all _ fun ω => ?_)
  exact norm_integral_le_of_norm_le (inner_integrable K B hB C hBC ω)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hFB ω y)

private lemma integrated_mul_add {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (K : ProbabilityTheory.Kernel Ω Y) [IsMarkovKernel K]
    (H : ℝ) (a c : Ω → Y → ℝ) (ha : Measurable (Function.uncurry a))
    (hc : Measurable (Function.uncurry c)) (Ca Cc : ℝ) (hac : ∀ ω y, |a ω y| ≤ Ca)
    (hcc : ∀ ω y, |c ω y| ≤ Cc) :
    ∫ ω, ∫ y, (H * a ω y + H * c ω y) ∂K ω ∂P =
      H * (∫ ω, ∫ y, a ω y ∂K ω ∂P) + H * (∫ ω, ∫ y, c ω y ∂K ω ∂P) := by
  have hin : ∀ ω, ∫ y, (H * a ω y + H * c ω y) ∂K ω =
      H * (∫ y, a ω y ∂K ω) + H * (∫ y, c ω y ∂K ω) := fun ω => by
    rw [integral_add ((inner_integrable K a ha Ca hac ω).const_mul H)
      ((inner_integrable K c hc Cc hcc ω).const_mul H), integral_const_mul, integral_const_mul]
  simp_rw [hin]
  rw [integral_add ((outer_integrable P K a ha Ca hac).const_mul H)
      ((outer_integrable P K c hc Cc hcc).const_mul H), integral_const_mul, integral_const_mul]

private lemma proj_abs_le (D : Trial) (a p : Level) (σ) (ω : SKSharp.Path.Point D) :
    |⟪SKSharp.Path.unitSpin D σ, SKSharp.Path.x D p ω⟫_ℝ - expectedSelfOverlap D a| ≤ 2 := by
  have h1 : |⟪SKSharp.Path.unitSpin D σ, SKSharp.Path.x D p ω⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      (by rw [SKSharp.Path.unitSpin_norm, one_mul]; exact SKSharp.Path.meanNorm D p ω)
  have h2 := SKSharp.Path.mean01 D a
  have h3 : |expectedSelfOverlap D a| ≤ 1 := abs_le.mpr ⟨by linarith [h2.1], h2.2⟩
  linarith [abs_sub (⟪SKSharp.Path.unitSpin D σ, SKSharp.Path.x D p ω⟫_ℝ) (expectedSelfOverlap D a)]

private lemma proj_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a p : Level) (j : Bool) :
    Measurable (Function.uncurry fun (ω : SKSharp.Path.Point D)
      (y : SKSharp.Twig.Record D 1) => SKSharp.Twig.proj D a p j ω y) := by
  have hu : Measurable (fun z : SKSharp.Path.Point D × SKSharp.Twig.Record D 1 =>
      SKSharp.Path.unitSpin D (z.2.2 j)) :=
    (measurable_of_finite (SKSharp.Path.unitSpin D)).comp
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have hx : Measurable (fun z : SKSharp.Path.Point D × SKSharp.Twig.Record D 1 =>
      SKSharp.Path.x D p z.1) :=
    (SKSharp.Path.xMeas hN ht p).comp measurable_fst
  exact (hu.inner hx).sub measurable_const

public theorem TwigOrdRaw : SKSharp.Twig.OrdRawStatement := by
  intro f b hS hP e q U hU
  unfold SKSharp.Twig.Stencils at hS
  unfold SKSharp.Twig.Pruned at hP
  obtain ⟨K, -, hSt⟩ := hS 1 e (fun _ => q) monotone_const U hU
  unfold SKSharp.Twig.Stencil at hSt
  obtain ⟨hPast, hRaw⟩ := hSt
  have hMark : IsMarkovKernel K := by
    unfold SKSharp.Twig.PastLaw at hPast
    exact hPast.1
  have : IsMarkovKernel K := hMark
  have hN2 : 2 ≤ b.D.N := by
    rw [show b.D.N = b.row + 1 from b.hN]
    have := b.hr
    omega
  have hPr : IsProbabilityMeasure (physicalLaw b.D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have : IsProbabilityMeasure (SKSharp.Path.law b.D) := by
    unfold SKSharp.Path.law
    infer_instance
  have hr : 0 ≤ b.r := by
    unfold SKSharp.Twig.Band.r
    unfold radius
    positivity
  have hA : 0 ≤ b.A := div_nonneg b.ht.1.le (by unfold hardStart; positivity)
  have hH : 0 ≤ b.H := mul_nonneg hr (Real.rpow_nonneg hA _)
  have hIgn : SKSharp.Heat.Sites.IgnoresMovingPair (D := b.D)
      (SKSharp.Twig.clipG b q) (none, false) (none, true) := by
    intro z z' hz
    show SKSharp.UpperFlank.centeredPairClipAt b.D b.H q (z (some 0, false)) (z (some 0, true)) =
      SKSharp.UpperFlank.centeredPairClipAt b.D b.H q (z' (some 0, false)) (z' (some 0, true))
    rw [hz (some 0, false) (by simp) (by simp), hz (some 0, true) (by simp) (by simp)]
  have hraw := hRaw (SKSharp.Twig.clipG b q) hIgn q (fun _ => le_rfl)
  have hpr := (hP 1 e (fun _ => q) K hPast 2 (by norm_num)).2 q le_rfl
  have hA2 : ∫ ω, ∫ y, |SKSharp.Twig.proj b.D q q false ω y| ^ 2 ∂K ω ∂SKSharp.Path.law b.D ≤
      SKSharp.Path.replicaMoment b.D q 1 2 := hpr false
  have hC2 : ∫ ω, ∫ y, |SKSharp.Twig.proj b.D q q true ω y| ^ 2 ∂K ω ∂SKSharp.Path.law b.D ≤
      SKSharp.Path.replicaMoment b.D q 1 2 := hpr true
  have hsq : ∀ j : Bool, ∀ (ω : SKSharp.Path.Point b.D) (y : SKSharp.Twig.Record b.D 1),
      |SKSharp.Twig.proj b.D q q j ω y| ^ 2 ≤ 4 := by
    intro j ω y
    have h1 : |SKSharp.Twig.proj b.D q q j ω y| ≤ 2 :=
      proj_abs_le b.D q q (y.2 j) ω
    nlinarith [abs_nonneg (SKSharp.Twig.proj b.D q q j ω y)]
  have hPj : ∀ j : Bool, Measurable (Function.uncurry fun (ω : SKSharp.Path.Point b.D)
      (y : SKSharp.Twig.Record b.D 1) => SKSharp.Twig.proj b.D q q j ω y) :=
    fun j => proj_measurable b.D hN2 b.ht.1 q q j
  have hMeas2 : ∀ j : Bool, Measurable (Function.uncurry fun (ω : SKSharp.Path.Point b.D)
      (y : SKSharp.Twig.Record b.D 1) => |SKSharp.Twig.proj b.D q q j ω y| ^ 2) :=
    fun j => ((hPj j).abs).pow_const 2
  have hBm : Measurable (Function.uncurry fun (ω : SKSharp.Path.Point b.D)
      (y : SKSharp.Twig.Record b.D 1) =>
        b.H * |SKSharp.Twig.proj b.D q q false ω y| ^ 2 +
          b.H * |SKSharp.Twig.proj b.D q q true ω y| ^ 2) :=
    (measurable_const.mul (hMeas2 false)).add (measurable_const.mul (hMeas2 true))
  have hBC : ∀ (ω : SKSharp.Path.Point b.D) (y : SKSharp.Twig.Record b.D 1),
      |b.H * |SKSharp.Twig.proj b.D q q false ω y| ^ 2 +
          b.H * |SKSharp.Twig.proj b.D q q true ω y| ^ 2| ≤ 8 * b.H := by
    intro ω y
    have s1 := hsq false ω y
    have s2 := hsq true ω y
    have hnn : 0 ≤ b.H * |SKSharp.Twig.proj b.D q q false ω y| ^ 2 +
        b.H * |SKSharp.Twig.proj b.D q q true ω y| ^ 2 :=
      add_nonneg (mul_nonneg hH (sq_nonneg _)) (mul_nonneg hH (sq_nonneg _))
    rw [abs_of_nonneg hnn]
    nlinarith [mul_le_mul_of_nonneg_left s1 hH, mul_le_mul_of_nonneg_left s2 hH]
  have hFB : ∀ (ω : SKSharp.Path.Point b.D) (y : SKSharp.Twig.Record b.D 1),
      |SKSharp.Twig.clipG b q (SKSharp.Twig.lifted y) * SKSharp.Twig.proj b.D q q false ω y *
          SKSharp.Twig.proj b.D q q true ω y| ≤
        b.H * |SKSharp.Twig.proj b.D q q false ω y| ^ 2 +
          b.H * |SKSharp.Twig.proj b.D q q true ω y| ^ 2 := by
    intro ω y
    have hG : |SKSharp.Twig.clipG b q (SKSharp.Twig.lifted y)| ≤ 2 * b.H :=
      SKSharp.UpperFlank.centeredPairClipAt_bound b.D hH q _ _
    rw [abs_mul, abs_mul]
    have hu := abs_nonneg (SKSharp.Twig.proj b.D q q false ω y)
    have hv := abs_nonneg (SKSharp.Twig.proj b.D q q true ω y)
    nlinarith [mul_le_mul_of_nonneg_right hG (mul_nonneg hu hv),
      mul_nonneg hH (sq_nonneg (|SKSharp.Twig.proj b.D q q false ω y| -
        |SKSharp.Twig.proj b.D q q true ω y|))]
  have hlin := integrated_mul_add (SKSharp.Path.law b.D) K b.H
    (fun ω y => |SKSharp.Twig.proj b.D q q false ω y| ^ 2)
    (fun ω y => |SKSharp.Twig.proj b.D q q true ω y| ^ 2)
    (hMeas2 false) (hMeas2 true) 4 4 (fun ω y => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq false ω y)
      (fun ω y => by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq true ω y)
  rw [hraw]
  calc |∫ ω, ∫ y, SKSharp.Twig.clipG b q (SKSharp.Twig.lifted y) *
          SKSharp.Twig.proj b.D q q false ω y * SKSharp.Twig.proj b.D q q true ω y
          ∂K ω ∂SKSharp.Path.law b.D|
      ≤ ∫ ω, ∫ y, (b.H * |SKSharp.Twig.proj b.D q q false ω y| ^ 2 +
          b.H * |SKSharp.Twig.proj b.D q q true ω y| ^ 2) ∂K ω ∂SKSharp.Path.law b.D :=
        integrated_abs_le _ K _ _ hBm (8 * b.H) hBC hFB
    _ = b.H * (∫ ω, ∫ y, |SKSharp.Twig.proj b.D q q false ω y| ^ 2 ∂K ω ∂SKSharp.Path.law b.D) +
          b.H * (∫ ω, ∫ y, |SKSharp.Twig.proj b.D q q true ω y| ^ 2 ∂K ω ∂SKSharp.Path.law b.D) :=
        hlin
    _ ≤ 2 * b.H * SKSharp.Path.replicaMoment b.D q 1 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hA2 hH, mul_le_mul_of_nonneg_left hC2 hH]

end SKSharp.Short.Proofs
