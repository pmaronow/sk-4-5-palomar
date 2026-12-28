module
public import SX.Long.Statements.Pin
public import LowerWindowScore

namespace SKSharp.Long.Proofs

open Filter MeasureTheory ProbabilityTheory Set SKUpper

private instance tb_law_prob (D : SKUpper.Trial) :
    IsProbabilityMeasure (SKSharp.Path.law D) := by
  unfold SKSharp.Path.law; infer_instance

private theorem tb_abs_integral_le (D : SKUpper.Trial) {F : SKSharp.Path.Point D → ℝ} {C : ℝ}
    (h : ∀ ω, |F ω| ≤ C) : |∫ ω, F ω ∂SKSharp.Path.law D| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (f := F) (C := C) (μ := SKSharp.Path.law D)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)
  simpa [Real.norm_eq_abs] using h1

private theorem tb_centered_part (D : SKUpper.Trial) (χ : Measure LongList) [IsFiniteMeasure χ]
    (F : LongList → SKSharp.Path.Point D → ℝ) (hF : Measurable (Function.uncurry F))
    (c : ℝ) (hc : ∀ z ω, |F z ω| ≤ c) :
    Measurable (Function.uncurry (fun z ω => F z ω - ∫ u, F z u ∂SKSharp.Path.law D)) ∧
      Integrable (Function.uncurry (fun z ω => F z ω - ∫ u, F z u ∂SKSharp.Path.law D))
        (χ.prod (SKSharp.Path.law D)) ∧
      ∀ z ω, |F z ω - ∫ u, F z u ∂SKSharp.Path.law D| ≤ 2 * c := by
  have hI : Measurable (fun z : LongList => ∫ u, F z u ∂SKSharp.Path.law D) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have hbd : ∀ z ω, |F z ω - ∫ u, F z u ∂SKSharp.Path.law D| ≤ 2 * c := by
    intro z ω
    have hm := tb_abs_integral_le D (F := F z) (C := c) (fun u => hc z u)
    have h1 := hc z ω
    calc |F z ω - ∫ u, F z u ∂SKSharp.Path.law D|
        ≤ |F z ω| + |∫ u, F z u ∂SKSharp.Path.law D| := abs_sub _ _
      _ ≤ c + c := add_le_add h1 hm
      _ = 2 * c := by ring
  have hmeas : Measurable (fun p : LongList × SKSharp.Path.Point D =>
      F p.1 p.2 - ∫ u, F p.1 u ∂SKSharp.Path.law D) :=
    hF.sub (hI.comp measurable_fst)
  refine ⟨hmeas, Integrable.of_bound hmeas.aestronglyMeasurable (2 * c)
    (Filter.Eventually.of_forall fun p => ?_), hbd⟩
  rw [Real.norm_eq_abs]
  exact hbd p.1 p.2

private theorem tb_centeredSelf_joint (D : SKUpper.Trial) :
    Measurable (fun p : Level × SKSharp.Path.Point D => centeredSelf D p.1 p.2) := by
  have h : Measurable (fun p : Level × Sample D => centeredSelf D p.1 p.2) :=
    (QuantitativeFollowup.measurable_uncurry_vectorSelfOverlap D.profile.val D.β
      (oldTime D) (oldTimeBound D)).sub
      ((QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D)).measurable.comp measurable_fst)
  have hs : Measurable (Prod.map (id : Level → Level)
      (fun ω : SKSharp.Path.Point D => (show Sample D from ω))) :=
    measurable_id.prodMap (SKSharp.Path.measurable_sample D)
  exact h.comp hs

private theorem tb_raw_bound {L : ℝ} {f : LongTest} (hf : SKSharp.Long.Test L f)
    (z : LongList) (x y : ℝ) : |f z x y| ≤ L * (|x| + |y|) := by
  have h := hf.lip z x y 0 0
  simpa only [hf.anchor z, sub_zero] using h

private theorem tb_centered_meas (D : SKUpper.Trial) {L : ℝ} {f : LongTest}
    (hf : SKSharp.Long.Test L f) :
    Measurable (Function.uncurry (fun (z : LongList) (ω : SKSharp.Path.Point D) =>
      f z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω))) := by
  have hc := tb_centeredSelf_joint D
  have hq : Measurable (fun p : LongList × SKSharp.Path.Point D => (p.1.2, p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have hq' : Measurable (fun p : LongList × SKSharp.Path.Point D => (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hfst : Measurable (fun p : LongList × SKSharp.Path.Point D => p.1) := measurable_fst
  have h2 := hc.comp hq
  have h1 := hc.comp hq'
  have hg := hfst.prodMk (h2.prodMk h1)
  have key := hf.meas.comp hg
  exact key

private theorem tb_raw_meas (D : SKUpper.Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {L : ℝ}
    {f : LongTest} (hf : SKSharp.Long.Test L f) :
    Measurable (Function.uncurry (fun (z : LongList) (ω : SKSharp.Path.Point D) =>
      f z (SKSharp.Thermal.planted D z.2 ω) (SKSharp.Thermal.planted D z.1 ω))) := by
  have hp := SKSharp.Thermal.planted_joint_measurable D hN ht
  have hq : Measurable (fun p : LongList × SKSharp.Path.Point D => (p.1.2, p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have hq' : Measurable (fun p : LongList × SKSharp.Path.Point D => (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hfst : Measurable (fun p : LongList × SKSharp.Path.Point D => p.1) := measurable_fst
  have h2 := hp.comp hq
  have h1 := hp.comp hq'
  have hg := hfst.prodMk (h2.prodMk h1)
  have key := hf.meas.comp hg
  exact key

private theorem tb_centered_pointwise (D : SKUpper.Trial) {L : ℝ} {f : LongTest}
    (hf : SKSharp.Long.Test L f) (z : LongList) (ω : SKSharp.Path.Point D) :
    |f z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω)| ≤ 2 * L := by
  refine (tb_raw_bound hf z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω)).trans ?_
  have h1 : |centeredSelf D z.2 ω| ≤ 1 := SKSharp.Path.centeredSelf_bound D z.2 ω
  have h2 : |centeredSelf D z.1 ω| ≤ 1 := SKSharp.Path.centeredSelf_bound D z.1 ω
  have hs : |centeredSelf D z.2 ω| + |centeredSelf D z.1 ω| ≤ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hs hf.pos
  linarith

private theorem tb_raw_pointwise (D : SKUpper.Trial) {L : ℝ} {f : LongTest}
    (hf : SKSharp.Long.Test L f) (z : LongList) (ω : SKSharp.Path.Point D) :
    |f z (SKSharp.Thermal.planted D z.2 ω) (SKSharp.Thermal.planted D z.1 ω)| ≤ 8 * L := by
  refine (tb_raw_bound hf z (SKSharp.Thermal.planted D z.2 ω)
    (SKSharp.Thermal.planted D z.1 ω)).trans ?_
  have h1 := SKSharp.Thermal.planted_abs_le D z.2 ω
  have h2 := SKSharp.Thermal.planted_abs_le D z.1 ω
  have hs : |SKSharp.Thermal.planted D z.2 ω| + |SKSharp.Thermal.planted D z.1 ω| ≤ 8 := by
    linarith
  have := mul_le_mul_of_nonneg_left hs hf.pos
  linarith

public theorem TestBounds : SKSharp.Long.TestBoundsStatement := by
  unfold SKSharp.Long.TestBoundsStatement SKSharp.Long.Local SKSharp.Long.Bounded
  intro D i t hB χ hχ L f hf
  have hN : 2 ≤ D.N := hB.moment.1
  have ht : 0 < D.ρ := hB.moment.2.2.1
  have : IsFiniteMeasure χ := hχ.finite
  have hA := tb_centered_part D χ
    (fun z ω => f z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω))
    (tb_centered_meas D hf) (2 * L) (tb_centered_pointwise D hf)
  have hR := tb_centered_part D χ
    (fun z ω => f z (SKSharp.Thermal.planted D z.2 ω) (SKSharp.Thermal.planted D z.1 ω))
    (tb_raw_meas D hN ht hf) (8 * L) (tb_raw_pointwise D hf)
  refine ⟨⟨hA.1, hA.2.1, ?_⟩, ⟨hR.1, hR.2.1, ?_⟩, ?_⟩
  · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun ω =>
      le_trans (hA.2.2 z ω) (by linarith)
  · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun ω =>
      le_trans (hR.2.2 z ω) (by linarith)
  · intro z
    exact Filter.Eventually.of_forall fun ω =>
      le_trans (hA.2.2 z ω) (by linarith)

end SKSharp.Long.Proofs
