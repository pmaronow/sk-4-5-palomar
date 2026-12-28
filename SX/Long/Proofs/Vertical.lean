module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open MeasureTheory Set ProbabilityTheory SKUpper

private theorem vert_prod_integral_measurable {X Y Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {P : X → Ω → ℝ} {G : Y → Ω → ℝ}
    (hP : Measurable (Function.uncurry P)) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p : X × Y => ∫ ω, P p.1 ω * G p.2 ω ∂ν) := by
  have hJ1 : Measurable (fun q : (X × Y) × Ω => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hJ2 : Measurable (fun q : (X × Y) × Ω => (q.1.2, q.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  exact ((hP.comp hJ1).mul (hG.comp hJ2)).stronglyMeasurable.integral_prod_right'.measurable

private theorem vert_integral_right_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] {G : X × Y → ℝ}
    (hG : Measurable G) : Measurable (fun x : X => ∫ y, G (x, y) ∂ν) :=
  hG.stronglyMeasurable.integral_prod_right'.measurable

private theorem vert_abs_indicator_le {Y : Type*} (S : Set Y) (f : Y → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C) (y : Y) : |S.indicator f y| ≤ C := by
  unfold Set.indicator
  split_ifs
  · exact hf y
  · simpa using hC

private theorem vert_hfun_abs_le (D : Trial) (P : Field D) (b : Bool) {L : ℝ} (hL : 0 ≤ L)
    (hfresh : ∀ y ω, |longFreshObservation D b y ω| ≤ 4)
    (hP : ∀ z ω, |P z ω| ≤ 4*L) (z : LongList) (y : Level) :
    |Hfun D P b z y| ≤ 4*L*4 := by
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  unfold Hfun
  have key : ∀ ω, ‖P z ω * longFreshObservation D b y ω‖ ≤ 4*L*4 := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hP z ω) (hfresh y ω) (abs_nonneg _) (by linarith)
  have h := norm_integral_le_of_norm_le_const
    (f := fun ω => P z ω * longFreshObservation D b y ω) (C := 4*L*4)
    (μ := Path.law D) (Filter.Eventually.of_forall key)
  simpa [Real.norm_eq_abs] using h

private theorem vert_hfun_measurable (D : Trial) (P : Field D) (b : Bool)
    (hP : Measurable (Function.uncurry P))
    (hF : Measurable (Function.uncurry (longFreshObservation D b))) :
    Measurable (Function.uncurry (Hfun D P b)) := by
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  exact vert_prod_integral_measurable (X := LongList) (Y := Level) (Path.law D) hP hF

private theorem vert_interval_eq_integral (D : Trial) (P : Field D) (b : Bool)
    (l u : LongList → Level) (z : LongList) :
    interval D P b l u z =
      ∫ y, {p : LongList × Level | p.2 ∈ Icc (l p.1) (u p.1)}.indicator
        (Function.uncurry (Hfun D P b)) (z, y) ∂freeMeasure D := by
  have hI := integral_indicator (μ := freeMeasure D) (f := Hfun D P b z)
    (measurableSet_Icc (a := l z) (b := u z))
  unfold interval
  rw [← hI]
  congr 1

private theorem vert_interval_measurable (D : Trial) (P : Field D) (b : Bool)
    (hH : Measurable (Function.uncurry (Hfun D P b)))
    {l u : LongList → Level} (hl : Measurable l) (hu : Measurable u) :
    Measurable (interval D P b l u) := by
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hS : MeasurableSet {p : LongList × Level | p.2 ∈ Icc (l p.1) (u p.1)} := by
    have h1 : MeasurableSet {p : LongList × Level | l p.1 ≤ p.2} :=
      measurableSet_le (hl.comp measurable_fst) measurable_snd
    have h2 : MeasurableSet {p : LongList × Level | p.2 ≤ u p.1} :=
      measurableSet_le measurable_snd (hu.comp measurable_fst)
    have hset : {p : LongList × Level | p.2 ∈ Icc (l p.1) (u p.1)} =
        {p : LongList × Level | l p.1 ≤ p.2} ∩ {p : LongList × Level | p.2 ≤ u p.1} := by
      ext p
      simp [Set.mem_Icc]
    rw [hset]
    exact h1.inter h2
  have hG : Measurable
      ({p : LongList × Level | p.2 ∈ Icc (l p.1) (u p.1)}.indicator
        (Function.uncurry (Hfun D P b))) :=
    hH.indicator hS
  have heq : interval D P b l u =
      fun z => ∫ y, {p : LongList × Level | p.2 ∈ Icc (l p.1) (u p.1)}.indicator
        (Function.uncurry (Hfun D P b)) (z, y) ∂freeMeasure D := by
    funext z
    exact vert_interval_eq_integral D P b l u z
  rw [heq]
  exact vert_integral_right_measurable (freeMeasure D) hG

private theorem vert_interval_integrable (D : Trial) (P : Field D) (b : Bool)
    (l u : LongList → Level) (χ : Measure LongList) [IsFiniteMeasure χ]
    [IsFiniteMeasure (freeMeasure D)] {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p : LongList × Level, |Function.uncurry (Hfun D P b) p| ≤ C)
    (hmeas : Measurable (interval D P b l u)) :
    Integrable (interval D P b l u) χ := by
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * (freeMeasure D).real univ)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [vert_interval_eq_integral D P b l u z]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact vert_abs_indicator_le _ _ hC hbound (z, y)

public theorem Vertical : SKSharp.Long.VerticalStatement := by
  unfold SKSharp.Long.VerticalStatement
  intro hfresh
  unfold SKSharp.Long.Local
  intro D i t hB χ hχ L f hf w P hP b l u hl hu
  obtain ⟨hPv, hPb⟩ := hP
  obtain ⟨hPm, -, -⟩ := hPv
  obtain ⟨hFm, hFb, -, -⟩ := hfresh D hB.moment b
  have hLnn : 0 ≤ L := hf.pos
  have : IsFiniteMeasure χ := hχ.finite
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hH : Measurable (Function.uncurry (Hfun D P b)) :=
    vert_hfun_measurable D P b hPm hFm
  have hHb : ∀ p : LongList × Level, |Function.uncurry (Hfun D P b) p| ≤ 4*L*4 :=
    fun p => vert_hfun_abs_le D P b hLnn hFb hPb p.1 p.2
  have hmeas : Measurable (interval D P b l u) :=
    vert_interval_measurable D P b hH hl hu
  refine ⟨hmeas, ?_, ?_⟩
  · refine Integrable.of_bound hH.aestronglyMeasurable (4*L*4)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hHb p
  · exact vert_interval_integrable D P b l u χ (by linarith) hHb hmeas

end SKSharp.Long.Proofs
