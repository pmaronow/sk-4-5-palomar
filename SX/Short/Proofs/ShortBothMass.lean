module
public import SX.Short.Statements.Weights

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open SKSharp.UpperFlank SKSharp.History

private theorem ae_transfer {α : Type} [MeasurableSpace α] {μ ν : Measure α} {p : α → Prop}
    (h : μ ≤ ν) (hp : ∀ᵐ a ∂ν, p a) : ∀ᵐ a ∂μ, p a := by
  rw [ae_iff] at hp ⊢
  have hle := Measure.le_iff'.1 h
  exact le_antisymm ((hle _).trans hp.le) zero_le

private theorem win_eq {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (w : Word) (z : Z) :
    u.window w z = Icc (rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z))
      (rankMark u.ζ (2*upperRankShift x.r x.A w.length) (u.o z)) := by
  simp [ShortRun.window, ShortRun.p, upperChoiceShift]

private theorem coord_le_iff {D : Trial} (hD : StrictMono (varianceMap D)) (a b : Level) :
    a ≤ b ↔ BandIntervalAxis.coordinate D .scalar a ≤ BandIntervalAxis.coordinate D .scalar b := by
  show a ≤ b ↔ (varianceMap D a : ℝ) ≤ (varianceMap D b : ℝ)
  rw [Subtype.coe_le_coe]
  exact hD.le_iff_le.symm

private theorem coord_measurable {D : Trial} (clock : VarianceClockGeometry D) :
    Measurable (fun q : Level => BandIntervalAxis.coordinate D .scalar q) := by
  obtain ⟨e, he⟩ := clock.2.2.2.1
  have hv : varianceMap D = ⇑e := funext fun q => (he q).symm
  have hvm : Measurable (varianceMap D) := by
    rw [hv]
    exact e.continuous.measurable
  have hc : Measurable (fun q : Level => (q : ℝ)) := continuous_subtype_val.measurable
  exact hc.comp hvm

private theorem strip_bill {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (M : Z → Prop) (L δ : Z → ℝ) (c B : ℝ) (G : Z → ℝ)
    (hL : Measurable L) (hδ : Measurable δ)
    (hM : ∀ z, M z ↔ (L z ≤ c ∧ c ≤ L z + δ z))
    (hint : Integrable (fun z => (δ z)⁻¹) χ) (hpos : ∀ᵐ z ∂χ, 0 < δ z)
    (hB : ∫ z in {z | L z ≤ c ∧ c ≤ L z + δ z}, (δ z)⁻¹ ∂χ ≤ B)
    (hG : ∀ z, G z = {z | M z}.indicator (fun z => (δ z)⁻¹) z) :
    Integrable G χ ∧ SKSharp.UpperFlank.listAbs χ G ≤ B := by
  classical
  have hSm : MeasurableSet {z | L z ≤ c ∧ c ≤ L z + δ z} :=
    (measurableSet_le hL measurable_const).inter
      (measurableSet_le measurable_const (hL.add hδ))
  have hSM : {z | M z} = {z | L z ≤ c ∧ c ≤ L z + δ z} := by
    ext z
    exact hM z
  have hGfun : G = {z | L z ≤ c ∧ c ≤ L z + δ z}.indicator (fun z => (δ z)⁻¹) := by
    funext z
    rw [hG z, hSM]
  have hnn : ∀ᵐ z ∂χ, 0 ≤ G z := by
    filter_upwards [hpos] with z hz
    rw [hGfun]
    by_cases h : L z ≤ c ∧ c ≤ L z + δ z
    · simp [Set.indicator, h, inv_nonneg, hz.le]
    · simp [Set.indicator, h]
  refine ⟨?_, ?_⟩
  · rw [hGfun]
    exact hint.indicator hSm
  · unfold SKSharp.UpperFlank.listAbs
    rw [integral_congr_ae (hnn.mono fun z hz => abs_of_nonneg hz)]
    rw [hGfun, integral_indicator hSm]
    exact hB

private theorem both_mass {s n} {Z : Type} [MeasurableSpace Z]
    (probe : ShortStripProbeStatement) (x : ShortCase s n) (u : ShortRun x Z)
    (hu : u.Valid) (w : Word) (hw : w.length ≤ x.d) : u.BothMass w := by
  classical
  obtain ⟨b, hb⟩ := hu.caps
  have hGeo := x.geometry
  unfold ShortBandGeometry at hGeo
  obtain ⟨hA, hclock, -, hη₁, hη₂, hη₃, hae, -⟩ := hGeo
  have := hu.finite
  have := hu.listFinite
  have hN : 0 < x.D.N := by
    have h1 := x.time.1
    have h2 := x.size
    show 0 < x.O.N
    omega
  have hr : 0 < x.r := SKSharp.radius_pos hN
  have hA0 : (0:ℝ) < x.A := lt_of_lt_of_le (by norm_num) hA
  have hμ : u.ζ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    hb.sub.trans (hη₃.trans (Measure.restrict_mono (fun q hq => hq.1.1) le_rfl))
  have hfine := hb.sub.trans hη₂
  have hae' := ae_transfer hb.sub hae
  have key := probe Z x.D x.i x.U u.ζ u.χ u.o x.r x.A x.d u.j w.length
    hu.growth.rankMeas hr hA hclock hw hu.scheduled x.band hμ hfine
    (hae'.mono fun q hq => hq.2) x.coarse
  obtain ⟨hk1, hk2, hk3⟩ := key
  have hpos : ∀ᵐ z ∂u.χ, 0 < u.δ w.length z :=
    hk1.mono fun z hz => lt_of_lt_of_le (upperShift_pos hr hA0 w.length) hz.1
  unfold ShortRun.BothMass
  refine ⟨hk2, ?_, ?_⟩
  · filter_upwards [hk1] with z hz
    rw [win_eq]
    exact hz.2.2
  · intro y
    have hmono : StrictMono (varianceMap x.D) := hclock.2.2.2.2.1
    have hLm : Measurable (fun z => BandIntervalAxis.coordinate x.D .scalar
        (rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z))) :=
      (coord_measurable hclock).comp ((rankMark_measurable u.ζ _).comp hu.growth.rankMeas)
    have hUm : Measurable (fun z => BandIntervalAxis.coordinate x.D .scalar
        (rankMark u.ζ (2*upperRankShift x.r x.A w.length) (u.o z))) :=
      (coord_measurable hclock).comp ((rankMark_measurable u.ζ _).comp hu.growth.rankMeas)
    have hδm : Measurable (fun z => u.δ w.length z) := hUm.sub hLm
    have hM : ∀ z, y ∈ u.window w z ↔
        (BandIntervalAxis.coordinate x.D .scalar
            (rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z)) ≤
          BandIntervalAxis.coordinate x.D .scalar y ∧
        BandIntervalAxis.coordinate x.D .scalar y ≤
          BandIntervalAxis.coordinate x.D .scalar
            (rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z)) + u.δ w.length z) := by
      intro z
      have hsum : BandIntervalAxis.coordinate x.D .scalar
            (rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z)) + u.δ w.length z =
          BandIntervalAxis.coordinate x.D .scalar
            (rankMark u.ζ (2*upperRankShift x.r x.A w.length) (u.o z)) := by
        simp only [ShortRun.δ, shortClockGap, BandIntervalAxis.coordinate]
        ring
      rw [win_eq, Set.mem_Icc, coord_le_iff hmono, coord_le_iff hmono, hsum]
    have hG : ∀ z, u.splitMass w y z =
        {z | y ∈ u.window w z}.indicator (fun z => (u.δ w.length z)⁻¹) z := by
      intro z
      rw [Set.indicator_apply]
      unfold ShortRun.splitMass
      by_cases h : y ∈ u.window w z
      · simp only [h, Set.mem_ofPred_eq, ↓reduceIte]
      · simp only [h, Set.mem_ofPred_eq, ↓reduceIte]
    exact strip_bill u.χ (fun z => y ∈ u.window w z)
      (fun z => BandIntervalAxis.coordinate x.D .scalar
        (rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z)))
      (fun z => u.δ w.length z) (BandIntervalAxis.coordinate x.D .scalar y)
      (3*x.density*u.depthLoss w) (fun z => u.splitMass w y z)
      hLm hδm hM hk2 hpos (hk3 (BandIntervalAxis.coordinate x.D .scalar y)) hG

public theorem ShortBothMass : SKSharp.ShortBothMassStatement := by
  unfold SKSharp.ShortBothMassStatement SKSharp.ShortThen
  intro norm probe Z _ s a
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x _ u hu f w hw _
  exact both_mass probe x u hu w hw

end SKSharp.Short.Proofs
