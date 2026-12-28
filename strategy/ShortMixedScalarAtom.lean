module
public import ShortMixedDoubleActual
public import FRSB.QuotientContinuity

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

theorem parisiMeasure_noAtom_of_free_noAtom (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s∈Icc (0:ℝ) 1) (hμ : μ∈scalarFloor s) (q : Paper.Overlap) (h₀ : 0<q)
    (hν : parisiFreeMeasure μ s {q}=0) : (μ : Measure Paper.Overlap) {q}=0 := by
  have hq : zeroOverlap∉({q} : Set Paper.Overlap) := by
    intro he
    have h : zeroOverlap=q := he
    exact h₀.ne' h.symm
  have e := congrArg (fun ν : Measure Paper.Overlap => ν univ)
    (nativeFree_restrict_eq μ s hs hμ (measurableSet_singleton q) hq)
  rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,hν] at e
  exact e.symm

theorem parisiCDF_continuousAt_of_noAtom_at (μ : Paper.ParisiMeasure) (q : Paper.Overlap)
    (h : (μ : Measure Paper.Overlap) {q}=0) : ContinuousAt (parisiCDF μ) (q:ℝ) := by
  apply continuousAt_iff_continuous_left'_right'.mpr
  refine ⟨?_,(continuousWithinAt_Ioi_iff_Ici).mpr (parisiCDF_continuousWithinAt_right μ q)⟩
  let A : Set Paper.Overlap := {t : Paper.Overlap | (t:ℝ)<q}
  have hSet : {t : Paper.Overlap | (t:ℝ)≤q}=A∪{q} := by
    ext t
    change (t:ℝ)≤q ↔ (t:ℝ)<q ∨ t=q
    rw [le_iff_lt_or_eq,Subtype.ext_iff]
  have he : (μ : Measure Paper.Overlap) (A∪{q})=(μ : Measure Paper.Overlap) A := by
    apply le_antisymm _ (measure_mono Set.subset_union_left)
    exact (measure_union_le (μ := (μ : Measure Paper.Overlap)) A {q}).trans_eq (by rw [h,add_zero])
  have hC : parisiCDF μ q=((μ : Measure Paper.Overlap) A).toReal := by
    rw [parisiCDF,hSet,he]
  change Tendsto (parisiCDF μ) (𝓝[<] (q:ℝ)) (𝓝 (parisiCDF μ q))
  rw [hC]
  exact tendsto_parisiCDF_left μ q

end
end SKSharp.Scalar

namespace SKSharp.Heat.Sites
noncomputable section

open CompactRow MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O] {n : ℕ}

theorem twiceScalarRun_actual_curvature (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (p : Level) (hp₀ : 0<p) (hp₁ : p<1) (hν : freeMeasure D {p}=0)
    (S : Spine (Name O)) (hS : S.excludesClock p) (a b : O) (hab : a≠b) (i j : ℕ) (hij : i≠j)
    (ho : (S.plug (scalarPairTree (.inl a) (.inl b) p)).orderedForks)
    (hOld : (S.plug (scalarPairTree (.inl a) (.inl b) p)).labels=(active (O := O) ∅).val) :
    twiceScalarRun D (ofTrial D hn hρ clock) p (S.plug (scalarPairTree (.inl a) (.inl b) p)) (pair a b) i j =
      (4/(scalarSpeed D)^2)*curvature (scalarSpeed D) (imageProfile D) (varianceMap D p) := by
  let μ := imageProfile D
  have hs : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hNo (z : ClockLevel) (hz : 0<z) : (μ : Measure Paper.Overlap) {z}=0 := by
    apply parisiMeasure_noAtom_of_free_noAtom μ D.s hs mass.2.1 z hz
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 z
  obtain ⟨_,hm,hz,_⟩ := trialVarianceClock_properties D clock
  have hp : 0<varianceMap D p := hz ▸ hm hp₀
  have hCDF (r : ℝ) (hr : r∈Ioo ((varianceMap D p : Level):ℝ) 1) : ContinuousAt (parisiCDF μ) r := by
    let z : Paper.Overlap := ⟨r,⟨(varianceMap D p).property.1.trans hr.1.le,hr.2.le⟩⟩
    have hz' : 0<z := hp.trans hr.1
    exact parisiCDF_continuousAt_of_noAtom_at μ z (hNo z hz')
  exact twiceScalarRun_eq_curvature D hn hN hρ clock mass p hp₀ hp₁ hν (hNo _ hp) hCDF S hS a b hab i j hij ho hOld

end
end SKSharp.Heat.Sites
