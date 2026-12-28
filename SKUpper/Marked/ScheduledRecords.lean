module
public import SKUpper.Marked.ProtectedAppends

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

theorem scheduledContinuation {I : Type} [MeasurableSpace I] {m d : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Measurable (R.clock i)) (q : I → ℕ → Level)
    (hq : ∀ j, Measurable (fun i => q i j)) (T : FiniteTerminalGenealogy d) :
    ∃ κ : Kernel (I × RowEntrance m) (RowRecords m T), IsSFiniteKernel κ ∧
      ∀ z : I × RowEntrance m, κ z = treeContinuation R z.2.1 (q z.1) T z.2.2 := by
  induction T with
  | leaf =>
    refine ⟨(rowGibbsKernel R).comap _ measurable_snd,inferInstance,fun z => ?_⟩
    exact rowGibbsKernel_apply R z.2
  | fork S U hs hu =>
    obtain ⟨s,hs,es⟩ := hs
    obtain ⟨u,hu,eu⟩ := hu
    exact ⟨s ×ₖ u,inferInstance,fun z => by rw [Kernel.prod_apply,es,eu,treeContinuation]⟩
  | @advance d T ih =>
    obtain ⟨k,hk,ek⟩ := ih
    let edge := (rowStieltjesKernel R).comap
      (fun z : I × RowEntrance m => (z.2.1,q z.1 (d+1),q z.1 d,z.2.2))
      (measurable_snd.fst.prodMk (((hq _).comp measurable_fst).prodMk
        (((hq _).comp measurable_fst).prodMk measurable_snd.snd)))
    let step := fun z : (I × RowEntrance m) × VectorBrownianSample m =>
      (z.1.1,z.1.2.1,edgeField R (q z.1.1 (d+1)) z.1.2.2 z.2 (q z.1.1 d))
    have hstep : Measurable step := measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      ((measurable_edgeField R hc).comp (((hq _).comp measurable_fst.fst).prodMk
        (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk ((hq _).comp measurable_fst.fst))))))
    let next := k.comap step hstep
    refine ⟨edge ⊗ₖ next,inferInstance,fun z => ?_⟩
    rw [treeContinuation,Kernel.compProd_apply_eq_compProd_sectR,measure_compProd_eq_bind_record]
    have e : edge z = freshEdge R z.2.1 (q z.1 (d+1)) (q z.1 d) z.2.2 :=
      rowStieltjesKernel_apply R hc (measurable_rowPotential R hc) _
    rw [e]
    congr 1
    funext w
    rw [Kernel.sectR_apply,show next (z,w) = k (step (z,w)) from rfl,ek]

theorem scheduledRawLaw {I : Type} [MeasurableSpace I] {m d : ℕ}
    (R : CascadeRow m) (hr : AdmissibleRow R) (q : I → ℕ → Level)
    (hq : ∀ j, Measurable (fun i => q i j)) (T : FiniteTerminalGenealogy d) :
    Measurable (fun i => rawLaw R (q i) T) := by
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hr.2.2.2 i).2.1.measurable
  let hp := rowRoot_probability R (rootTilt m R hr)
  obtain ⟨k,hk,ek⟩ := scheduledContinuation R hc q hq T
  let next := k.comap (fun z : I × Couplings m => (z.1,z.2,0)) (by fun_prop)
  let K := Kernel.const I (rowRoot R) ⊗ₖ next
  suffices h : ∀ i, K i = rawLaw R (q i) T by simpa only [← h] using K.measurable
  intro i
  dsimp only [K]
  rw [Kernel.compProd_apply_eq_compProd_sectR,measure_compProd_eq_bind_record,Kernel.const_apply,rawLaw]
  congr 1
  funext g
  rw [Kernel.sectR_apply,show next (i,g) = k (i,g,0) from rfl,ek]

theorem scheduledRecordIntegral {I : Type} [MeasurableSpace I] {m d : ℕ}
    (R : CascadeRow m) (hr : AdmissibleRow R) (q : I → ℕ → Level)
    (hq : ∀ j, Measurable (fun i => q i j)) (T : FiniteTerminalGenealogy d)
    {Z : RawSample m T → ℝ} (hZ : Measurable Z) :
    Measurable (fun i => ∫ x, Z x ∂rawLaw R (q i) T) :=
  (hZ.stronglyMeasurable.integral_kernel (κ := ⟨_,scheduledRawLaw R hr q hq T⟩)).measurable

end SKUpper.Marked
