module
public import SKUpper.Marked.EndpointCompatibility
public import SKUpper.Marked.Potential
public import SKUpper.Marked.TwoAppends

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SKUpper.Marked

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

theorem compatibleContinuation_native_forkGraft
    {m j : ℕ} {T : FiniteTerminalGenealogy j} {A B : Type}
    [MeasurableSpace A] [MeasurableSpace B]
    (hrow : RowKernelStatement) (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (hj : q j = 0)
    (v : FiniteCascadeRecordVertex T)
    (U V : (d : ℕ) → FiniteTerminalGenealogy d)
    (revealArm : (d : ℕ) → RowRecords m (U d) → A)
    (testArm : (d : ℕ) → RowRecords m (V d) → B)
    (hReveal : ∀ d, Measurable (revealArm d)) (hTest : ∀ d, Measurable (testArm d)) :
    let pair : RecordAppend m T (A × B) :=
      ⟨v, fun d => .fork (U d) (V d), fun d => Prod.map (revealArm d) (testArm d),
        fun d => (hReveal d).prodMap (hTest d)⟩
    let test : RecordAppend m T B := ⟨v,V,testArm,hTest⟩
    let old := fun w : RawSample m pair.after => (pair.read w).1
    let revealed := fun w : RawSample m pair.after => (pair.read w).2.1
    let future := fun w : RawSample m pair.after => (pair.read w).2.2
    let entrance := fun w : RawSample m pair.after =>
      rowVertexEntrance R q v (((old w).1,0),(old w).2)
    ∃ P : ProbabilityMeasure (RawSample m pair.after),
      (P : Measure (RawSample m pair.after)) = rawLaw R q pair.after ∧
      CompatibleContinuation P (MeasurableSpace.comap old inferInstance)
        (MeasurableSpace.comap (fun w => (old w,revealed w)) inferInstance) future
        (fun w => test.kernel R q (rowScheduleKernel R q) (old w)) ∧
      CompatibleContinuation P (MeasurableSpace.comap entrance inferInstance)
        (MeasurableSpace.comap (fun w => (entrance w,revealed w)) inferInstance) future
        (fun w => test.kernel R q (rowScheduleKernel R q) (old w)) := by
  intro pair test old revealed future entrance
  let side : RecordAppend m T A := ⟨v,U,revealArm,hReveal⟩
  let edge := rowScheduleKernel R q
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hU := measurable_rowPotential R hclock
  have ha := rowScheduleKernel_apply R q hclock hU
  have hMarkov := rowScheduleKernel_markov R q hclock hU
    (hrow m R hR).2.2.2.2.1 hq
  let _ : IsProbabilityMeasure (rowRoot R) := (hrow m R hR).1
  let _ : IsProbabilityMeasure (rawLaw R q T) :=
    (hrow m R hR).2.2.2.2.2.2.2 j q T h0 hq hj
  let _ : IsProbabilityMeasure (rawLaw R q pair.after) :=
    (hrow m R hR).2.2.2.2.2.2.2 j q pair.after h0 hq hj
  let _ : IsMarkovKernel (side.kernel R q edge) := by
    have _ := rowGraftKernel_markov R q edge hMarkov U revealArm hReveal v
    unfold RecordAppend.kernel side
    infer_instance
  let _ : IsMarkovKernel (test.kernel R q edge) := by
    have _ := rowGraftKernel_markov R q edge hMarkov V testArm hTest v
    unfold RecordAppend.kernel test
    infer_instance
  have hG : (rawLaw R q pair.after).map pair.read =
      rawLaw R q T ⊗ₘ (side.kernel R q edge ×ₖ test.kernel R q edge) :=
    rawLaw_forkGraft_eq_compProd R q edge hMarkov ha U V revealArm testArm hReveal hTest v
  have hOld : (rawLaw R q pair.after).map old = rawLaw R q T := by
    change (rawLaw R q pair.after).map (Prod.fst ∘ pair.read) = _
    rw [← Measure.map_map measurable_fst pair.measurable_read, hG, ← Measure.fst,
      Measure.fst_compProd]
  let P := (rawLaw R q pair.after).toProbabilityMeasure
  have hLaw : (P : Measure (RawSample m pair.after)).map
      (fun w => (old w,revealed w,future w)) =
      (P : Measure (RawSample m pair.after)).map old ⊗ₘ
        (side.kernel R q edge ×ₖ test.kernel R q edge) := by
    change (rawLaw R q pair.after).map pair.read =
      (rawLaw R q pair.after).map old ⊗ₘ (side.kernel R q edge ×ₖ test.kernel R q edge)
    rw [hOld]
    exact hG
  have hFull := compatibleContinuation_of_siblingProduct P old revealed future
    pair.measurable_read.fst pair.measurable_read.snd.fst pair.measurable_read.snd.snd
    (side.kernel R q edge) (test.kernel R q edge) hLaw
  refine ⟨P,rfl,hFull,?_⟩
  let atVertex := fun y : RawSample m T => rowVertexEntrance R q v ((y.1,0),y.2)
  have hAtVertex : Measurable atVertex := (measurable_rowVertexEntrance R q v).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hp : MeasurableSpace.comap entrance inferInstance ≤
      MeasurableSpace.comap (fun w => (entrance w,revealed w)) inferInstance :=
    MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  have he : MeasurableSpace.comap (fun w => (entrance w,revealed w)) inferInstance ≤
      MeasurableSpace.comap (fun w => (old w,revealed w)) inferInstance :=
    MeasurableSpace.comap_le_comap_of_eq_comp (Prod.map atVertex id)
      (hAtVertex.prodMap measurable_id) rfl
  have hK : Measurable[MeasurableSpace.comap entrance inferInstance]
      (fun w => test.kernel R q edge (old w)) :=
    ((rowRecordKernel R q edge (V v.depth)).map (testArm v.depth)).measurable.comp
      (comap_measurable entrance)
  exact compatibleContinuation_of_subfields P _ _ _ _ _ _ hFull hp he hK

end SKUpper.Marked
