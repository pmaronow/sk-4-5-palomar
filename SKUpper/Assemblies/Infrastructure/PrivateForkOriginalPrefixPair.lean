module
public import SKUpper.Assemblies.III.ReservedPrivateForkPayoffV6
public import SKUpper.Assemblies.VI.ReservedClassSevenOverrunRowV4

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked

namespace SKUpper.PrivateForkGeometry

theorem privateForkOriginalPrefixPairV6 : PrivateForkOriginalPrefixPairV6Statement := by
  intro D K tag domain p q hqp G original
  let R := physicalRow D
  let path : Fin 2 → Fin 4 := ![0,2]
  let mark : Fin 2 → Level := ![p,q]
  let obs : RawSample D.N G.tree → ObservedTreeSample D.N 4 2 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun j => fieldAlong R G.level G.tree (G.labels (path j)) 0 y.2 (mark j))
  have hObs : Measurable obs :=
    measurable_fst.prodMk
      ((Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp
        measurable_snd).prodMk
        (Measurable.of_eval fun j => (measurable_fieldAlong R G.level G.tree (G.labels (path j))
          (mark j)).comp (measurable_const.prodMk measurable_snd)))
  let read := fun y : ObservedTreeSample D.N 4 2 => (y.1, y.2.2 0, y.2.2 1)
  have hRead : Measurable read := measurable_fst.prodMk
    (((measurable_pi_apply 0).comp measurable_snd.snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd.snd))
  let pairRead := fun y : RawSample D.N G.tree =>
    ((y.1, fieldAlong R G.level G.tree (G.labels 0) 0 y.2 q),
      fieldAlong R G.level G.tree (G.labels 0) 0 y.2 p)
  have hPrefix : Measurable pairRead :=
    (measurable_fst.prodMk ((measurable_fieldAlong R G.level G.tree (G.labels 0) q).comp
      (measurable_const.prodMk measurable_snd))).prodMk
      ((measurable_fieldAlong R G.level G.tree (G.labels 0) p).comp
        (measurable_const.prodMk measurable_snd))
  let reorder := fun y : ReservedPrefixRecordV4 D => (y.1.1,y.2,y.1.2)
  have hReorder : Measurable reorder := measurable_fst.fst.prodMk
    (measurable_snd.prodMk measurable_fst.snd)
  have hMeet : meetLevel G.level (G.labels 0) (G.labels 2) = q := by
    obtain ⟨_, rfl⟩ := original
    rfl
  have hReadEq : read ∘ obs = reorder ∘ pairRead := by
    funext y
    have h := fieldAlong_agree_before_meet R G.level G.schedule.1 G.tree (G.labels 0)
      (G.labels 2) 0 y.2 q hMeet.ge
    exact Prod.ext rfl (Prod.ext rfl h.symm)
  have hNative := reservedProtectedRow_prefixRead_map_eqV4 D original (r := p) (Or.inr rfl)
  have hPhysical := reservedPrefixReadPhysical_map_eqV4 domain hqp.le
  change ((rawLaw R G.level G.tree).map obs).map read = _
  rw [Measure.map_map hRead hObs, hReadEq, ← Measure.map_map hReorder hPrefix, hNative,
    ← hPhysical, Measure.map_map hReorder (reservedPrefixReadPhysical_measurableV4 D q p)]
  rfl

end SKUpper.PrivateForkGeometry
