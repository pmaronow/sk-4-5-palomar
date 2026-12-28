module
public import SKUpper.Marked.Endpoint

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SKUpper.Marked

open QuantitativePaper

private theorem map_bind_eq {A B C : Type} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A)
    (F : A → Measure B) (hF : Measurable F) (f : B → C) (hf : Measurable f) :
    (μ.bind F).map f = μ.bind (fun a => (F a).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map _ hf) hF]
  rfl

theorem rowSemigroup_of_rowPathComposition (h : RowPathCompositionStatement) : RowSemigroupStatement := by
  intro m R hR g a b c x hab hbc
  refine ⟨edgeEndpoint_self R g a x,?_⟩
  by_cases e : b = c
  · subst c
    have hId : edgeEndpoint R g b b = Measure.dirac := funext (edgeEndpoint_self R g b)
    rw [hId, Measure.bind_dirac]
  have hlt : b < c := lt_of_le_of_ne hbc e
  let W := VectorBrownianSample m
  let X := Fin m → ℝ
  let lift := fun (y : X) (_ : Fin 1) => y
  have hLift : Measurable lift := Measurable.of_eval fun _ => measurable_id
  let η := edgeEndpoint R g b c
  let entry := fun w : W => edgeField R a x w b
  let ν := freshEdge R g a b x
  have hentry : Measurable entry :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hη : Measurable η :=
    (measurable_edgeEndpoint R hclock).comp
      (show Measurable (fun y : X => (g,b,c,y)) by fun_prop)
  have hLiftLaw (p : Level) (hp : p ≤ c) (y : X) :
      (freshEdge R g p c y).map (fun w (_ : Fin 1) => observedSegment R p c y w c) =
        (edgeEndpoint R g p c y).map lift := by
    have hField : Measurable (fun w : W => edgeField R p y w c) :=
      (measurable_edgeField_fixed R p c).comp (measurable_const.prodMk measurable_id)
    unfold edgeEndpoint
    rw [Measure.map_map hLift hField]
    have hg (w : W) : observedSegment R p c y w c = edgeField R p y w c := by
      simp [observedSegment,max_eq_right hp]
    simp_rw [hg]
    rfl
  have hpath := (h m R hR g a b c x hab hlt.le).2 1 (fun _ => c)
  change (freshEdge R g a c x).map (fun w (_ : Fin 1) => observedSegment R a c x w c) =
    ν.bind (fun u => (freshEdge R g b c (entry u)).map (fun v (_ : Fin 1) =>
      if c ≤ b then observedSegment R a b x u c else observedSegment R b c (entry u) v c)) at hpath
  simp_rw [ite_eq_right (not_le.mpr hlt), hLiftLaw a (hab.trans hlt.le), hLiftLaw b hlt.le] at hpath
  change (edgeEndpoint R g a c x).map lift =
    ν.bind (fun u => ((η ∘ entry) u).map lift) at hpath
  rw [← map_bind_eq ν (η ∘ entry) (hη.comp hentry) lift hLift] at hpath
  have hProj := congrArg (fun (P : Measure (Fin 1 → X)) => P.map (fun z => z 0)) hpath
  rw [Measure.map_map (measurable_pi_apply 0) hLift,
    Measure.map_map (measurable_pi_apply 0) hLift] at hProj
  have he : ν.bind (η ∘ entry) = (edgeEndpoint R g a b x).bind η := by
    change ν.bind (η ∘ entry) = (ν.map entry).bind η
    unfold Measure.bind
    rw [Measure.map_map hη hentry]
  rw [← he]
  simpa only [show (fun z : Fin 1 → X => z 0) ∘ lift = id from rfl,
    Measure.map_id] using hProj.symm

end SKUpper.Marked
