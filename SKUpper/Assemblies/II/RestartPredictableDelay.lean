module
public import SKUpper.Definitions.Profile
public import Mathlib.Probability.Process.Predictable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SKUpper

private theorem level_measurable_predictable_fst {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) : Measurable[F.predictable] (Prod.fst : Level × Ω → Level) := by
  apply measurable_of_Ioi
  intro s
  rw [show (Prod.fst : Level × Ω → Level) ⁻¹' Ioi s = Ioi s ×ˢ (Set.univ : Set Ω) by
    ext z
    simp]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

theorem stronglyPredictable_of_progressive_level_delay {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) (V : Level → Ω → ℝ) (hV : IsStronglyProgressive F V)
    (d : Level → Level) (hd : Measurable d) (hd0 : d ⊥ = ⊥)
    (hlt : ∀ t : Level, ⊥ < t → d t < t) :
    IsStronglyPredictable F (fun t x => V (d t) x) := by
  let : MeasurableSpace (Level × Ω) := F.predictable
  refine Measurable.stronglyMeasurable ?_
  intro B hB
  have hbot : MeasurableSet[F.predictable] ({⊥} ×ˢ (V ⊥ ⁻¹' B)) :=
    measurableSet_predictable_singleton_bot_prod ((hV.stronglyAdapted ⊥).measurable hB)
  have hslice (s : Level) :
      MeasurableSet[F.predictable] {z : Level × Ω | s < z.1 ∧ d z.1 ≤ s ∧ V (d z.1) z.2 ∈ B} := by
    let D : Set (Level × Ω) := Ioi s ×ˢ Set.univ
    have hD : MeasurableSet[F.predictable] D :=
      measurableSet_predictable_Ioi_prod MeasurableSet.univ
    have htime : Measurable (fun z : D => d z.1.1) :=
      hd.comp ((level_measurable_predictable_fst F).comp measurable_subtype_coe)
    have hsnd : @Measurable D Ω _ (F s) (fun z => z.1.2) := by
      intro A hA
      have he : (fun z : D => z.1.2) ⁻¹' A = Subtype.val ⁻¹' (Ioi s ×ˢ A) := by
        ext z
        exact (and_iff_right z.2.1).symm
      rw [he]
      exact measurable_subtype_coe (measurableSet_predictable_Ioi_prod hA)
    let e (z : D) : Iic s := ⟨min (d z.1.1) s, min_le_right _ _⟩
    have he : Measurable e := (htime.min measurable_const).subtype_mk
    have hpair : @Measurable D (Iic s × Ω) _ (Subtype.instMeasurableSpace.prod (F s))
        (fun z => (e z, z.1.2)) := he.prodMk hsnd
    have hmeas := (hV s).measurable.comp hpair
    let T : Set D := (fun z : D => d z.1.1) ⁻¹' Iic s ∩ (fun z : D => V (e z).val z.1.2) ⁻¹' B
    have hT : MeasurableSet T := (htime measurableSet_Iic).inter (hmeas hB)
    have hEq : {z : Level × Ω | s < z.1 ∧ d z.1 ≤ s ∧ V (d z.1) z.2 ∈ B} =
        Subtype.val '' T := by
      ext z
      constructor
      · rintro ⟨hs, hds, hVz⟩
        exact ⟨⟨z, hs, trivial⟩, ⟨hds, by simpa [e, min_eq_left hds] using hVz⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hVy⟩, rfl⟩
        refine ⟨y.2.1, hy, ?_⟩
        change d y.val.1 ≤ s at hy
        change V (min (d y.val.1) s) y.val.2 ∈ B at hVy
        rw [min_eq_left hy] at hVy
        exact hVy
    rw [hEq]
    exact (MeasurableEmbedding.subtype_coe hD).measurableSet_image.2 hT
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense Level
  have hEq : (fun z : Level × Ω => V (d z.1) z.2) ⁻¹' B =
      ({⊥} ×ˢ (V ⊥ ⁻¹' B)) ∪
        ⋃ s ∈ S, {z : Level × Ω | s < z.1 ∧ d z.1 ≤ s ∧ V (d z.1) z.2 ∈ B} := by
    ext z
    constructor
    · intro hz
      by_cases h0 : z.1 = ⊥
      · exact Or.inl ⟨h0, by simpa [h0, hd0] using hz⟩
      · have hltz := hlt z.1 (bot_lt_iff_ne_bot.mpr h0)
        obtain ⟨s, hs, hSs⟩ := hSd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hltz)
        exact Or.inr (mem_iUnion₂.mpr ⟨s, hSs, hs.2, hs.1.le, hz⟩)
    · rintro (⟨h0, hB0⟩ | hz)
      · simpa [show z.1 = ⊥ from h0, hd0] using hB0
      · obtain ⟨s, _, _, _, hBz⟩ := mem_iUnion₂.mp hz
        exact hBz
  change MeasurableSet[F.predictable] ((fun z : Level × Ω => V (d z.1) z.2) ⁻¹' B)
  rw [hEq]
  exact hbot.union (MeasurableSet.biUnion hS (fun s _ => hslice s))

end SKUpper
