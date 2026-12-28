module
public import SKUpper.Statements.I.ObservedPastIdentificationParts

@[expose] public section
noncomputable section

open MeasureTheory

namespace SKUpper

private theorem comap_le_comap_sup_null
    {α β : Type*} {mα : MeasurableSpace α} (mβ : MeasurableSpace β)
    (μ : @Measure α mα) (f g : α → β) (hfg : f =ᵐ[μ] g) :
    MeasurableSpace.comap f mβ ≤
      MeasurableSpace.comap g mβ ⊔
        MeasurableSpace.generateFrom {s : Set α | μ s = 0} := by
  have hbad : μ {x | f x ≠ g x} = 0 := MeasureTheory.ae_iff.mp hfg
  rw [MeasurableSpace.comap_eq_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro t ⟨s, hs, rfl⟩
  let bad : Set α := {x | f x ≠ g x}
  have hbadZero : μ bad = 0 := hbad
  have hbadMeas : MeasurableSet[MeasurableSpace.generateFrom {s : Set α | μ s = 0}] bad :=
    MeasurableSpace.measurableSet_generateFrom hbadZero
  have hset : f ⁻¹' s = (g ⁻¹' s ∩ badᶜ) ∪ (f ⁻¹' s ∩ bad) := by
    ext x
    by_cases hx : x ∈ bad
    · simp [hx]
    · have hEq : f x = g x := by simpa [bad] using hx
      simp [hx, hEq]
  have hG : MeasurableSet[MeasurableSpace.comap g mβ] (g ⁻¹' s) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨s, hs, rfl⟩
  have hG' : MeasurableSet[MeasurableSpace.comap g mβ ⊔
      MeasurableSpace.generateFrom {s : Set α | μ s = 0}] (g ⁻¹' s) :=
    by
      change MeasurableSpace.GenerateMeasurable
        {t | MeasurableSet[MeasurableSpace.comap g mβ] t ∨
          MeasurableSet[MeasurableSpace.generateFrom {s : Set α | μ s = 0}] t}
        (g ⁻¹' s)
      exact .basic _ (Or.inl hG)
  have hbadSup : MeasurableSet[MeasurableSpace.comap g mβ ⊔
      MeasurableSpace.generateFrom {s : Set α | μ s = 0}] bad :=
    by
      change MeasurableSpace.GenerateMeasurable
        {t | MeasurableSet[MeasurableSpace.comap g mβ] t ∨
          MeasurableSet[MeasurableSpace.generateFrom {s : Set α | μ s = 0}] t}
        bad
      exact .basic _ (Or.inr hbadMeas)
  have hleft : MeasurableSet[MeasurableSpace.comap g mβ ⊔
      MeasurableSpace.generateFrom {s : Set α | μ s = 0}] (g ⁻¹' s ∩ badᶜ) :=
    hG'.inter hbadSup.compl
  have hrightNull : μ (f ⁻¹' s ∩ bad) = 0 :=
    measure_mono_null Set.inter_subset_right hbadZero
  have hrightNullMeas : MeasurableSet[MeasurableSpace.generateFrom {s : Set α | μ s = 0}]
      (f ⁻¹' s ∩ bad) :=
    MeasurableSpace.measurableSet_generateFrom (by simpa using hrightNull)
  have hright : MeasurableSet[MeasurableSpace.comap g mβ ⊔
      MeasurableSpace.generateFrom {s : Set α | μ s = 0}] (f ⁻¹' s ∩ bad) :=
    by
      change MeasurableSpace.GenerateMeasurable
        {t | MeasurableSet[MeasurableSpace.comap g mβ] t ∨
          MeasurableSet[MeasurableSpace.generateFrom {s : Set α | μ s = 0}] t}
        (f ⁻¹' s ∩ bad)
      exact .basic _ (Or.inr hrightNullMeas)
  rw [hset]
  exact hleft.union hright

private theorem observedPastOf_le_completed
    (D : Trial) (X Y : Level → Sample D → QuantitativePaper.Field D.N)
    (hX : ∀ q : Level, ∀ᵐ z ∂physicalLaw D,
      X q z = Y q z) (q : Level) :
    observedPastOf D X q ≤ completedObservedPast D (observedPastOf D Y) q := by
  unfold observedPastOf completedObservedPast
  let nulls : MeasurableSpace (Sample D) :=
    MeasurableSpace.generateFrom {E : Set (Sample D) | physicalLaw D E = 0}
  change
    (MeasurableSpace.comap (fun z : Sample D => z.1.1) inferInstance ⊔
      ⨆ r : {r : Level // r ≤ q}, MeasurableSpace.comap (X r.val) inferInstance) ≤
      (MeasurableSpace.comap (fun z : Sample D => z.1.1) inferInstance ⊔
        ⨆ r : {r : Level // r ≤ q},
          MeasurableSpace.comap (Y r.val) inferInstance) ⊔ nulls
  refine sup_le ?_ ?_
  · exact le_trans le_sup_left le_sup_left
  · apply iSup_le
    intro r
    have hstate : X r.val =ᵐ[physicalLaw D] Y r.val := hX r.val
    have hcomap := comap_le_comap_sup_null
      (inferInstance : MeasurableSpace (QuantitativePaper.Field D.N))
      (physicalLaw D) (X r.val) (Y r.val) hstate
    refine le_trans hcomap ?_
    apply sup_le
    · exact (le_sup_of_le_right
        (le_iSup (fun r : {r : Level // r ≤ q} =>
          MeasurableSpace.comap (Y r.val) inferInstance) r)).trans le_sup_left
    · exact le_sup_right

private theorem observedPastOf_completed_eq
    (D : Trial) (X : Level → Sample D → QuantitativePaper.Field D.N)
    (hX : ∀ q : Level, ∀ᵐ z ∂physicalLaw D,
      X q z = canonicalObservedState D q z) (q : Level) :
    completedObservedPast D (observedPastOf D X) q =
      completedObservedPast D (observedPast D) q := by
  let nulls : MeasurableSpace (Sample D) :=
    MeasurableSpace.generateFrom {E : Set (Sample D) | physicalLaw D E = 0}
  have h₁ := observedPastOf_le_completed D X
    (fun r z => canonicalObservedState D r z) hX q
  have h₂ := observedPastOf_le_completed D
    (fun r z => canonicalObservedState D r z) X
    (by
      intro r
      filter_upwards [hX r] with z hz
      exact hz.symm) q
  change observedPastOf D X q ⊔ nulls = observedPast D q ⊔ nulls
  exact le_antisymm
    (sup_le h₁ (le_sup_right))
    (sup_le h₂ (le_sup_right))

public theorem observedPastIdentificationUsualPastTransfer_of_deps :
    ObservedPastIdentificationUsualPastTransferStatement := by
  intro D X hX q
  have hstate : ∀ r : Level, ∀ᵐ z ∂physicalLaw D,
      X r z = canonicalObservedState D r z := by
    intro r
    filter_upwards [hX] with z hz
    exact hz r
  have hcompleted : ∀ r : Level,
      completedObservedPast D (observedPastOf D X) r =
        completedObservedPast D (observedPast D) r := by
    intro r
    exact observedPastOf_completed_eq D X hstate r
  constructor
  · exact hcompleted q
  · unfold augmentedPast
    split_ifs with hq
    · exact hcompleted q
    · apply iInf_congr
      intro r
      exact hcompleted r.val

end SKUpper
