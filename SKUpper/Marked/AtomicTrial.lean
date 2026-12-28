module
public import SKUpper.Marked.AtomicRow

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Marked
open QuantitativePaper

def rootAtomTrial (D : Trial) : Trial :=
  { D with profile := ⟨Paper.diracOverlap 0 (by norm_num),
    dirac_zero_mem_scalarFloor D.s (D.floorRange.2.trans (by norm_num))⟩ }

@[simp] theorem rootAtomTrial_profile (D : Trial) :
    ((rootAtomTrial D).profile.val : Measure Level) = Measure.dirac 0 := rfl

theorem rootAtomTrial_anchors (D : Trial) : clockAnchors (rootAtomTrial D) = {0,1} := by
  let A := rootAtomTrial D
  have hle : freeMeasure A ≤ Measure.dirac 0 := by
    rw [← rootAtomTrial_profile D, ← QuantitativeFollowup.root_add_parisiFreeMeasure (rootAtomTrial D).profile.val
      (rootAtomTrial D).s ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ (rootAtomTrial D).profile.property]
    intro S
    rw [Measure.add_apply]
    exact le_add_self
  have hh : (Measure.dirac (0 : Level)).support ⊆ {0} :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  unfold clockAnchors
  apply union_eq_right.mpr
  rintro _ ⟨z,hz,rfl⟩
  have e : z = 0 := hh (Measure.support_mono hle hz)
  simp [e]

theorem rootAtomTrial_mean (D : Trial) (q : Level) : extendedMean (rootAtomTrial D) q = q := by
  rcases eq_or_lt_of_le q.2.1 with h0 | h0
  · have hq : q = 0 := Subtype.ext h0.symm
    simp [hq, extendedMean_zero]
  rcases q.2.2.lt_or_eq with h1 | h1
  · have hlo : ({0,1} : Set ℝ) ∩ Iic (q:ℝ) = {0} := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Iic]
      constructor
      · rintro ⟨rfl | rfl,h⟩
        · rfl
        · linarith
      · rintro rfl
        exact ⟨Or.inl rfl,h0.le⟩
    have hhi : ({0,1} : Set ℝ) ∩ Ici (q:ℝ) = {1} := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ici]
      constructor
      · rintro ⟨rfl | rfl,h⟩
        · linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl,h1.le⟩
    simp [extendedMean, rootAtomTrial_anchors, hlo, hhi, anchorMean, h0.ne', h1.ne]
  · have hq : q = 1 := Subtype.ext h1
    simp [hq, extendedMean_one]

theorem rootAtomTrial_admissible (D : Trial) (ζ : SourceParameters) :
    AdmissibleRow (twoProbeRow (rootAtomTrial D) ζ) := by
  have e : extendedMean (rootAtomTrial D) = fun q : Level => (q : ℝ) := funext (rootAtomTrial_mean D)
  exact twoProbeRow_admissible _ ζ (by rw [e]; exact fun _ _ h => h)
    (by rw [e]; exact LipschitzWith.subtype_val _)

theorem rootAtomTrial_edges (D : Trial) (ζ : SourceParameters) :
    ∀ g l r x, l ≤ r → IsProbabilityMeasure (freshEdge (twoProbeRow (rootAtomTrial D) ζ) g l r x) :=
  freshEdge_rootAtom _ (rootAtomTrial_admissible D ζ) (rootAtomTrial_profile D)

end SKUpper.Marked
