module
public import LowerMarkMarginal
public import MovingReadout

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerFork
noncomputable section
open SKSharp.Path

def retainedRegion {β : ℝ} (D : Trial) (J : Core β) {ι : ℕ} (l : Fin ι → ℝ)
    (L r η : ℝ) : Set ℝ :=
  ⋃ i ∈ retainedSet D J l L r η, Ioc (l i) (l i+L)

theorem retainedRegion_measurable {β : ℝ} (D : Trial) (J : Core β)
    {ι : ℕ} (l : Fin ι → ℝ) (L r η : ℝ) :
    MeasurableSet (retainedRegion D J l L r η) := by
  simp only [retainedRegion]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioc

theorem retainedRegion_witness {β : ℝ} {D : Trial} {J : Core β} {ι : ℕ} {l : Fin ι → ℝ}
    {L r η x : ℝ} (hx : x ∈ retainedRegion D J l L r η) :
    ∃ i ∈ retainedSet D J l L r η, x ∈ Icc (l i) (l i+L) := by
  simp only [retainedRegion,mem_iUnion] at hx
  obtain ⟨i,hi,hx⟩ := hx
  exact ⟨i,hi,Ioc_subset_Icc_self hx⟩

theorem retainedRegion_buffer {β : ℝ} {D : Trial} {J : Core β}
    {ι : ℕ} {l : Fin ι → ℝ} {L r η : ℝ} :
    retainedRegion D J l L r η ⊆ Icc (J.a+2*η) (J.c-2*η) := by
  classical
  intro x hx
  obtain ⟨i,hi,hx⟩ := retainedRegion_witness hx
  exact (Finset.mem_filter.mp hi).2.1 hx

theorem retainedRegion_unit {β : ℝ} {D : Trial} {J : Core β}
    {ι : ℕ} {l : Fin ι → ℝ} {L r η : ℝ} (hη : 0 ≤ η) :
    retainedRegion D J l L r η ⊆ Icc (0:ℝ) 1 :=
  retainedRegion_buffer.trans (Icc_subset_Icc
    (by linarith only [J.start,hη]) (by linarith only [J.interior,J.top.2,hη]))

theorem retainedMeasure_finite {β : ℝ} {D : Trial} {J : Core β}
    {ι : ℕ} {l : Fin ι → ℝ} {L r η : ℝ} (hη : 0 ≤ η) {S : Set ℝ}
    (hS : S ⊆ retainedRegion D J l L r η) : IsFiniteMeasure (volume.restrict S) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (hS.trans (retainedRegion_unit hη))).trans_lt measure_Icc_lt_top

theorem retainedMeasure_mass {β : ℝ} {D : Trial} {J : Core β}
    {ι : ℕ} {l : Fin ι → ℝ} {L r η : ℝ} {χ : Measure ℝ}
    (hη : 0 ≤ η) (hχ : χ ≤ volume) (hS : ∀ᵐ x ∂χ, x ∈ retainedRegion D J l L r η) :
    χ.real univ ≤ 1 := by
  have h : ∀ᵐ x ∂χ, x ∈ Icc (0:ℝ) 1 := hS.mono fun _ hx => retainedRegion_unit hη hx
  have hf : χ univ ≤ 1 := calc
    _ = (χ.restrict (Icc (0:ℝ) 1)) univ := congrArg (fun ν : Measure ℝ => ν univ)
      (Measure.restrict_eq_self_of_ae_mem h).symm
    _ = χ (Icc (0:ℝ) 1) := Measure.restrict_apply_univ _
    _ ≤ volume (Icc (0:ℝ) 1) := hχ _
    _ = _ := by rw [Real.volume_Icc,sub_zero,ENNReal.ofReal_one]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hf).trans_eq ENNReal.toReal_one

def compactLeft {β : ℝ} (J : Core β) (η : ℝ) : Level := level (J.a+η)
def compactRight {β : ℝ} (J : Core β) (η : ℝ) : Level := level (J.c-η)

theorem compact_endpoints {β η : ℝ} {J : Core β} (hη : 0 < η)
    (hbuf : 2*η ≤ J.c-J.a) :
    (compactLeft J η:ℝ) = J.a+η ∧ (compactRight J η:ℝ) = J.c-η ∧
    compactLeft J η ≤ compactRight J η := by
  have h := J.interior.trans J.top.2
  have hL : J.a+η ∈ Icc (0:ℝ) 1 := ⟨by linarith only [J.start,hη],
    by linarith only [hbuf,hη,h]⟩
  have hR : J.c-η ∈ Icc (0:ℝ) 1 := ⟨by linarith only [J.start,hbuf,hη],
    by linarith only [hη,h]⟩
  exact ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one hL),
    congrArg Subtype.val (projIcc_of_mem zero_le_one hR),
    level_mono (by linarith only [hbuf])⟩

theorem translatedMark_support {β : ℝ} {D : Trial} {J : Core β}
    {ι : ℕ} {l : Fin ι → ℝ} {L r η x u W : ℝ} (hη : 0 < η)
    (hx : x ∈ retainedRegion D J l L r η) (hu : 0 ≤ u) (hW : 0 < W)
    (hw : u+2*W ≤ η) :
    x+u ∈ Ioc (J.a+η) (J.c-η) := by
  have hbuf := retainedRegion_buffer hx
  exact ⟨by linarith only [hbuf.1,hη,hu],
    by linarith only [hbuf.2,hη,hw,hW]⟩

theorem retainedTranslated_admissible {β : ℝ} {D : Trial} {J : Core β}
    {ι : ℕ} {l : Fin ι → ℝ} {L r η u W : ℝ} {χ : Measure ℝ}
    (hη : 0 < η) (hW : 0 < W) (hu : 0 ≤ u) (hw : u+2*W ≤ η)
    (hd : u+2*W ≤ 4096*(W^2/r))
    (hS : ∀ᵐ x ∂χ, x ∈ retainedRegion D J l L r η) :
    ∀ᵐ z ∂χ, ∃ (i : Fin ι) (x : ℝ), i ∈ retainedSet D J l L r η ∧
      x ∈ Icc (l i) (l i+L) ∧ |(translatedMark u z:ℝ)-x|+2*W ≤ η ∧
      |(translatedMark u z:ℝ)-x|+2*W ≤ 4096*(W^2/r) := by
  filter_upwards [hS] with z hz
  obtain ⟨i,hi,hz'⟩ := retainedRegion_witness hz
  have ht := translatedMark_support hη hz hu hW hw
  have ht' : z+u ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [ht.1,J.start,hη],
      by linarith only [ht.2,J.interior,J.top.2,hη]⟩
  refine ⟨i,z,hi,hz',?_⟩
  rw [translatedMark_val ht',add_sub_cancel_left,abs_of_nonneg hu]
  exact ⟨hw,hd⟩

theorem translatedMark_eligible {b : Budget} {u v x : ℝ} {p : Level}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ b.h) (hv' : v ≤ b.h)
    (hx : x+u ∈ Icc (0:ℝ) 1) :
    Moving.eligible b (translatedMark u x) p (translatedMark v x) := by
  apply Or.inr
  rw [translatedMark_val hx]
  exact ⟨level_mono (by linarith only [hu',hv]),
    level_mono (by linarith only [hv',hu])⟩

end
end SKSharp.LowerFork
