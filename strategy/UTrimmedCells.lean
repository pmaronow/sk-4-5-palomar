module
public import UPairBins
public import UWindowLocal

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def closedBand (D : Trial) (top A v : ℝ) : Set Level :=
  (fun q : Level => cdf D q) ⁻¹' Icc v (2*v) ∩ {q : Level | (q:ℝ)+A^(-(13/25:ℝ)) ≤ top}

theorem closedBand_closed {D : Trial} {top A v : ℝ} (h : Continuous (fun q : Level => cdf D q)) :
    IsClosed (closedBand D top A v) :=
  (isClosed_Icc.preimage h).inter (isClosed_le (continuous_subtype_val.add continuous_const) continuous_const)

def cellLaw (ν : Measure Level) (W : ℝ) (i : ℕ) : Measure Level :=
  ν.restrict ((Subtype.val : Level → ℝ) ⁻¹' Sides.bin W i)

def cellCore (ν : Measure Level) (W m : ℝ) (i : ℕ) : Set Level :=
  if 2*m < (cellLaw ν W i).real univ then
    ((Subtype.val : Level → ℝ) ⁻¹' Sides.bin W i) ∩ trimmedCore (cellLaw ν W i) m
  else ∅

def trimmedCarrier (ν : Measure Level) (W m : ℝ) := ⋃ i : ℕ, cellCore ν W m i

def trimmedMeasure (ν : Measure Level) (W m : ℝ) := ν.restrict (trimmedCarrier ν W m)

theorem trimmedCarrier_measurable (ν : Measure Level) (W m : ℝ) :
    MeasurableSet (trimmedCarrier ν W m) := by
  apply MeasurableSet.iUnion
  intro i
  unfold cellCore
  split_ifs
  · exact (measurable_subtype_coe measurableSet_Ico).inter measurableSet_Icc
  · exact MeasurableSet.empty

theorem mem_trimmedCarrier_iff {ν : Measure Level} {W m : ℝ} (hW : 0 < W) {q : Level} :
    q ∈ trimmedCarrier ν W m ↔
      2*m < (cellLaw ν W (cellIndex W q)).real univ ∧
      q ∈ trimmedCore (cellLaw ν W (cellIndex W q)) m := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    by_cases hM : 2*m < (cellLaw ν W i).real univ
    · have hi' : (q:ℝ) ∈ Sides.bin W i ∧ q ∈ trimmedCore (cellLaw ν W i) m := by
        simpa only [cellCore,ite_eq_left hM,mem_inter_iff,mem_preimage] using hi
      rw [cellIndex_of_mem_bin hW hi'.1]
      exact ⟨hM,hi'.2⟩
    · simp only [cellCore,ite_eq_right hM,mem_empty_iff_false] at hi
  · intro h
    refine mem_iUnion.mpr ⟨cellIndex W q,?_⟩
    rw [cellCore,ite_eq_left h.1]
    exact ⟨mem_cellIndex_bin hW q.prop.1,h.2⟩

theorem trimmedMeasure_kept (ν : Measure Level) (W m : ℝ) :
    ∀ᵐ z ∂trimmedMeasure ν W m, z ∈ trimmedCarrier ν W m :=
  ae_restrict_mem (trimmedCarrier_measurable ν W m)

theorem cellLaw_le (ν : Measure Level) (W : ℝ) (i : ℕ) : cellLaw ν W i ≤ ν :=
  Measure.restrict_le_self

set_option maxHeartbeats 900000 in
theorem cellLaw_admissible {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
    {W m top A v : ℝ} (_hW : 0 < W) (hm : 0 < m)
    (hCDF : Continuous (fun q : Level => cdf D q))
    (hν : ∀ᵐ q ∂ν, q ∈ closedBand D top A v)
    (i : ℕ) (hM : 2*m < (cellLaw ν W i).real univ) :
    ∃ a b : Level, (∀ᵐ z ∂cellLaw ν W i, z ∈ Icc a b) ∧
      (b:ℝ)-a ≤ W ∧ BandCell D top A v a b := by
  let ζ := cellLaw ν W i
  have hζ : ζ ≠ 0 := by
    intro h
    change 2*m < ζ.real univ at hM
    have hM₀ : ζ.real univ = 0 := by simp [h,measureReal_def]
    rw [hM₀] at hM
    linarith only [hM,hm]
  have hC : IsCompact ζ.support :=
    isCompact_univ.of_isClosed_subset ζ.isClosed_support (subset_univ _)
  have hNe := Measure.nonempty_support hζ
  let a := sInf ζ.support
  let b := sSup ζ.support
  have ha := hC.isLeast_sInf hNe
  have hb := hC.isGreatest_sSup hNe
  have ha' : ∀ᵐ z ∂ζ, z ∈ Icc a b :=
    (show ∀ᵐ z ∂ζ, z ∈ ζ.support from Measure.support_mem_ae).mono fun _ hz => ⟨ha.2 hz,hb.2 hz⟩
  have hCovered : ζ.support ⊆ closedBand D top A v :=
    Measure.support_subset_of_isClosed (closedBand_closed hCDF) (hν.filter_mono (ae_mono (cellLaw_le ν W i)))
  have hBandA := hCovered ha.1
  have hBandB := hCovered hb.1
  let I := (Subtype.val : Level → ℝ) ⁻¹' Icc ((i:ℝ)*W) ((i+1:ℝ)*W)
  have hI : IsClosed I := isClosed_Icc.preimage continuous_subtype_val
  have hCov : ∀ᵐ z ∂ζ, z ∈ I :=
    (ae_restrict_mem (μ:=ν) (measurable_subtype_coe measurableSet_Ico)).mono
      (fun _ hz => Ico_subset_Icc_self hz)
  have hBound := Measure.support_subset_of_isClosed hI hCov
  have ha₀ : (i:ℝ)*W ≤ a := (hBound ha.1).1
  have hb₀ : (b:ℝ) ≤ ((i:ℝ)+1)*W := (hBound hb.1).2
  exact ⟨a,b,ha',by linarith only [ha₀,hb₀],⟨hBandA.1.1,hBandB.1.2,hBandB.2⟩⟩

end
end SKSharp.UpperFlank
