module
public import WeakClock
public import ShortThermalPrefixLater
public import ShortThermalRetainedExact

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

theorem prefixWeighted_run_split (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (νnoAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {M : ℝ} (hM : 0 ≤ M)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ M) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let A := prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression)
    (observedFour p).run w p [4,5] A =
      (observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A) + thermalLaterWeighted D p H := by
  intro w A
  let K := H ∘ standardSKMarkedCompression
  let F := clippedPrefixCharge D h ht p K
  let B := retainedSplitTest p 4 5 F
  let C := laterSplitTest p 4 5 (fun _ => 1) F
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hK : Measurable K := (hH.mono (vectorSpinPast_le _ _) le_rfl).comp measurable_standardSKMarkedCompression
  have hKb : ∀ᵐ z ∂trialNativeLaw D ht, ‖K z‖ ≤ M := by
    have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
      ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
    exact hMP.quasiMeasurePreserving.ae hHb
  have hA := clippedPrefixCharge_admissible D h ht p K hK hM hKb
  have hCharge (T : CompactForest FourNames) (hT : (CompactTree.fork p T).forward p) :
      A (.fork p T) = F (.fork p T) :=
    (clippedPrefixCharge_eq_forward D h ht p K T hT).symm
  have hSum : (observedFour p).run w p [4,5] A = (observedFour p).run w p [4,5] (fun U => B U+C U) := by
    apply Sites.interior_congr
    intro P hP _
    rw [hCharge P hP]
    let T := CompactTree.fork p P
    have hlev := forward_sharedLevel_le T p hP 4 5
    by_cases hsh : T.shareLeaf 4 5
    · change F T = B T+C T
      simp [F,B,C,retainedSplitTest,laterSplitTest,clippedPrefixCharge,hsh]
    · change F T = B T+C T
      rcases hlev.eq_or_lt with hh | hh
      · simp [B,C,retainedSplitTest,laterSplitTest,hsh,hh]
      · simp [B,C,retainedSplitTest,laterSplitTest,hsh,hh,hh.ne']
  have hB : (observedFour p).run w p [4,5] B = (observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A) := by
    apply Sites.interior_congr
    intro P hP _
    unfold B retainedSplitTest
    rw [hCharge P hP]
  rw [hSum,admissible_run_add (retainedGate_admissible hA p 4 5) (laterGate_admissible hA p 4 5),hB]
  exact congrArg ((observedFour p).run w p [4,5] (retainedSplitTest p 4 5 A) + ·)
    (run_current_later_weighted D h ht νnoAtom hp hH hM hHb)

theorem prefixWeighted_run_exact (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (νnoAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    (observedFour p).run (.ofFree D.s (freeMeasure D)) p [4,5]
      (prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression)) =
        2*retainedLocalPrice D p H+thermalLaterWeighted D p H := by
  rw [prefixWeighted_run_split D h ht νnoAtom hp hH hC hHb,
    run_current_retained_exact D h hN ht νnoAtom hp (hH.mono (vectorSpinPast_le _ _) le_rfl) hC hHb]

end
end SKSharp.Thermal
