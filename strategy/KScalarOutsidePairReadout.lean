module
public import KConditionalEndRates
public import KSpinePairLocations
public import KBinaryOffEntrance
public import KScalarMaskCross

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat CompactTree

variable {X : Type}

theorem keepPair_false_of_ne (x y z : X) (hx : z≠x) (hy : z≠y) : keepPair x y z=false := by
  simp [keepPair,hx,hy]

theorem keepPair_first_true (x y : X) : keepPair x y x=true :=
  (keepPair_iff x y x).mpr (Finset.mem_insert_self ..)

theorem keepPair_second_true (x y : X) : keepPair x y y=true :=
  (keepPair_iff x y y).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem maskedScalarTree_eq_one_of_unselected (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (keep : X → Bool) (T : CompactTree X) (hK : ∀ z∈T.labels,keep z=false) (v : ℝ) :
    maskedScalarTree β μ a keep T v=1 := by
  rw [maskedScalarTree_congr_keep β μ a keep (fun _ => false) T hK,maskedScalarTree_empty]

theorem maskedScalarTree_binary_square (β : ℝ) (μ : Paper.ParisiMeasure)
    (a q : ClockLevel) (haq : a≤q) (o p : X) (keep : X → Bool)
    (ho : keep o=true) (hp : keep p=true) (v : ℝ) :
    maskedScalarTree β μ a keep (scalarPairTree o p q) v=conditionalMoment β μ gradientSquare a q v := by
  unfold maskedScalarTree
  rw [selectTreeMarks_congr keep (fun _ => true) _ _ ,selectTreeMarks_all,scalarTreeValue_pair β μ a q haq]
  intro z hz
  rw [scalarPairTree_labels] at hz
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
  rcases hz with rfl|rfl
  · exact ho
  · exact hp

theorem maskedChildSlope_binary_square (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a q : ClockLevel) (haq : a≤q) (o p x : X) (keep : X → Bool)
    (ho : keep o=true) (hp : keep p=true) (hx : keep x=true) (v : ℝ) :
    maskedChildSlope β hβ μ a keep x (scalarPairTree o p q) v=
      conditionalDerivative β μ gradientSquare a q v := by
  rw [maskedChildSlope,ite_eq_left hx]
  have h := (scalarTreePayoffJet β hβ μ a (selectTreeMarks keep (scalarPairTree o p q))).hasFirst v
  change HasDerivAt (maskedScalarTree β μ a keep (scalarPairTree o p q)) _ v at h
  rw [funext (maskedScalarTree_binary_square β μ a q haq o p keep ho hp)] at h
  exact h.unique (hasDerivAt_conditionalMoment β hβ μ gradientSquare a q haq v)

def signedContinuationSquare (β : ℝ) (μ : Paper.ParisiMeasure) (a q : ClockLevel) (v : ℝ) : ℝ :=
  conditionalDerivative β μ gradientSquare a q v+
    parisiCDF μ a*scalarMagnetization β μ a v*conditionalMoment β μ gradientSquare a q v

def signedContinuationMass (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel) (v : ℝ) : ℝ :=
  parisiCDF μ a*scalarMagnetization β μ a v

theorem scalarPairTree_choose_joint_mask (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s∈Set.Icc 0 1) (hμ : μ∈scalarFloor s) (a q : ClockLevel) (haq : a<q)
    (o p x : X) (keep : X → Bool) (ho : keep o=true) (hp : keep p=true) (hx : keep x=true) (v : ℝ) :
    (scalarPairTree o p q).choose (nativeScalarWeights μ s) x a
      (fun T => maskedScalarTree β μ a keep T v) = signedContinuationSquare β μ a q v := by
  have hT := scalarPairTree_order_before q o p
  rw [maskedTree_oneMark_all β hβ μ s hs hμ a keep _ ⟨hT.2 a haq,hT.1,trivial⟩,
    maskedChildSlope_binary_square β hβ μ a q haq.le o p x keep ho hp hx v,
    maskedScalarTree_binary_square β μ a q haq.le o p keep ho hp v]
  simp only [maskedLeafValue,hx,ite_true,signedContinuationSquare]

theorem scalarPairTree_choose_mass_mask (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s∈Set.Icc 0 1) (hμ : μ∈scalarFloor s) (a q : ClockLevel) (haq : a<q)
    (o p x : X) (keep : X → Bool) (ho : keep o=false) (hp : keep p=false) (hx : keep x=true) (v : ℝ) :
    (scalarPairTree o p q).choose (nativeScalarWeights μ s) x a
      (fun T => maskedScalarTree β μ a keep T v) = signedContinuationMass β μ a v := by
  let T := scalarPairTree o p q
  have hT := scalarPairTree_order_before q o p
  have hK : ∀ z∈T.labels,keep z=false := by
    intro z hz
    rw [scalarPairTree_labels] at hz
    simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
    rcases hz with rfl|rfl <;> assumption
  have hF : maskedScalarTree β μ a keep T=fun _ => 1 :=
    funext (maskedScalarTree_eq_one_of_unselected β μ a keep T hK)
  have hD := (scalarTreePayoffJet β hβ μ a (selectTreeMarks keep T)).hasFirst v
  change HasDerivAt (maskedScalarTree β μ a keep T) _ v at hD
  rw [hF] at hD
  have hd := hD.unique (hasDerivAt_const v (1:ℝ))
  rw [maskedTree_oneMark_all β hβ μ s hs hμ a keep _ ⟨hT.2 a haq,hT.1,trivial⟩,maskedChildSlope,hF]
  simpa only [T,maskedLeafValue,hx,ite_true,mul_one,zero_add,signedContinuationMass] using
    congrArg (fun r : ℝ => r+parisiCDF μ a*scalarMagnetization β μ a v) hd

theorem signedContinuationSquare_hasDerivAt (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (v : ℝ) {q : ℝ} (hq : q∈Set.Ioo (a:ℝ) 1) :
    HasDerivAt (fun r => signedContinuationSquare β μ a (kernelLevel r) v)
      (squareFieldEndRate β μ a (kernelLevel q) v+
        signedContinuationMass β μ a v*squareEndRate β μ a (kernelLevel q) v) q := by
  exact (hasDerivAt_conditionalDerivative_square_end β hβ μ a v hq).add
    ((hasDerivAt_conditionalMoment_square_end β hβ μ a v hq).const_mul (signedContinuationMass β μ a v))

end
end SKSharp.Scalar
