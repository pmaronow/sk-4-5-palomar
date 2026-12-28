module
public import ShortThermalRetainedArithmetic

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {I : Type*} [MeasurableSpace I]
variable (ν : Measure I) [IsFiniteMeasure ν]

theorem sum_section {n : ℕ} (F : Fin n → Option I → ℝ) (hF : ∀ i, SectionBounded (F i)) :
    SectionBounded (fun U => ∑ i, F i U) := by
  induction n with
  | zero => exact ⟨by simp only [Fin.sum_univ_zero]; exact measurable_const,0,by simp⟩
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hF 0).add (ih (fun i => F i.succ) (fun i => hF i.succ))

theorem signedArm_sum_section {n : ℕ} (F : Fin n → Option I → ℝ) (hF : ∀ i, SectionBounded (F i)) :
    signedArm ν (fun U => ∑ i, F i U) = ∑ i, signedArm ν (F i) := by
  induction n with
  | zero => simp_rw [Fin.sum_univ_zero,signedArm_zero ν]
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    rw [signedArm_add_section ν (hF 0) (sum_section (fun i : Fin n => F i.succ) (fun i => hF i.succ)),
      ih (fun i => F i.succ) (fun i => hF i.succ)]

theorem retainedPairSum_split (a : ℝ) (C₂ : Option I → Option I → ℝ) (C₁ L : Option I → ℝ)
    (C₀ : ℝ) (T : Option I → Option I → ℝ) (hC₂ : TwoSectionsBounded C₂) (hC₁ : SectionBounded C₁)
    (hL : SectionBounded L) (hT : TwoSectionsBounded T) :
    retainedPairSum ν a C₂ C₁ L C₀ T =
      (∑ i : Fin 4, ∑ j : Fin 4, doubleSignedArm ν (fun U V => retainedPairTable C₂ C₁ L C₀ T U V i j)) -
        6*a*(∑ i : Fin 4, signedArm ν (fun U => retainedExtraTable C₁ L C₀ U i)) := by
  unfold retainedPairSum
  have hP (i j : Fin 4) := retainedPairTable_sec C₂ C₁ L C₀ T hC₂ hC₁ hL hT i j
  have hE (i : Fin 4) := retainedExtraTable_sec C₁ L C₀ hC₁ hL i
  have h (i : Fin 4) :
      signedArm ν (fun U => (∑ j : Fin 4, signedArm ν (fun V => retainedPairTable C₂ C₁ L C₀ T U V i j)) -
          3*a*retainedExtraTable C₁ L C₀ U i) =
        (∑ j : Fin 4, doubleSignedArm ν (fun U V => retainedPairTable C₂ C₁ L C₀ T U V i j)) -
          3*a*signedArm ν (fun U => retainedExtraTable C₁ L C₀ U i) := by
    let F (j : Fin 4) (U : Option I) := signedArm ν (fun V => retainedPairTable C₂ C₁ L C₀ T U V i j)
    have hF (j : Fin 4) : SectionBounded (F j) := (hP i j).signedSection ν
    rw [signedArm_sub_section ν (sum_section F hF) ((hE i).const_mul (3*a)),signedArm_sum_section ν F hF,
      signedArm_const_mul]
    rfl
  simp_rw [h,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem retainedPairSum_half (a : ℝ) (C₂ : Option I → Option I → ℝ) (C₁ L : Option I → ℝ)
    (C₀ : ℝ) (T : Option I → Option I → ℝ) (hC₂ : TwoSectionsBounded C₂) (hC₁ : SectionBounded C₁)
    (hL : SectionBounded L) (hT : TwoSectionsBounded T) :
    retainedPairSum ν a C₂ C₁ L C₀ T = 2*(
      doubleSignedArm ν (fun U V => C₂ U V*L U) + doubleSignedArm ν (fun U V => C₁ U*(L U+T U V)) +
      doubleSignedArm ν (fun U V => C₁ U*(L U-L V)) + doubleSignedArm ν (fun U V => -C₁ U*L V) +
      doubleSignedArm ν (fun U V => -C₀*(L U+T U V)) -
      3*a*(signedArm ν (fun U => C₁ U*L U)+signedArm ν (fun U => -C₀*L U))) := by
  rw [retainedPairSum_split ν a C₂ C₁ L C₀ T hC₂ hC₁ hL hT]
  simp only [finiteFourSum,retainedPairTable,retainedExtraTable]
  have A : TwoSectionsBounded (fun U V => C₂ U V*L U) := hC₂.mul (TwoSectionsBounded.ofLeft hL)
  have hP (i j : Fin 4) := retainedPairTable_sec C₂ C₁ L C₀ T hC₂ hC₁ hL hT i j
  have B : TwoSectionsBounded (fun U V => C₁ U*(L U+T U V)) := hP 0 2
  have C : TwoSectionsBounded (fun U V => C₁ U*(L U-L V)) := hP 0 3
  have D : TwoSectionsBounded (fun U V => -C₁ U*L V) := hP 1 3
  have E : TwoSectionsBounded (fun U V => -C₀*(L U+T U V)) := hP 3 2
  have h0 : doubleSignedArm ν (fun _ _ => 0) = 0 := by simp only [doubleSignedArm,signedArm_zero]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,
    h0,signedArm_zero,doubleSignedArm_flip ν A,doubleSignedArm_flip ν B,doubleSignedArm_flip ν C,
    doubleSignedArm_flip ν D,doubleSignedArm_flip ν E]
  ring

def retainedActiveLong (a : ℝ) (C₂ : Option I → Option I → ℝ) (C₁ : Option I → ℝ) (C₀ : ℝ)
    (U : Option I) : ℝ :=
  signedArm ν (C₂ U) - a*C₁ U - 2*signedArm ν C₁ + 2*a*C₀

set_option maxHeartbeats 650000 in
theorem retainedPairSum_collapse (a : ℝ) (hMass : ν.real univ = 1-a)
    (C₂ : Option I → Option I → ℝ) (C₁ L : Option I → ℝ) (C₀ : ℝ) (T : Option I → Option I → ℝ)
    (hC₂ : TwoSectionsBounded C₂) (hC₁ : SectionBounded C₁) (hL : SectionBounded L)
    (hT : TwoSectionsBounded T) :
    retainedPairSum ν a C₂ C₁ L C₀ T = 2*signedArm ν (fun U =>
      retainedActiveLong ν a C₂ C₁ C₀ U * L U + (C₁ U-C₀)*signedArm ν (T U)) := by
  rw [retainedPairSum_half ν a C₂ C₁ L C₀ T hC₂ hC₁ hL hT]
  congr 1
  let A (U : Option I) := signedArm ν (C₂ U)*L U
  let B (U : Option I) := C₁ U*L U
  let G (U : Option I) := signedArm ν (T U)
  let E (U : Option I) := C₁ U*G U
  have hA : SectionBounded A := (hC₂.signedSection ν).mul hL
  have hB : SectionBounded B := hC₁.mul hL
  have hG : SectionBounded G := hT.signedSection ν
  have hE : SectionBounded E := hC₁.mul hG
  have h₁ : doubleSignedArm ν (fun U V => C₂ U V*L U) = signedArm ν A := by
    unfold doubleSignedArm A
    simp_rw [signedArm_mul_const]
  have h₂ : doubleSignedArm ν (fun U V => C₁ U*(L U+T U V)) = a*signedArm ν B+signedArm ν E := by
    simp_rw [mul_add]
    rw [doubleSignedArm_add ν (TwoSectionsBounded.ofLeft hB) ((TwoSectionsBounded.ofLeft hC₁).mul hT),
      doubleSignedArm_left ν a hMass,doubleSignedArm_mul_left]
  have h₃ : doubleSignedArm ν (fun U V => C₁ U*(L U-L V)) = a*signedArm ν B - signedArm ν C₁*signedArm ν L := by
    simp_rw [mul_sub]
    rw [doubleSignedArm_sub ν (TwoSectionsBounded.ofLeft hB)
      ((TwoSectionsBounded.ofLeft hC₁).mul (TwoSectionsBounded.ofRight hL)),
      doubleSignedArm_left ν a hMass,doubleSignedArm_separate]
  have h₄ : doubleSignedArm ν (fun U V => -C₁ U*L V) = -(signedArm ν C₁*signedArm ν L) := by
    simp_rw [neg_mul,← neg_one_mul (C₁ _ * L _)]
    rw [doubleSignedArm_const_mul,doubleSignedArm_separate,neg_one_mul]
  have h₅ : doubleSignedArm ν (fun U V => -C₀*(L U+T U V)) = -C₀*(a*signedArm ν L+signedArm ν G) := by
    rw [doubleSignedArm_const_mul,doubleSignedArm_add ν (TwoSectionsBounded.ofLeft hL) hT,
      doubleSignedArm_left ν a hMass]
    rfl
  rw [h₁,h₂,h₃,h₄,h₅,signedArm_const_mul]
  have hrow (U) : retainedActiveLong ν a C₂ C₁ C₀ U*L U + (C₁ U-C₀)*signedArm ν (T U) =
      ((A U-a*B U) + ((2*a*C₀-2*signedArm ν C₁)*L U)) + (E U - C₀*G U) := by
    simp only [retainedActiveLong,A,B,E,G]
    ring
  simp_rw [hrow]
  rw [signedArm_add_section ν ((hA.sub (hB.const_mul a)).add (hL.const_mul _)) (hE.sub (hG.const_mul _)),
    signedArm_add_section ν (hA.sub (hB.const_mul a)) (hL.const_mul _),
    signedArm_sub_section ν hA (hB.const_mul a),signedArm_sub_section ν hE (hG.const_mul _)]
  simp only [signedArm_const_mul,B]
  ring

end
end SKSharp.Thermal
