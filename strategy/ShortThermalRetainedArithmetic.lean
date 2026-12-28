module
public import ShortThermalRetainedScalarSum

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {I : Type*} [MeasurableSpace I]

def retainedPairTable (C₂ : Option I → Option I → ℝ) (C₁ L : Option I → ℝ) (C₀ : ℝ)
    (T : Option I → Option I → ℝ) (U V : Option I) : Fin 4 → Fin 4 → ℝ := ![
  ![0, C₂ U V*L U, C₁ U*(L U+T U V), C₁ U*(L U-L V)],
  ![C₂ V U*L V, 0, 0, -C₁ U*L V],
  ![C₁ V*(L V+T V U), 0, 0, -C₀*(L V+T V U)],
  ![C₁ V*(L V-L U), -C₁ V*L U, -C₀*(L U+T U V), 0]]

def retainedExtraTable (C₁ L : Option I → ℝ) (C₀ : ℝ) (U : Option I) : Fin 4 → ℝ :=
  ![C₁ U*L U,0,0,-C₀*L U]

def retainedPairSum (ν : Measure I) (a : ℝ) (C₂ : Option I → Option I → ℝ) (C₁ L : Option I → ℝ)
    (C₀ : ℝ) (T : Option I → Option I → ℝ) : ℝ :=
  (∑ i : Fin 4, signedArm ν (fun U =>
    (∑ j : Fin 4, signedArm ν (fun V => retainedPairTable C₂ C₁ L C₀ T U V i j)) -
    3*a*retainedExtraTable C₁ L C₀ U i)) -
  3*a*(∑ i : Fin 4, signedArm ν (fun U => retainedExtraTable C₁ L C₀ U i))

theorem finiteFourSum {R : Type*} [AddCommMonoid R] (F : Fin 4 → R) : (∑ i, F i) = F 0+F 1+F 2+F 3 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change F 0+(F 1+(F 2+(F 3+0))) = _
  simp only [add_zero,add_assoc]

def SectionBounded (F : Option I → ℝ) : Prop :=
  Measurable (fun i => F (some i)) ∧ ∃ B : ℝ, ∀ i, ‖F i‖ ≤ B

def TwoSectionsBounded (F : Option I → Option I → ℝ) : Prop :=
  Measurable (fun i => F none (some i)) ∧ Measurable (fun i => F (some i) none) ∧
    Measurable (fun w : I × I => F (some w.1) (some w.2)) ∧ ∃ B : ℝ, ∀ i j, ‖F i j‖ ≤ B

namespace SectionBounded

theorem integrable (ν : Measure I) [IsFiniteMeasure ν] {F : Option I → ℝ} (hF : SectionBounded F) :
    Integrable (fun i => F (some i)) ν := by
  obtain ⟨hm,B,hB⟩ := hF
  exact bounded_integrable ν hm fun i => hB (some i)

theorem add {F G : Option I → ℝ} (hF : SectionBounded F) (hG : SectionBounded G) :
    SectionBounded (fun i => F i+G i) := by
  obtain ⟨hF,B,hB⟩ := hF
  obtain ⟨hG,C,hC⟩ := hG
  exact ⟨hF.add hG,B+C,fun i => (norm_add_le _ _).trans (add_le_add (hB i) (hC i))⟩

theorem sub {F G : Option I → ℝ} (hF : SectionBounded F) (hG : SectionBounded G) :
    SectionBounded (fun i => F i-G i) := by
  obtain ⟨hF,B,hB⟩ := hF
  obtain ⟨hG,C,hC⟩ := hG
  exact ⟨hF.sub hG,B+C,fun i => (norm_sub_le _ _).trans (add_le_add (hB i) (hC i))⟩

theorem mul {F G : Option I → ℝ} (hF : SectionBounded F) (hG : SectionBounded G) :
    SectionBounded (fun i => F i*G i) := by
  obtain ⟨hF,B,hB⟩ := hF
  obtain ⟨hG,C,hC⟩ := hG
  exact ⟨hF.mul hG,B*C,fun i => by rw [norm_mul]; exact mul_le_mul (hB i) (hC i) (norm_nonneg _) ((norm_nonneg _).trans (hB none))⟩

theorem const_mul (c : ℝ) {F : Option I → ℝ} (hF : SectionBounded F) : SectionBounded (fun i => c*F i) :=
  (show SectionBounded (fun _ => c) from ⟨measurable_const,‖c‖,fun _ => le_rfl⟩).mul hF

end SectionBounded

namespace TwoSectionsBounded

theorem ofLeft {F : Option I → ℝ} (hF : SectionBounded F) : TwoSectionsBounded (fun U _ => F U) := by
  obtain ⟨hF,B,hB⟩ := hF
  exact ⟨measurable_const,hF,hF.comp measurable_fst,B,fun U _ => hB U⟩

theorem ofRight {F : Option I → ℝ} (hF : SectionBounded F) : TwoSectionsBounded (fun _ V => F V) := by
  obtain ⟨hF,B,hB⟩ := hF
  exact ⟨hF,measurable_const,hF.comp measurable_snd,B,fun _ V => hB V⟩

theorem add {F G : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) (hG : TwoSectionsBounded G) :
    TwoSectionsBounded (fun U V => F U V+G U V) := by
  obtain ⟨h₁,h₂,h₃,B,hB⟩ := hF
  obtain ⟨g₁,g₂,g₃,C,hC⟩ := hG
  exact ⟨h₁.add g₁,h₂.add g₂,h₃.add g₃,B+C,fun U V =>
    (norm_add_le _ _).trans (add_le_add (hB U V) (hC U V))⟩

theorem sub {F G : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) (hG : TwoSectionsBounded G) :
    TwoSectionsBounded (fun U V => F U V-G U V) := by
  obtain ⟨h₁,h₂,h₃,B,hB⟩ := hF
  obtain ⟨g₁,g₂,g₃,C,hC⟩ := hG
  exact ⟨h₁.sub g₁,h₂.sub g₂,h₃.sub g₃,B+C,fun U V =>
    (norm_sub_le _ _).trans (add_le_add (hB U V) (hC U V))⟩

theorem mul {F G : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) (hG : TwoSectionsBounded G) :
    TwoSectionsBounded (fun U V => F U V*G U V) := by
  obtain ⟨h₁,h₂,h₃,B,hB⟩ := hF
  obtain ⟨g₁,g₂,g₃,C,hC⟩ := hG
  exact ⟨h₁.mul g₁,h₂.mul g₂,h₃.mul g₃,B*C,fun U V => by
    rw [norm_mul]; exact mul_le_mul (hB U V) (hC U V) (norm_nonneg _) ((norm_nonneg _).trans (hB none none))⟩

theorem const_mul (c : ℝ) {F : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) :
    TwoSectionsBounded (fun U V => c*F U V) :=
  (ofLeft (show SectionBounded (fun _ : Option I => c) from ⟨measurable_const,‖c‖,fun _ => le_rfl⟩)).mul hF

theorem swap {F : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) :
    TwoSectionsBounded (fun U V => F V U) := by
  obtain ⟨ha,hb,hc,B,hB⟩ := hF
  exact ⟨hb,ha,hc.comp measurable_swap,B,fun U V => hB V U⟩

theorem right {F : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) (U : Option I) : SectionBounded (F U) := by
  obtain ⟨ha,_,hc,B,hB⟩ := hF
  refine ⟨?_,B,hB U⟩
  cases U with
  | none => exact ha
  | some u => exact hc.comp (measurable_const.prodMk measurable_id : Measurable (fun v : I => (u,v)))

theorem signedSwap (ν : Measure I) [IsFiniteMeasure ν] {F : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) :
    signedArm ν (fun U => signedArm ν (F U)) = signedArm ν (fun V => signedArm ν (fun U => F U V)) := by
  obtain ⟨h₁,h₂,h₃,C,hC⟩ := hF
  exact signedArm_swap ν ν F (bounded_integrable ν h₂ fun u => hC (some u) none)
    (bounded_integrable ν h₁ fun v => hC none (some v)) (bounded_integrable _ h₃ fun t => hC (some t.1) (some t.2))

theorem signedSection (ν : Measure I) [IsFiniteMeasure ν] {F : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) :
    SectionBounded (fun U => signedArm ν (F U)) := by
  obtain ⟨_,h₂,h₃,C,hC⟩ := hF
  exact ⟨h₂.sub (h₃.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable,
    C+C*ν.real univ,fun U => signedArm_bound ν (F U) (hC U)⟩

end TwoSectionsBounded

variable (ν : Measure I) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
theorem signedArm_zero : signedArm ν (fun _ => 0) = 0 := by simp [signedArm]

theorem signedArm_add_section {F G : Option I → ℝ} (hF : SectionBounded F) (hG : SectionBounded G) :
    signedArm ν (fun U => F U+G U) = signedArm ν F+signedArm ν G :=
  signedArm_add ν F G (hF.integrable ν) (hG.integrable ν)

theorem signedArm_sub_section {F G : Option I → ℝ} (hF : SectionBounded F) (hG : SectionBounded G) :
    signedArm ν (fun U => F U-G U) = signedArm ν F-signedArm ν G :=
  signedArm_sub ν F G (hF.integrable ν) (hG.integrable ν)

def doubleSignedArm (F : Option I → Option I → ℝ) : ℝ := signedArm ν (fun U => signedArm ν (F U))

theorem doubleSignedArm_flip {F : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) :
    doubleSignedArm ν (fun U V => F V U) = doubleSignedArm ν F := (hF.signedSwap ν).symm

theorem doubleSignedArm_add {F G : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) (hG : TwoSectionsBounded G) :
    doubleSignedArm ν (fun U V => F U V+G U V) = doubleSignedArm ν F+doubleSignedArm ν G := by
  unfold doubleSignedArm
  simp_rw [fun U => signedArm_add_section ν (hF.right U) (hG.right U)]
  exact signedArm_add_section ν (hF.signedSection ν) (hG.signedSection ν)

theorem doubleSignedArm_sub {F G : Option I → Option I → ℝ} (hF : TwoSectionsBounded F) (hG : TwoSectionsBounded G) :
    doubleSignedArm ν (fun U V => F U V-G U V) = doubleSignedArm ν F-doubleSignedArm ν G := by
  unfold doubleSignedArm
  simp_rw [fun U => signedArm_sub_section ν (hF.right U) (hG.right U)]
  exact signedArm_sub_section ν (hF.signedSection ν) (hG.signedSection ν)

omit [IsFiniteMeasure ν] in
theorem doubleSignedArm_mul_left (f : Option I → ℝ) (F : Option I → Option I → ℝ) :
    doubleSignedArm ν (fun U V => f U*F U V) = signedArm ν (fun U => f U*signedArm ν (F U)) := by
  unfold doubleSignedArm
  simp_rw [signedArm_const_mul]

omit [IsFiniteMeasure ν] in
theorem doubleSignedArm_const_mul (c : ℝ) (F : Option I → Option I → ℝ) :
    doubleSignedArm ν (fun U V => c*F U V) = c*doubleSignedArm ν F := by
  rw [doubleSignedArm_mul_left,signedArm_const_mul]
  rfl

omit [IsFiniteMeasure ν] in
theorem doubleSignedArm_left (a : ℝ) (hMass : ν.real univ = 1-a) (f : Option I → ℝ) :
    doubleSignedArm ν (fun U _ => f U) = a*signedArm ν f := by
  unfold doubleSignedArm
  simp_rw [signedArm_const ν hMass,signedArm_const_mul]

omit [IsFiniteMeasure ν] in
theorem doubleSignedArm_separate (f g : Option I → ℝ) :
    doubleSignedArm ν (fun U V => f U*g V) = signedArm ν f*signedArm ν g := by
  unfold doubleSignedArm
  simp_rw [signedArm_const_mul,signedArm_mul_const]

theorem retainedExtraTable_sec (C₁ L : Option I → ℝ) (C₀ : ℝ) (hC₁ : SectionBounded C₁) (hL : SectionBounded L)
    (i : Fin 4) : SectionBounded (fun U => retainedExtraTable C₁ L C₀ U i) := by
  fin_cases i
  · exact hC₁.mul hL
  · exact ⟨measurable_const,0,fun _ => norm_zero.le⟩
  · exact ⟨measurable_const,0,fun _ => norm_zero.le⟩
  · exact hL.const_mul (-C₀)

theorem retainedPairTable_sec (C₂ : Option I → Option I → ℝ) (C₁ L : Option I → ℝ) (C₀ : ℝ)
    (T : Option I → Option I → ℝ) (hC₂ : TwoSectionsBounded C₂) (hC₁ : SectionBounded C₁)
    (hL : SectionBounded L) (hT : TwoSectionsBounded T) (i j : Fin 4) :
    TwoSectionsBounded (fun U V => retainedPairTable C₂ C₁ L C₀ T U V i j) := by
  have h0 : TwoSectionsBounded (fun (_ _ : Option I) => (0:ℝ)) :=
    ⟨measurable_const,measurable_const,measurable_const,0,fun _ _ => norm_zero.le⟩
  have A := hC₂.mul (TwoSectionsBounded.ofLeft hL)
  have B := (TwoSectionsBounded.ofLeft hC₁).mul ((TwoSectionsBounded.ofLeft hL).add hT)
  have C := (TwoSectionsBounded.ofLeft hC₁).mul ((TwoSectionsBounded.ofLeft hL).sub (TwoSectionsBounded.ofRight hL))
  have D : TwoSectionsBounded (fun U V => -C₁ U*L V) := by
    simpa only [neg_one_mul] using
      ((TwoSectionsBounded.ofLeft (hC₁.const_mul (-1))).mul (TwoSectionsBounded.ofRight hL))
  have E := ((TwoSectionsBounded.ofLeft hL).add hT).const_mul (-C₀)
  fin_cases i <;> fin_cases j <;> first
    | exact h0 | exact A | exact A.swap | exact B | exact B.swap | exact C | exact C.swap
    | exact E | exact E.swap | exact D | exact D.swap

end
end SKSharp.Thermal
