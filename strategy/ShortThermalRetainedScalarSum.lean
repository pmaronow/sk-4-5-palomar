module
public import ShortThermalSignedArm

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Thermal
noncomputable section

variable {I X : Type*} [MeasurableSpace I] [MeasurableSpace X]
variable (ν : Measure I) [IsFiniteMeasure ν] (μ : Measure X) [IsFiniteMeasure μ]

def scalarCenteredRead (k : ℝ) (f : X → ℝ) : ℝ := (∫ x, f x ∂μ) - k

theorem bounded_integrable {Y : Type*} [MeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m]
    {f : Y → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) : Integrable f m :=
  (integrable_const B).mono' hf.aestronglyMeasurable (.of_forall hb)

theorem signedArm_scalarPartner (a k : ℝ) (S : Option I → X → ℝ) (f : X → ℝ)
    (hMass : ν.real univ = 1-a) (hS₀ : Measurable (S none))
    (hS : Measurable (fun z : I × X => S (some z.1) z.2)) (hf : Measurable f)
    {B C : ℝ} (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hSb : ∀ U x, ‖S U x‖ ≤ B) (hfb : ∀ x, ‖f x‖ ≤ C) :
    signedArm ν (fun V => scalarCenteredRead μ k (fun x => f x*S V x)) =
      (∫ x, f x*signedArm ν (fun V => S V x) ∂μ)-a*k := by
  let R (V : Option I) (x : X) := f x*S V x
  have h₀ : Integrable (R none) μ := bounded_integrable μ (hf.mul hS₀)
    (fun x => by simpa only [R,norm_mul] using mul_le_mul (hfb x) (hSb none x) (norm_nonneg _) hC)
  have h : Integrable (Function.uncurry (R ∘ some)) (ν.prod μ) := by
    apply bounded_integrable _ ((hf.comp measurable_snd).mul hS) (B := C*B)
    intro x
    change ‖f x.2*S (some x.1) x.2‖ ≤ C*B
    rw [norm_mul]
    exact mul_le_mul (hfb x.2) (hSb (some x.1) x.2) (norm_nonneg _) hC
  have hk : signedArm ν (fun _ => k) = a*k := signedArm_const ν hMass
  unfold scalarCenteredRead
  rw [signedArm_sub ν _ _ h.integral_prod_left (integrable_const k),hk,signedArm_integral ν μ R h₀ h]
  congr 1
  exact integral_congr_ae (.of_forall fun x => signedArm_const_mul ν (fun V => S V x) (f x))

def activeArmScalarMass (a : ℝ) (m : X → ℝ) (S : Option I → X → ℝ) (x : X) : ℝ :=
  signedArm ν (fun V => S V x) - a*(m x)^2

set_option maxHeartbeats 650000 in
theorem signedRootActiveCancellation (a k : ℝ) (m : X → ℝ) (S : Option I → X → ℝ)
    (hMass : ν.real univ = 1-a) (hm : Measurable m) (hmB : ∀ x, ‖m x‖ ≤ 1)
    (hS₀ : Measurable (S none)) (hS : Measurable (fun z : I × X => S (some z.1) z.2))
    (hSB : ∀ U x, ‖S U x‖ ≤ 1) (U : Option I) :
    (signedArm ν (fun V => scalarCenteredRead μ k (fun x => S U x*S V x)) -
      a*scalarCenteredRead μ k (fun x => S U x*(m x)^2)) -
    (2*signedArm ν (fun V => scalarCenteredRead μ k (fun x => (m x)^2*S V x)) -
      2*a*scalarCenteredRead μ k (fun x => (m x)^2*(m x)^2)) =
      ∫ x, activeArmScalarMass ν a m S x*(S U x-2*(m x)^2) ∂μ := by
  have hSU : Measurable (S U) := by
    cases U with
    | none => exact hS₀
    | some u => exact hS.comp (measurable_const.prodMk measurable_id : Measurable (fun x => (u,x)))
  have hm₂ : Measurable (fun x => (m x)^2) := hm.pow_const _
  have hm₂b (x) : ‖(m x)^2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hmB x)
  rw [signedArm_scalarPartner ν μ a k S (S U) hMass hS₀ hS hSU zero_le_one zero_le_one hSB (hSB U),
    signedArm_scalarPartner ν μ a k S (fun x => (m x)^2) hMass hS₀ hS hm₂ zero_le_one zero_le_one hSB hm₂b]
  let G := fun x => signedArm ν (fun V => S V x)
  have hG : Measurable G := hS₀.sub (hS.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  have hGb (x) : ‖G x‖ ≤ 1 + 1 * ν.real univ := signedArm_bound ν _ (fun V => hSB V x)
  have mulInt (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
      {B C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) (hc : ∀ x, ‖g x‖ ≤ B) :
      Integrable (fun x => f x*g x) μ := bounded_integrable μ (hf.mul hg) fun x => by
        rw [norm_mul]; exact mul_le_mul (hb x) (hc x) (norm_nonneg _) hC
  let f (x : X) := S U x*G x
  let g (x : X) := S U x*(m x)^2
  let F (x : X) := (m x)^2*G x
  let G₀ (x : X) := (m x)^2*(m x)^2
  have hi : Integrable f μ := mulInt _ _ hSU hG zero_le_one (hSB U) hGb
  have hi' : Integrable g μ := mulInt _ _ hSU hm₂ zero_le_one (hSB U) hm₂b
  have hj : Integrable F μ := mulInt _ _ hm₂ hG zero_le_one hm₂b hGb
  have hj' : Integrable G₀ μ := mulInt _ _ hm₂ hm₂ zero_le_one hm₂b hm₂b
  have hE (x) : activeArmScalarMass ν a m S x*(S U x-2*(m x)^2) =
      (f x-a*g x) - 2*(F x-a*G₀ x) := by
    dsimp only [activeArmScalarMass,f,g,F,G₀,G]
    ring
  simp_rw [hE]
  have hi'' : Integrable (fun x => a*g x) μ := hi'.const_mul _
  have hj'' : Integrable (fun x => a*G₀ x) μ := hj'.const_mul _
  have hL : Integrable (fun x => f x-a*g x) μ := hi.sub hi''
  have hR : Integrable (fun x => 2*(F x-a*G₀ x)) μ := (hj.sub hj'').const_mul _
  rw [integral_sub hL hR,integral_const_mul,integral_sub hi hi'',integral_sub hj hj'',integral_const_mul,integral_const_mul]
  simp only [scalarCenteredRead,f,g,F,G₀,G]
  ring

omit [IsFiniteMeasure μ] in
theorem traceRootActiveCancellation (k : ℝ) (m s : X → ℝ)
    (hs : Integrable (fun x => s x*(m x)^2) μ) (hm : Integrable (fun x => (m x)^2*(m x)^2) μ) :
    scalarCenteredRead μ k (fun x => s x*(m x)^2) - scalarCenteredRead μ k (fun x => (m x)^2*(m x)^2) =
      ∫ x, (m x)^2*(s x-(m x)^2) ∂μ := by
  have he (x) : (m x)^2*(s x-(m x)^2) = s x*(m x)^2-(m x)^2*(m x)^2 := by ring
  simp_rw [he]
  rw [integral_sub hs hm]
  unfold scalarCenteredRead
  ring

end
end SKSharp.Thermal
