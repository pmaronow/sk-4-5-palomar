module
public import PathLp

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Flank
noncomputable section

lemma increase (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (max y x)^(n+2) - x^(n+2) ≤ 2 * ((max y x)^(n+1)-x^(n+1))*y := by
  rcases le_total y x with h|h
  · rw [max_eq_right h]; simp
  rw [max_eq_left h]
  have hp := Prefix.young (n+1) hx hy
  push_cast at hp
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ hx h (n+1))) hy)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)+1 by positivity)
  rw [pow_succ y (n+1)] at hp ⊢
  linarith only [he,hp]

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F G U V : Ω → ℝ} {B : ℝ} {n : ℕ}

def Tested (P : Measure Ω) (m : MeasurableSpace Ω) (F G : Ω → ℝ) : Prop :=
  ∀ V : Ω → ℝ, Measurable[m] V → MemLp V ⊤ P → (∀ ω, 0 ≤ V ω) →
    (∫ ω, V ω * F ω ∂P) ≤ ∫ ω, V ω * G ω ∂P

def Credit (P : Measure Ω) (n : ℕ) (U G : Ω → ℝ) :=
  (∫ ω, U ω^(n+2) ∂P) ≤ 2 * ∫ ω, U ω^(n+1) * G ω ∂P

omit [IsProbabilityMeasure P] in
lemma Credit.zero (P : Measure Ω) (n : ℕ) (G : Ω → ℝ) : Credit P n (fun _ => 0) G := by
  simp [Credit]

omit [IsProbabilityMeasure P] in
lemma mem_max (h : MemLp U ⊤ P) (hf : MemLp F ⊤ P) :
    MemLp (fun ω => max (F ω) (U ω)) ⊤ P := by
  refine (hf.norm.add h.norm).mono' (hf.aestronglyMeasurable.sup h.aestronglyMeasurable) ?_
  filter_upwards with ω
  simp only [Real.norm_eq_abs,Pi.add_apply]
  rcases le_total (F ω) (U ω) with hw|hw
  · rw [max_eq_right hw]; exact le_add_of_nonneg_left (abs_nonneg _)
  rw [max_eq_left hw]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem Credit.step (hc : Credit P n U G)
    (hu : MemLp U ⊤ P) (hun : ∀ ω, 0 ≤ U ω) (hum : Measurable[m] U)
    (hf : MemLp F ⊤ P) (hfn : ∀ ω, 0 ≤ F ω) (hfm : Measurable[m] F)
    (hg : MemLp G ⊤ P) (hd : Tested P m F G) :
    Credit P n (fun ω => max (F ω) (U ω)) G := by
  let R := fun ω => max (F ω) (U ω)
  have hr : MemLp R ⊤ P := mem_max hu hf
  let V := fun ω => R ω^(n+1) - U ω^(n+1)
  have hm : Measurable[m] V := ((hfm.max hum).pow_const _).sub (hum.pow_const _)
  have hv : MemLp V ⊤ P := (Power.boundedPow hr _).sub (Power.boundedPow hu _)
  have hp := hd V hm hv (fun ω => sub_nonneg.mpr
    (pow_le_pow_left₀ (hun ω) (le_max_right _ _) _))
  have hi := (Power.boundedPow hu (n+2)).integrable le_top
  have hj := (Power.boundedPow hr (n+2)).integrable le_top
  have hk := (Delay.bounded_mul hv hf).integrable le_top
  have hG := (Delay.bounded_mul (Power.boundedPow hu (n+1)) hg).integrable le_top
  have hG' := (Delay.bounded_mul (Power.boundedPow hr (n+1)) hg).integrable le_top
  have he : (∫ ω, R ω^(n+2) ∂P) - ∫ ω, U ω^(n+2) ∂P ≤ 2 * ∫ ω, V ω * F ω ∂P := by
    rw [← integral_sub hj hi,← integral_const_mul]
    exact integral_mono (hj.sub hi) (hk.const_mul 2)
      (fun ω => by rw [← mul_assoc]; exact increase n (hun ω) (hfn ω))
  have hs : (∫ ω, V ω * G ω ∂P) =
      (∫ ω, R ω^(n+1)*G ω ∂P) - ∫ ω, U ω^(n+1)*G ω ∂P := by
    rw [← integral_sub hG' hG]
    simp only [V,sub_mul]
  rw [hs] at hp
  unfold Credit at hc
  change Credit P n R G
  unfold Credit
  linarith only [hp,hc,he]

theorem Credit.finish (hc : Credit P n U G) (hu : MemLp U ⊤ P)
    (hun : ∀ ω, 0 ≤ U ω) (hg : MomentBound P (n+2) G B) :
    MomentBound P (n+2) U (2*B) := by
  have hb := hg.scale 2
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  refine ⟨hu,hb.nonneg,le_trans ?_ hb.bound⟩
  have hi := (Power.boundedPow hu (n+2)).integrable le_top
  have hj := (Power.boundedPow hb.bounded.abs (n+2)).integrable le_top
  have hk := (Delay.bounded_mul (Power.boundedPow hu (n+1)) hg.bounded).integrable le_top
  have hs := integral_mono (hk.const_mul (((n:ℝ)+2)*2)) ((hi.const_mul ((n:ℝ)+1)).add hj)
    (fun ω => by
      have hv := Prefix.young (n+1) (hun ω) (abs_nonneg (2*G ω))
      push_cast at hv
      have hw := mul_le_mul_of_nonneg_left (le_abs_self (2*G ω))
        (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+2) (pow_nonneg (hun ω) (n+1)))
      change ((n:ℝ)+2)*2*(U ω^(n+1)*G ω) ≤ ((n:ℝ)+1)*U ω^(n+2)+|2*G ω|^(n+2)
      linarith only [hv,hw])
  rw [integral_const_mul,integral_add' (hi.const_mul _) hj,integral_const_mul] at hs
  simp only [abs_of_nonneg (hun _)]
  simp only [Pi.abs_apply] at hs
  unfold Credit at hc
  have hx := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n:ℝ)+2)
  linarith only [hx,hs]

end
end SKSharp.Flank
