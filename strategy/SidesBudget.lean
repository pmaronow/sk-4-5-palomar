module
public import SidesProject

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

def Dominated (D : Trial) (χ : Measure T) (F : T → Point D → ℝ) (B : ℝ) :=
  ∃ U : Point D → ℝ, MomentBound (law D) 2 U B ∧ 0 ≤ᵐ[law D] U ∧
    ∀ᵐ z ∂χ, F z ≤ᵐ[law D] U

namespace Dominated
variable {G : T → Point D → ℝ}
omit [IsFiniteMeasure χ] in
lemma const (hB : 0 ≤ B) :
    Dominated D χ (fun _ _ => B) B := by
  have hc := MomentBound.const (law D) 2 B
  rw [abs_of_nonneg hB] at hc
  exact ⟨_,hc,.of_forall fun _ => hB,.of_forall fun _ => .rfl⟩

omit [IsFiniteMeasure χ] in
lemma enlarge (h : Dominated D χ F B) (hB : B ≤ C) : Dominated D χ F C :=
  let ⟨U,hu,hn,hf⟩ := h
  ⟨U,hu.enlarge hB,hn,hf⟩

omit [IsFiniteMeasure χ] in
lemma mono (h : Dominated D χ F B) (he : ∀ᵐ z ∂χ, G z ≤ᵐ[law D] F z) :
    Dominated D χ G B := by
  obtain ⟨U,hu,hn,hf⟩ := h
  refine ⟨U,hu,hn,?_⟩
  filter_upwards [hf,he] with z h₁ h₂
  exact h₂.trans h₁

omit [IsFiniteMeasure χ] in
lemma scale (h : Dominated D χ F B) (hC : 0 ≤ C) :
    Dominated D χ (fun z ω => C * F z ω) (C*B) := by
  obtain ⟨U,hu,hn,hf⟩ := h
  have hv := hu.scale C
  rw [abs_of_nonneg hC] at hv
  exact ⟨_,hv,hn.mono fun ω hω => mul_nonneg hC hω,
    hf.mono fun z hz => hz.mono fun ω hω => mul_le_mul_of_nonneg_left hω hC⟩

omit [IsFiniteMeasure χ] in
lemma add (h : Dominated D χ F B) (h' : Dominated D χ G C) :
    Dominated D χ (fun z ω => F z ω + G z ω) (B+C) := by
  obtain ⟨U,hu,hn,hf⟩ := h
  obtain ⟨V,hv,hn',hg⟩ := h'
  refine ⟨_,hu.add hv (by norm_num),?_,?_⟩
  · filter_upwards [hn,hn'] with ω hx hy
    exact add_nonneg hx hy
  filter_upwards [hf,hg] with z hx hy
  filter_upwards [hx,hy] with ω h₁ h₂
  exact add_le_add h₁ h₂

omit [IsFiniteMeasure χ] in
lemma sum {ι : Type*} {s : Finset ι} {f : ι → T → Point D → ℝ}
    (h : ∀ i ∈ s, Dominated D χ (f i) B) :
    Dominated D χ (fun z ω => ∑ i ∈ s, f i z ω) (s.card*B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul] using
      (const (D := D) (χ := χ) (le_refl 0))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((s.card:ℝ)*B)]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem trace (h : Dominated D χ F B)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hlr : l ≤ r)
    (hm : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    (hp : ∀ᵐ z ∂χ, p z ∈ Icc l r) (hv : 0 < v)
    (hc : ∀ᵐ z ∂χ, v ≤ cdf D (p z))
    (hd : MomentBound (law D) 2 (disp D l r) C)
    (hf : ∀ᵐ z ∂χ, 0 ≤ᵐ[law D] F z) :
    Majorant χ (fun z => ∫ ω, F z ω * V D (p z) ω ∂law D)
      ((clockMass D.N D.β D.ρ*v^2)⁻¹ * (L*(B*(8*C)))) := by
  obtain ⟨U,hu,hn,hg⟩ := h
  refine weighted_trace hN ht hlr hm hp hv hc hu hn hd ?_
  filter_upwards [hf,hg] with z hz hg'
  filter_upwards [hz,hg'] with ω h₁ h₂
  exact ⟨h₁,h₂⟩
end Dominated

end
end SKSharp.Sides
