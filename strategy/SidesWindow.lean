module
public import SidesBudget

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

def Window (D : Trial) (I : Set Level) (n : ℕ) (B : ℝ) :=
  ∃ G, MomentBound (law D) 2 G B ∧ (∀ ω, 0 ≤ G ω) ∧
    ∀ a ∈ I, ∀ q : Level, (law D)[sidePair D a 1 n|past D q] ≤ᵐ[law D] G

variable {I : Set Level}

lemma projected_window (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (he : ∃ U, MomentBound (law D) 2 U B ∧ (∀ ω, U ω ∈ Icc (0:ℝ) C) ∧
      ∀ a ∈ I, sidePair D a 1 n ≤ᵐ[law D] U) :
    Window D I n (2*B) := by
  obtain ⟨U,hu,hr,hf⟩ := he
  obtain ⟨G,hg,hn,hp⟩ := project_peak hN ht hu hr
  refine ⟨G,hg,fun ω => (hn ω).1,?_⟩
  intro a ha q
  have hb := raw_bound D a n
  rw [rawPair_eq] at hb
  exact (condExp_mono (hb.integrable le_top) (hu.bounded.integrable le_top)
    (hf a ha)).trans (hp q)

lemma side_div (D : Trial) (a : Level) (w : ℝ) (n : ℕ) :
    sidePair D a w n = fun ω => |w⁻¹|^n * sidePair D a 1 n ω := by
  funext ω
  simp only [sidePair,inv_one,one_mul,div_eq_inv_mul,abs_mul,mul_pow,integral_const_mul]

lemma cond_side_div (D : Trial) (a q : Level) (w : ℝ) (n : ℕ) :
    (law D)[sidePair D a w n|past D q] =ᵐ[law D]
      fun ω => |w⁻¹|^n * (law D)[sidePair D a 1 n|past D q] ω := by
  rw [side_div D a w n]
  exact condExp_smul (μ := law D) (|w⁻¹|^n) (sidePair D a 1 n) (past D q)

omit [IsFiniteMeasure χ] in
theorem Window.consume (h : Window D I n B) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hf : ∀ᵐ z ∂χ, ∃ a ∈ I, projected D a w n (F z)) :
    Dominated D χ F (|w⁻¹|^n * B) := by
  obtain ⟨G,hg,hn,hp⟩ := h
  have hG := hg.scale (|w⁻¹|^n)
  rw [abs_of_nonneg (by positivity : 0 ≤ |w⁻¹|^n)] at hG
  refine ⟨_,hG,.of_forall fun ω => mul_nonneg (by positivity) (hn ω),?_⟩
  filter_upwards [hf] with z hz
  obtain ⟨a,ha,hf⟩ := hz
  obtain ⟨q,hq⟩ := hf.cut hN ht
  exact (hq.trans (cond_side_div D a q w n)).le.trans
    ((hp a ha q).mono fun ω hω => mul_le_mul_of_nonneg_left hω (by positivity))

end
end SKSharp.Sides
