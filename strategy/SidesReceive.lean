module
public import SidesAxial

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

lemma collect {x u v y l d e f z r : ℝ}
    (h : 1 ≤ r) (hy : 0 ≤ y) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hx : x ≤ r*(u+l+l+e)) (hu : u ≤ v) (hv : v ≤ r*(y+l+l+f))
    (he : e ≤ d) (hf : f ≤ d) (hl : l ≤ r*(d+z)) :
    x ≤ 7*r^3 * (y+d+z) := by
  let s := y+d+z
  have h₀ : 0 ≤ s := by unfold s; positivity
  have hr : 0 ≤ r := zero_le_one.trans h
  have hs := le_mul_of_one_le_left h₀ h
  have hy' : y ≤ r*s := le_trans (by unfold s; linarith) hs
  have hd' : d ≤ r*s := le_trans (by unfold s; linarith) hs
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (show d+z ≤ s by unfold s; linarith) hr)
  have hv' : u ≤ r*(4*(r*s)) :=
    (hu.trans hv).trans (mul_le_mul_of_nonneg_left (by linarith only [hy',hl',hf,hd']) hr)
  have hmid : r*s ≤ r*(r*s) := mul_le_mul_of_nonneg_left hs hr
  refine hx.trans ((mul_le_mul_of_nonneg_left
    (show u+l+l+e ≤ 7*(r*(r*s)) by linarith only [hv',hl',he,hd',hmid]) hr).trans_eq ?_)
  unfold s
  ring

lemma test_nonneg {F : Point D → ℝ} (hn : ∀ ω, 0 ≤ H ω) (hf : ∀ ω, 0 ≤ F ω) :
    0 ≤ tested D H F :=
  integral_nonneg fun ω => mul_nonneg (hn ω) (hf ω)

def reserve (D : Trial) (b : Level) (n : ℕ) (G : Point D → ℝ) (B : ℝ) :=
  fun ω => 7*(4^n)^3 * (sidePair D b 1 n ω + G ω^n + B^n)

theorem Covers.receive {G : Point D → ℝ} (h : Covers D a b G)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hg : MemLp G ⊤ (law D)) (hk : 2 ≤ k) (hR : riskRadius D a b k ≤ B) :
    Flank.Tested (law D) (past D a) (sidePair D a 1 (2*k)) (reserve D b (2*k) G B) := by
  intro V hm hV hn
  let n := 2*k
  have hb (q) := pair_bound D q (centered_bound hN ht a n)
  have h₁ := test_translate hN ht le_rfl hm hV hn (raw_bound D a n) (hb a)
    (fun i j ω => (translate_bounds D a a n i j ω).1)
  have h₂ := centered_growth hN ht hab.le (show 0 < n by unfold n;omega)
    (even_two_mul k) hm hV hn
  have h₃ := test_translate hN ht hab.le hm hV hn (hb b) (raw_bound D b n)
    (fun i j ω => (translate_bounds D a b n i j ω).2)
  rw [rawPair_eq] at h₁ h₃
  have ha := test_shift hN ht hg hV hn (fun ω => (h ω).1) n
  have hz := test_shift hN ht hg hV hn (fun ω => (h ω).2.1) n
  have hl := h.test_axial hN ht hab hg hk hR hm hV hn
  have hB := riskRadius_nonneg.trans hR
  have hd := test_nonneg (F := fun ω => G ω ^ n) hn (fun ω => pow_nonneg (h.nonneg ω) _)
  have he := test_nonneg (F := fun _ => B^n) hn (fun _ => pow_nonneg hB _)
  have h' := hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) n) (add_nonneg hd he))
  have hy := test_nonneg hn (sidePair_nonneg D b 1 n)
  have hr := collect (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)) hy hd he h₁ h₂ h₃ ha hz h'
  have hb' := raw_bound D b n
  rw [rawPair_eq] at hb'
  have hp := Power.boundedPow hg n
  refine hr.trans_eq ?_
  rw [← test_add hV hb' hp,← test_add hV (hb'.add hp) (memLp_const _),← test_scale]
  rfl

end
end SKSharp.Sides
