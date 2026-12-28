module
public import FlankWeak
public import LowerReplicaAssembly

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {D : Trial} {a b : Level} {π σ : ProbabilityMeasure Level}
  {W B C : ℝ} {p n : ℕ}

variable {k : ℕ}

structure Patch (D : Trial) (a b : Level) (k : ℕ) (B : ℝ) : Prop where
  size : 2 ≤ D.N
  active : 0 < D.ρ
  advance : a < b
  order : 2 ≤ k
  pos : 0 < B
  residual : 2*riskRadius D a b k ≤ B
  path : ∃ F, MomentBound (law D) (2*k) F B ∧
    ∀ ω, |‖x D a ω‖^2-expectedSelfOverlap D a| ≤ F ω ∧
      ‖x D b ω - x D a ω‖^2 ≤ F ω ∧ |‖x D b ω‖^2-‖x D a ω‖^2| ≤ F ω

namespace Patch

lemma price (d : Patch D a b k B) {u : ℝ} (hu : 0 < u) :
    10*k.factorial*(432/elapsedClock D a b)^k/((u/2)^2)^k ≤ B^(2*k)/u^(2*k) := by
  have ht := positive d.active d.advance
  have hn : 0 ≤ riskRadius D a b k := riskRadius_nonneg
  calc
    _ ≤ (4320*k/elapsedClock D a b)^k/((u/2)^2)^k :=
      div_le_div_of_nonneg_right (testPrice ht d.order) (by positivity)
    _ = (2*riskRadius D a b k)^(2*k)/u^(2*k) := by
      rw [pow_mul (2*riskRadius _ _ _ _),pow_mul u,mul_pow]
      unfold riskRadius
      rw [Real.sq_sqrt (by positivity),← div_pow,← div_pow]
      congr 1
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) d.residual _) (by positivity)

lemma tail (d : Patch D a b k B) {u : ℝ} (hu : 0 < u) :
    (replicaLaw D a).real {z | 6*u < |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a|} ≤
      5 * (B^(2*k)/u^(2*k)) := by
  let E := ENNReal.ofReal (B^(2*k)/u^(2*k))
  obtain ⟨F,hf,h⟩ := d.path
  have hF : law D {ω | u < |F ω|} ≤ E :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).ge.trans
      (ENNReal.ofReal_le_ofReal (weak_of_strong hf hu))
  have he : law D {ω | u < |‖x D a ω‖^2 - expectedSelfOverlap D a|} ≤ E :=
    le_trans (measure_mono fun ω hω => lt_of_lt_of_le hω
      ((h ω).1.trans (le_abs_self (F ω)))) hF
  have hp : law D {ω | atypicalMotion u (x D a ω) (x D b ω)} ≤ E := by
    refine le_trans (measure_mono ?_) hF
    intro ω hω
    exact lt_of_lt_of_le (Or.elim hω (fun r => lt_of_lt_of_le r (h ω).2.1)
      (fun r => lt_of_lt_of_le r (h ω).2.2)) (le_abs_self _)
  have hr := replicaReplacement_tail d.size d.active d.advance hu k he hp
  have hc := hr.trans (add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal (d.price hu)) 2))
  refine le_trans (ENNReal.toReal_mono (b := E+2*E+2*E) (by unfold E; finiteness) hc) ?_
  have hn := d.pos
  rw [show E+2*E+2*E = 5*E by ring,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  exact (congrArg (fun x : ℝ => 5*x)
    (ENNReal.toReal_ofReal (by positivity : 0 ≤ B^(2*k)/u^(2*k)))).le

lemma shifted_tail (d : Patch D a b k B) {u : ℝ} (hu : 0 < u) :
    (replicaLaw D a).real {z | u < |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a|} ≤
      5 * (6*B)^(2*k)/u^(2*k) := by
  have ht := d.tail (show 0 < u/6 by positivity)
  rw [show 6*(u/6) = u by ring] at ht
  refine ht.trans_eq ?_
  rw [div_pow,mul_pow,div_div_eq_mul_div,mul_div_assoc',mul_comm (B^(2*k)),← mul_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem replica (d : Patch D a b k B) (w : ℝ) :
    replicaMoment D a w k ≤ (|w⁻¹| * (36*B))^k := by
  have : IsProbabilityMeasure (replicaLaw D a) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  let X := fun z : ForkSample D => overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a
  have hx : MemLp X ⊤ (replicaLaw D a) :=
    finiteObservable (P := replicaLaw D a) (s := Prod.snd) measurable_snd (fun s : PairSpin D => overlap D.N s.1 s.2 - expectedSelfOverlap D a)
  have hb := d.pos
  have h := strong_of_weak (B := 6*B) (C := 5) (by positivity) (by norm_num)
    (zero_lt_two.trans_le d.order) hx (fun _ hu => d.shifted_tail hu)
  rw [show (1+5)*(6*B) = 36*B by ring] at h
  have h' := (h.scale w⁻¹).bound
  simp only [replicaMoment,div_eq_inv_mul]
  exact h'

end Patch

end
end SKSharp.Flank
