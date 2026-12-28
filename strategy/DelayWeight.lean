module
public import DelayCost

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Delay
noncomputable section

variable {Ω : Type*} {m l m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F G W : Ω → ℝ} {n : ℕ}

omit [IsProbabilityMeasure P] in
lemma bounded_mul (hf : MemLp F ⊤ P) (hg : MemLp G ⊤ P) :
    MemLp (fun ω => F ω * G ω) ⊤ P := hf.fun_mul hg

lemma pull (hm : m ≤ m₀) (hfm : StronglyMeasurable[m] F) (hf : MemLp F ⊤ P)
    (hg : MemLp G ⊤ P) :
    (∫ ω, F ω * G ω ∂P) = ∫ ω, F ω * P[G|m] ω ∂P := by
  rw [← integral_condExp hm (f := fun ω => F ω * G ω)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hfm
    ((bounded_mul hf hg).integrable le_top) (hg.integrable le_top))

lemma reverse_pull (hm : m ≤ m₀) (hf : MemLp F ⊤ P) (hg : MemLp G ⊤ P) :
    (∫ ω, P[F|m] ω * G ω ∂P) = ∫ ω, F ω * P[G|m] ω ∂P := by
  have hp : MemLp P[F|m] ⊤ P := hf.condExp le_top
  have hq : MemLp P[G|m] ⊤ P := hg.condExp le_top
  rw [pull hm stronglyMeasurable_condExp hp hg]
  simpa only [mul_comm] using (pull hm stronglyMeasurable_condExp hq hf).symm

def root (P : Measure Ω) (m : MeasurableSpace Ω) (n : ℕ) (W : Ω → ℝ) (ω : Ω) :=
  (P[fun z => W z^(n+1)|m] ω) ^ (((n+1:ℕ):ℝ)⁻¹)

def price (P : Measure Ω) (m : MeasurableSpace Ω) (n : ℕ) (W : Ω → ℝ) :=
  ∫ ω, root P m n W ω ^ (n+2) ∂P

structure Dual (P : Measure Ω) (n : ℕ) (W : Ω → ℝ) : Prop where
  bounded : MemLp W ⊤ P
  positive : ∀ᵐ ω ∂P, 0 ≤ W ω
  norm : (∫ ω, W ω^(n+2) ∂P) ≤ 1

lemma root_meas (P : Measure Ω) (m : MeasurableSpace Ω) (n : ℕ) (W : Ω → ℝ) :
    StronglyMeasurable[m] (root P m n W) :=
  (stronglyMeasurable_condExp.measurable.pow_const _).stronglyMeasurable

variable (d : Dual P n W)
include d

omit [IsProbabilityMeasure P] in
lemma Dual.conditional (m : MeasurableSpace Ω) :
    ∀ᵐ ω ∂P, 0 ≤ root P m n W ω ∧
      root P m n W ω ^ (n+1) = P[fun z => W z^(n+1)|m] ω := by
  have hm : (0 : Ω → ℝ) ≤ᵐ[P] P[fun z => W z^(n+1)|m] :=
    condExp_nonneg (d.positive.mono fun ω hw => pow_nonneg hw _)
  filter_upwards [hm] with ω h
  exact ⟨Real.rpow_nonneg h _, Real.rpow_inv_natCast_pow h (by omega)⟩

lemma Dual.root_bounded (hm : m ≤ m₀) : MemLp (root P m n W) ⊤ P := by
  have hd : MemLp P[fun z => W z^(n+1)|m] ⊤ P :=
    (Power.boundedPow d.bounded (n+1)).condExp le_top
  apply ((memLp_const (1:ℝ)).add hd).mono
    ((root_meas P m n W).mono hm).aestronglyMeasurable
  filter_upwards [d.conditional m] with ω hw
  simp only [Real.norm_eq_abs, Pi.add_apply, ← hw.2,
    abs_of_nonneg hw.1,abs_of_nonneg (add_nonneg zero_le_one (pow_nonneg hw.1 _))]
  rcases le_total (root P m n W ω) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (pow_nonneg hw.1 _))
  exact (le_self_pow₀ h (Nat.succ_ne_zero n)).trans (le_add_of_nonneg_left zero_le_one)

omit [IsProbabilityMeasure P] in
lemma Dual.price_nonneg (m : MeasurableSpace Ω) : 0 ≤ price P m n W :=
  integral_nonneg_of_ae ((d.conditional m).mono fun _ hw => pow_nonneg hw.1 _)

lemma Dual.root_power (hm : m ≤ m₀) :
    (∫ ω, root P m n W ω * W ω^(n+1) ∂P) = price P m n W := by
  rw [pull hm (root_meas P m n W) (d.root_bounded hm) (Power.boundedPow d.bounded _)]
  apply integral_congr_ae
  filter_upwards [d.conditional m] with ω h
  rw [← h.2,← pow_succ']

omit d in
lemma expected_cost {X Y : Ω → ℝ} (hx : MemLp X ⊤ P) (hy : MemLp Y ⊤ P)
    (he : (∫ ω, Y ω * X ω^(n+1) ∂P) = ∫ ω, Y ω^(n+2) ∂P) :
    Integrable (fun ω => cost n (X ω) (Y ω)) P ∧
    (∫ ω, cost n (X ω) (Y ω) ∂P) =
      ((n:ℝ)+1) * ((∫ ω, X ω^(n+2) ∂P) - ∫ ω, Y ω^(n+2) ∂P) := by
  have hi := ((Power.boundedPow hx (n+2)).integrable le_top).const_mul ((n:ℝ)+1)
  have hj := ((bounded_mul hy (Power.boundedPow hx (n+1))).integrable le_top).const_mul ((n:ℝ)+2)
  have hk := (Power.boundedPow hy (n+2)).integrable le_top
  unfold cost
  simp only [mul_assoc ((n:ℝ)+2)]
  refine ⟨(hi.sub hj).add hk,?_⟩
  rw [integral_add _ hk,integral_sub hi hj,integral_const_mul,integral_const_mul,he]
  · ring
  exact hi.sub hj

lemma Dual.price_le_one (hm : m ≤ m₀) : price P m n W ≤ 1 := by
  have hn : 0 ≤ ∫ ω, cost n (W ω) (root P m n W ω) ∂P :=
    integral_nonneg_of_ae ((d.positive.and (d.conditional m)).mono
      fun _ h => cost_nonneg n h.1 h.2.1)
  rw [(expected_cost d.bounded (d.root_bounded hm) (d.root_power hm)).2] at hn
  exact le_trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))) d.norm

lemma Dual.expected (hlm : l ≤ m) (hm : m ≤ m₀) :
    Integrable (fun ω => cost n (root P m n W ω) (root P l n W ω)) P ∧
    (∫ ω, cost n (root P m n W ω) (root P l n W ω) ∂P) =
      ((n:ℝ)+1) * (price P m n W - price P l n W) := by
  have hl := hlm.trans hm
  refine expected_cost (d.root_bounded hm) (d.root_bounded hl) ?_
  rw [show (∫ ω, root P l n W ω^(n+2) ∂P) = ∫ ω, root P l n W ω * W ω^(n+1) ∂P
    from (d.root_power hl).symm]
  rw [pull hm ((root_meas P l n W).mono hlm) (d.root_bounded hl) (Power.boundedPow d.bounded _)]
  exact integral_congr_ae ((d.conditional m).mono (fun ω h => by dsimp only;rw [h.2]))

lemma Dual.price_le (hlm : l ≤ m) (hm : m ≤ m₀) : price P l n W ≤ price P m n W := by
  have hn : 0 ≤ ∫ ω, cost n (root P m n W ω) (root P l n W ω) ∂P :=
    integral_nonneg_of_ae (((d.conditional m).and (d.conditional l)).mono
      fun _ h => cost_nonneg n h.1.1 h.2.1)
  rw [(d.expected hlm hm).2] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))

end
end SKSharp.Delay
