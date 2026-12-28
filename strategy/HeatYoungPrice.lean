module
public import HeatOriginalMarginal

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

theorem weighted_young {u h a b : ℝ} (hu : 0<u) (hh : 0≤h) :
    h * |a| * |b| ≤ (u/2)*(h*a^2)+(1/(2*u))*(h*b^2) := by
  have he : |a| * |b| ≤ u/2 * |a|^2 + |b|^2/(2*u) := by
    have h : (|a| * |b| - u/2 * |a|^2)*(2*u) ≤ |b|^2 := by
      nlinarith only [sq_nonneg (u * |a| - |b|)]
    have h' := (le_div_iff₀ (show 0 < 2*u by positivity)).mpr h
    linarith only [h']
  have h' := mul_le_mul_of_nonneg_left he hh
  rw [← abs_pow,abs_of_nonneg (sq_nonneg a),← abs_pow,abs_of_nonneg (sq_nonneg b)] at h'
  exact (by convert h' using 1 <;> ring)

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

set_option backward.isDefEq.respectTransparency false in
theorem abs_markedJointTest_young (H R : (O → Configuration n) → ℝ)
    (hH : ∀ w, 0≤H w) (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1)
    (b : Bool) (A U : Labels) (t : P.MarkTree O) {u : ℝ} (hu : 0<u)
    (a : Assignment (Configuration (n+1)) (active (O := O) A)) :
    |P.markedJointTest (fun w => H w*R w) L b A U t a| ≤
      (u/2)*((H (oldReadOn _ a))*(R (oldReadOn _ a))^2) +
        (1/(2*u))*P.powerTest H A (fun _ => 2) t a := by
  let z := oldReadOn (active A) a
  let γ := fun i => P.restPair t i (fun x => restConfiguration (readAssignment a x))
  let e := lastPart L b U (fun x => readAssignment a x (Fin.last n))
  change |(H z*R z*(∏ i ∈ A, γ i))*e| ≤ (u/2)*(H z*(R z)^2)+(1/(2*u))*P.powerTest H A (fun _ => 2) t a
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (hH z)]
  have he : |e|≤1 := abs_lastPart L b U _ le_rfl hL
  have hQ : P.powerTest H A (fun _ => 2) t a = H z*(∏ i ∈ A, γ i)^2 := by
    unfold powerTest z γ
    rw [Finset.prod_pow,← Finset.abs_prod,← abs_pow,abs_of_nonneg (sq_nonneg _)]
  rw [hQ]
  exact ((mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg (hH z) (abs_nonneg _)) (abs_nonneg _))).trans_eq (mul_one _)).trans
    (weighted_young hu (hH z))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in

theorem normalizedW_young (hn : 0<n) (hα : P.alpha≠0)
    (H R : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1)
    {base B : P.MarkTree O} (hBase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    {A : Labels} (hReach : Reach P.rootIndex (tags marks A) base B)
    (b : Bool) (U : Labels) {u ζ : ℝ} (hu : 0<u) (hζ : ζ∈I) {q : ℕ}
    (hq : leaves P.rootIndex B ≤ q) :
    let Z := P.normalizer (O := O) 1
    |Z⁻¹ * P.W (fun w => H w*R w) L b A U B ζ| ≤
      partitionLoss P.scalarRate q *
        ((u/2)*(Z⁻¹ * P.W (fun w => H w*(R w)^2) (fun _ => 1) false ∅ ∅ base 1) +
          (1/(2*u))*(Z⁻¹ * P.jointValue (fun _ _ => 1) (active A) (P.powerTest H A (fun _ => 2) B) 1 B 0)) := by
  let Z := P.normalizer (O := O) 1
  let f := fun w => H w*(R w)^2
  let a₀ := fun (a : Assignment (Configuration (n+1)) (active (O := O) A)) => f (oldReadOn _ a)
  let a₁ := P.powerTest H A (fun _ => 2) B
  let G a := (u/2)*a₀ a + (1/(2*u))*a₁ a
  have hG (a : Assignment (Configuration (n+1)) (active (O := O) A)) : 0≤G a := by
    exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (hH _) (sq_nonneg _)))
      (mul_nonneg (by positivity) (P.powerTest_nonneg H hH A (fun _ => 2) B a))
  have hTest : ∀ a, |P.markedJointTest (fun w => H w * R w) L b A U B a| ≤ G a :=
    P.abs_markedJointTest_young H R hH L hL b A U B hu
  have hvalid := reach_valid hBase hReach
  have hBLive := hReach.live hLive
  have h₀ := P.one_jointValue_abs_le hTest ζ B
  have h₁ := P.jointValue_transfer_valid hn hα hvalid hBLive G hG hζ
  have hLoss : partitionLoss P.scalarRate (leaves P.rootIndex B) ≤ partitionLoss P.scalarRate q := by
    unfold partitionLoss
    apply Real.exp_le_exp.mpr
    gcongr
    exact P.scalarRate_nonneg
  have h₂ := mul_le_mul_of_nonneg_right hLoss (P.one_jointValue_nonneg hG 1 B)
  have h := h₀.trans (h₁.trans h₂)
  unfold G at h
  rw [P.jointValue_add,P.jointValue_const_mul,P.jointValue_const_mul] at h
  have hOld : P.jointValue (fun _ _ => 1) (active A) (fun a => f (oldReadOn _ a)) 1 B 0 =
      P.W f (fun _ => 1) false ∅ ∅ base 1 := P.jointValue_original hBase hReach f 1
  change |P.W (fun w => H w*R w) L b A U B ζ| ≤
    partitionLoss P.scalarRate q * ((u/2)*P.jointValue (fun _ _ => 1) (active A) a₀ 1 B 0 +
      (1/(2*u))*P.jointValue (fun _ _ => 1) (active A) a₁ 1 B 0) at h
  rw [hOld] at h
  have hZ : 0<Z := Cascade.rootNormalizer_pos _ _
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hZ.le)
  change |Z⁻¹ * _| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hZ.le)]
  refine hh.trans_eq ?_
  ring

end SKRow.Schedule
end
end SKSharp.Heat
