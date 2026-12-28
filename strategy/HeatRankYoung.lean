module
public import HeatYoungExpansion
public import HeatJointFourth

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

theorem weighted_young_rank {u c h a b : ℝ} (hu : 0<u) (hc : 0<c) (hh : 0≤h) :
    h * |a| * |b| ≤ (u/2)*(c*(h*a^2))+(1/(2*u))*(c⁻¹*(h*b^2)) := by
  refine (weighted_young (mul_pos hu hc) (a := a) (b := b) hh).trans_eq ?_
  field_simp [hu.ne',hc.ne']

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
theorem abs_markedJointTest_rank (H R : (O → Configuration n) → ℝ)
    (hH : ∀ w, 0≤H w) (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1)
    (b : Bool) {A : Labels} (hA : A.card=2) (U : Labels) (t : P.MarkTree O)
    {u : ℝ} (hu : 0<u) (c : ℕ → ℝ) (hc : ∀ i, 0<c i)
    (a : Assignment (Configuration (n+1)) (active (O := O) A)) :
    |P.markedJointTest (fun w => H w*R w) L b A U t a| ≤
      (u/2)*((∑ i ∈ A,c i)*((H (oldReadOn _ a))*(R (oldReadOn _ a))^2)) +
        (1/(2*u))*(∑ i ∈ A,(c i)⁻¹*P.powerTest H A (singlePower i 4) t a) := by
  let z := oldReadOn (active A) a
  let γ := fun i => P.restPair t i (fun x => restConfiguration (readAssignment a x))
  let e := lastPart L b U (fun x => readAssignment a x (Fin.last n))
  change |H z*R z*(∏ i ∈ A,γ i)*e|≤_
  have hE : |e|≤1 := abs_lastPart L b U _ le_rfl hL
  have hProd : |∏ i ∈ A,γ i|≤∑ i ∈ A,|γ i|^2 := by
    obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp hA
    rw [hij',Finset.prod_insert (Finset.notMem_singleton.mpr hij),Finset.prod_singleton,
      Finset.sum_insert (Finset.notMem_singleton.mpr hij),Finset.sum_singleton,abs_mul]
    nlinarith only [sq_nonneg (|γ i|-|γ j|),mul_nonneg (abs_nonneg (γ i)) (abs_nonneg (γ j))]
  have hPay (i : ℕ) (hi : i∈A) :
      H z * |R z| * |γ i|^2≤(u/2)*(c i*(H z*(R z)^2))+(1/(2*u))*((c i)⁻¹*P.powerTest H A (singlePower i 4) t a) := by
    have h := weighted_young_rank hu (hc i) (hH z) (a := R z) (b := |γ i|^2)
    rw [abs_of_nonneg (sq_nonneg (|γ i|)),←pow_mul] at h
    have he : P.powerTest H A (singlePower i 4) t a=H z*|γ i|^4 := by
      unfold powerTest
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [singlePower,hj]) (fun j => False.elim (j hi))]
      simp [singlePower,γ,z]
    rwa [he]
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (hH z)]
  calc
    _ ≤ H z * |R z| * (∑ i ∈ A,|γ i|^2) := by
      refine (mul_le_mul_of_nonneg_left hE (by positivity [hH z])).trans ((mul_one _).le.trans ?_)
      exact mul_le_mul_of_nonneg_left hProd (by positivity [hH z])
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hPay

abbrev rankMassTest (c : ℕ → P.MarkTree O → ℝ) (A : Labels) (B : P.MarkTree O) := ∑ i ∈ A,c i B

abbrev rankFourthTest (c : ℕ → P.MarkTree O → ℝ) (H : (O → Configuration n) → ℝ)
    (A : Labels) (B : P.MarkTree O) :=
  ∑ i ∈ A,(c i B)⁻¹*P.normalizedPower H A (singlePower i 4) B

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizedW_rank_young (hn : 0<n) (hα : P.alpha≠0)
    (H R : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1)
    {base B : P.MarkTree O} (hBase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    {A : Labels} (hA : A.card=2) (hReach : Reach P.rootIndex (tags marks A) base B)
    (b : Bool) (U : Labels) {u ζ : ℝ} (hu : 0<u) (hζ : ζ∈I) {q : ℕ} (hq : leaves P.rootIndex B ≤ q)
    (c : ℕ → P.MarkTree O → ℝ) (hc : ∀ i T, 0<c i T) :
    let Z := P.normalizer (O := O) 1
    |Z⁻¹*P.W (fun w => H w*R w) L b A U B ζ| ≤ partitionLoss P.scalarRate q*
      ((u/2)*(rankMassTest P c A B*P.originalSquare (base := base) H R) +
        (1/(2*u))*rankFourthTest P c H A B) := by
  let Z := P.normalizer (O := O) 1
  let f := fun w => H w*(R w)^2
  let d := rankMassTest P c A B
  let J (i : ℕ) (a : Assignment (Configuration (n+1)) (active (O := O) A)) :=
    (c i B)⁻¹*P.powerTest H A (singlePower i 4) B a
  let a₀ := fun (a : Assignment (Configuration (n+1)) (active (O := O) A)) => f (oldReadOn _ a)
  let G a := (u/2)*(d*a₀ a)+(1/(2*u))*(∑ i ∈ A,J i a)
  have hd : 0≤d := Finset.sum_nonneg fun i _ => (hc i B).le
  have hG (a : Assignment (Configuration (n+1)) (active (O := O) A)) : 0≤G a :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg hd (mul_nonneg (hH _) (sq_nonneg _))))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (inv_nonneg.mpr (hc i B).le) (P.powerTest_nonneg H hH A (singlePower i 4) B a)))
  have hTest : ∀ a, |P.markedJointTest (fun w => H w * R w) L b A U B a|≤G a :=
    P.abs_markedJointTest_rank H R hH L hL b hA U B hu (fun i => c i B) (fun i => hc i B)
  have hvalid := reach_valid hBase hReach
  have hBLive := hReach.live hLive
  have h₀ := P.one_jointValue_abs_le hTest ζ B
  have h₁ := P.jointValue_transfer_valid hn hα hvalid hBLive G hG hζ
  have hLoss : partitionLoss P.scalarRate (leaves P.rootIndex B)≤partitionLoss P.scalarRate q := by
    unfold partitionLoss
    apply Real.exp_le_exp.mpr
    gcongr
    exact P.scalarRate_nonneg
  have h₂ := mul_le_mul_of_nonneg_right hLoss (P.one_jointValue_nonneg hG 1 B)
  have h := h₀.trans (h₁.trans h₂)
  have hOld : P.jointValue (fun _ _ => 1) (active A) (fun a => f (oldReadOn _ a)) 1 B 0 =
      P.W f (fun _ => 1) false ∅ ∅ base 1 := P.jointValue_original hBase hReach f 1
  unfold G at h
  rw [P.jointValue_add,P.jointValue_const_mul,P.jointValue_const_mul,P.jointValue_const_mul,hOld,
    P.jointValue_finsetSum] at h
  have hJ (i : ℕ) : P.jointValue (fun _ _ => 1) (active A) (J i) 1 B 0 =
      (c i B)⁻¹*P.jointValue (fun _ _ => 1) (active A) (P.powerTest H A (singlePower i 4) B) 1 B 0 :=
    P.jointValue_const_mul ..
  simp_rw [hJ] at h
  have hZ : 0<Z := Cascade.rootNormalizer_pos _ _
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hZ.le)
  change |Z⁻¹ * _| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hZ.le)]
  refine hh.trans_eq ?_
  unfold rankFourthTest originalSquare
  have he : (∑ i ∈ A,(c i B)⁻¹*(Z⁻¹*P.jointValue (fun _ _ => 1) (active A)
      (P.powerTest H A (singlePower i 4) B) 1 B 0)) =
      Z⁻¹*(∑ i ∈ A,(c i B)⁻¹*P.jointValue (fun _ _ => 1) (active A)
        (P.powerTest H A (singlePower i 4) B) 1 B 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change _ = partitionLoss P.scalarRate q*((u/2)*(d*(Z⁻¹*P.W f (fun _ => 1) false ∅ ∅ base 1)) +
    (1/(2*u))*(∑ i ∈ A,(c i B)⁻¹*(Z⁻¹*P.jointValue (fun _ _ => 1) (active A)
      (P.powerTest H A (singlePower i 4) B) 1 B 0)))
  rw [he]
  ring

end SKRow.Schedule
end
end SKSharp.Heat
