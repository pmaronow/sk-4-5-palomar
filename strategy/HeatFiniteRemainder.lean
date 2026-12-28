module
public import HeatFiniteEnvelope

@[expose] public section

open Set Multiset
open scoped BigOperators Classical Nat

noncomputable section

namespace SKSharp.Cavity.Marked

open Signed

def scale {T : Type} (D : Marked T) (c : ℝ) : Marked T where
  K := D.K
  base := D.base
  valid := D.valid
  m := D.m
  W b A U t x := c * D.W b A U t x
  start := D.start
  next := D.next
  norm := D.norm
  factor A t ht b U hu := by rw [D.factor A t ht b U hu]; ring
  heat A t ht b U hu i hi x hx := by
    change HasDerivWithinAt (fun y => c * D.W b A U t y)
      (D.K.add i t (fun u => c*D.W b (insert i A) (insert i U) u x)) I x
    rw [(D.K.fin i t).mul]
    exact (D.heat A t ht b U hu i hi x hx).const_mul c

end SKSharp.Cavity.Marked

namespace SKSharp.Heat.SKRow.Schedule

open QuantitativePaper Signed MarkedNames Cavity

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

theorem mass_succ_le (i : ℕ) : P.mass (i+1) ≤ P.mass i := by
  cases i with
  | zero =>
    change vectorRootInterpolationMass P.scheme P.floor 0 ≤ 1
    rw [vectorRootInterpolationMass,ite_eq_left (by omega : 0 < k+1),Nat.sub_zero,P.scheme.m_top]
  | succ j => exact vectorRootInterpolationMass_antitone P.scheme P.floor P.floor_le (Nat.le_succ _)

theorem signedGrid : Grid P.mass P.rootIndex (P.mass P.rootIndex) where
  terminal := rfl
  positive i := (P.mass_pos i).le
  smaller := P.mass_succ_le
  hw := by change P.mass ((k+1)+1) ≤ P.mass (k+2-1); rw [show k+2-1=k+1 by omega]; exact P.mass_succ_le _
  h₀ := by intro h; change k+2=0 at h; omega
  hw' := (P.mass_pos _).le

def partitionLoss (d : ℝ) (k : ℕ) : ℝ := Real.exp (d*(2*((k:ℝ)+2))^2)

theorem normalizer_le (hn : 0 < n) (hα : P.alpha ≠ 0) (t : P.MarkTree O)
    (ht : valid P.rootIndex ∅ t) (hLive : Live P.rootIndex t) {ζ : ℝ} (hζ : ζ ∈ I) :
    P.normalizer (O := O) ζ ≤ partitionLoss P.scalarRate (leaves P.rootIndex t) * P.normalizer (O := O) 1 := by
  have hH (x : ℝ) (hx : x ∈ I) := P.W_heat (fun (_ : O → Configuration n) => 1)
    (fun (_ : O → Bool) => 1) hn hα false ht (Finset.empty_subset _) (show (0:ℕ) ∉ (∅ : Labels) by simp) hx
  have hs : insert (0:ℕ) (∅:Labels) = {0} := by simp
  have hw : P.W (fun _ => 1) (fun _ => 1) false ∅ ∅ t = fun x => P.normalizer (O := O) x :=
    funext (P.W_one_partition t ht)
  rw [hw] at hH
  simp only [hs] at hH
  refine Cavity.transfer P.signedGrid hLive (l := marks (O := O) 0) (F := fun x => P.normalizer (O := O) x) (by rfl) P.scalarRate_nonneg
    (fun x _ => (Cascade.rootNormalizer_pos _ _).le) hH ?_ hζ
  intro x hx u hu
  have hvalid : valid P.rootIndex ({0} : Labels) u := by
    apply MarkedNames.reach_valid ht
    simpa [Cavity.tags] using hu
  have h := P.abs_W_envelope (fun _ => 1) (fun _ => 1) zero_le_one le_rfl
    (fun _ => by simp) (fun _ => by simp) hn hα false hvalid x (U := ({0} : Labels))
  simpa using h

theorem normalized_W_envelope (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (hn : 0 < n) (hα : P.alpha ≠ 0) (base : P.MarkTree O)
    (hbase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    (b : Bool) (A U : Labels) (t : P.MarkTree O) (ht : valid P.rootIndex A t) {ζ : ℝ} (hζ : ζ ∈ I) :
    |(P.normalizer (O := O) 1)⁻¹ * P.W F L b A U t ζ| ≤
      C*G*P.scalarRate^A.card * partitionLoss P.scalarRate (leaves P.rootIndex base) := by
  let Z := P.normalizer (O := O) 1
  have hZ : 0 < Z := Cascade.rootNormalizer_pos _ _
  change |Z⁻¹ * _| ≤ _
  rw [abs_mul,abs_inv,abs_of_pos hZ]
  calc
    _ ≤ Z⁻¹*((C*G*P.scalarRate^A.card)*P.normalizer (O := O) ζ) :=
      mul_le_mul_of_nonneg_left (P.abs_W_envelope F L hC hG hF hL hn hα b ht ζ) (inv_nonneg.mpr hZ.le)
    _ ≤ Z⁻¹*((C*G*P.scalarRate^A.card)*(partitionLoss P.scalarRate (leaves P.rootIndex base)*Z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.normalizer_le hn hα base hbase hLive hζ)
        (mul_nonneg (mul_nonneg hC (zero_le_one.trans hG)) (pow_nonneg P.scalarRate_nonneg _))) (inv_nonneg.mpr hZ.le)
    _ = _ := by field_simp [hZ.ne']

def uniformRemainder (m ℓ : ℕ) (d C G : ℝ) : ℝ :=
  (m+2:ℝ) * ((2:ℝ)^((m+2)^2) * G *
    (C*G*d^(m+1) * partitionLoss d ℓ) * (2*((ℓ:ℝ)+2*(m+1:ℝ)))^(2*(m+1)))

def finiteMarkedNormalized (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hn : 0 < n) (hα : P.alpha ≠ 0) (base : P.MarkTree O) (hbase : valid P.rootIndex ∅ base) :
    Marked (P.MarkTree O) :=
  (P.finiteMarked F L hn hα base hbase).scale (P.normalizer (O := O) 1)⁻¹

theorem finiteNormalizedExpansion (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (hn : 0 < n) (hα : P.alpha ≠ 0) (base : P.MarkTree O)
    (hbase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    (pool : Labels) (m : ℕ) (hm : m+1 ≤ pool.card) :
    let D := P.finiteMarkedNormalized F L hn hα base hbase
    |D.W true ∅ ∅ base 1 - ∑ j ∈ Finset.range (m+1),
       poolAverage pool j (fun S => D.K.apply S base
         (fun t => cumulant (D.m t) S * D.W false S ∅ t 1)) / (j ! : ℝ)| ≤
       uniformRemainder m (leaves P.rootIndex base) P.scalarRate C G := by
  let D := P.finiteMarkedNormalized F L hn hα base hbase
  let R : ℝ := 2*((leaves P.rootIndex base:ℝ)+2*(m+1:ℝ))
  let c : ℝ := (2:ℝ)^((m+2)^2) * G
  let z := C*G*P.scalarRate^(m+1) * partitionLoss P.scalarRate (leaves P.rootIndex base)
  let B := c*z*R^(2*(m+1))
  have hG₀ := zero_le_one.trans hG
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hz : 0 ≤ z := by dsimp [z,partitionLoss]; positivity [P.scalarRate_nonneg]
  have hc : 1 ≤ c := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hG
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (zero_le_one.trans hc) hz) (pow_nonneg hR _)
  have hWeight (A : Labels) (hA : A.card=m+1) (b : Bool) (U : Labels) (t : P.MarkTree O)
      (ht : valid P.rootIndex A t) (x : ℝ) (hx : x ∈ I) : |D.W b A U t x| ≤ z := by
    dsimp [D,finiteMarkedNormalized,Marked.scale,finiteMarked]
    have h := P.normalized_W_envelope F L hC hG hF hL hn hα base hbase hLive b A U t ht hx
    rwa [hA] at h
  have hSigned (A : Labels) (hA : A.card=m+1) (f : P.MarkTree O → ℝ)
      (hf : ∀ t, Reach P.rootIndex (tags marks A) base t → |f t| ≤ c*z) :
      |D.K.apply A base f| ≤ B := by
    have hK : D.K = Cavity.Kernel.ofChoices P.mass P.rootIndex (P.mass P.rootIndex) (marks (O := O)) := rfl
    rw [hK,Cavity.apply_choices]
    have he : (tags (marks (O := O)) A).length = 2*(m+1) := by rw [tags_len (fun _ => rfl),hA]
    have hRad : 2*((leaves P.rootIndex base : ℝ)+((tags (marks (O := O)) A).length:ℝ)) ≤ R := by
      rw [he]; push_cast; exact le_rfl
    have hu := P.signedGrid.uniform hLive (mul_nonneg (zero_le_one.trans hc) hz) hRad hf
    rwa [he] at hu
  apply (D.expansion pool m hm B (fun _ => B) ?_ ?_).trans (factorial_budget m hB)
  · intro A hA x hx
    apply hSigned A hA
    intro t ht
    exact (hWeight A hA true A t (reach_valid hbase ht) x hx).trans (le_mul_of_one_le_left hz hc)
  · intro S V hDisj hCard x hx
    have hA : (S ∪ V).card = m+1 := (Finset.card_union_of_disjoint hDisj).trans hCard
    unfold Marked.C
    apply hSigned _ hA
    intro t ht
    have hv := reach_valid hbase ht
    have hW := hWeight (S ∪ V) hA false V t hv x hx
    have hc' : |cumulant (D.m t) S| ≤ c := by
      have hcS : S.card ≤ m+1 := by rw [← hA]; exact Finset.card_le_card Finset.subset_union_left
      have he := Cavity.abs_cumulant_le (D.m t) hG₀ (A := S)
        (fun U _ => P.abs_scalarMoment_bound L hG hL true (U := U) hv)
        (fun U _ => P.abs_scalarMoment_false L (U := U) hv)
      refine he.trans ?_
      dsimp [c]
      rw [mul_comm G]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.pow_le_pow_left (by omega) 2)) hG₀
    rw [abs_mul]
    exact mul_le_mul hc' hW (abs_nonneg _) (zero_le_one.trans hc)

end SKSharp.Heat.SKRow.Schedule
end
