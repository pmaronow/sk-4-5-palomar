module
public import HeatSKInsertion
public import HeatSKCovariance

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open FourPapersCommon QuantitativePaper Signed

variable {n k : ℕ} (P : Schedule n k) {X : Type}

def rootValue (obs : X → Configuration (n+1) → ℝ) (t : ℝ) (A : Tree X P.rootIndex)
    (H : FiniteStateField (Configuration (n+1))) : ℝ :=
  (P.actualCascade obs t).value P.depth (P.mass P.rootIndex) (A ::ₘ 0) H

theorem rootValue_eq_average (obs : X → Configuration (n+1) → ℝ) (t : ℝ) (A : Tree X P.rootIndex)
    (H : FiniteStateField (Configuration (n+1))) :
    P.rootValue obs t A H = average ((P.actualCascade obs t).edge P.rootIndex)
      ((P.actualCascade obs t).value P.rootIndex (P.mass P.rootIndex) A) H := by
  unfold rootValue
  rw [Cascade.value_succ,node_cons,node_empty]
  change _ * Real.exp ((P.mass P.rootIndex-P.mass P.rootIndex)*_) = _
  rw [sub_self,zero_mul,Real.exp_zero,mul_one]
  rfl

def rootPairValue (obs : X → Configuration (n+1) → ℝ) (t : ℝ) (x y : X)
    (B : Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1)))
    (σ τ : Configuration (n+1)) : ℝ :=
  (P.actualCascade obs t).pairValue x y σ τ P.depth (P.mass P.rootIndex) (B ::ₘ 0) H

def rootRateTest (obs : X → Configuration (n+1) → ℝ) (t : ℝ) (x y : X)
    (B : Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1))) : ℝ :=
  let j := pairHeight x y P.rootIndex B
  if j = 0 then 0 else ∑ σ, ∑ τ,
    (lastProduct σ τ/2)*(P.fieldDifference j+P.alpha*overlap n (restConfiguration σ) (restConfiguration τ)) *
      P.rootPairValue obs t x y B H σ τ

theorem root_labels (B : Tree X P.rootIndex) : labels P.depth (B ::ₘ 0) = labels P.rootIndex B := by
  simp only [labels,cons_bind,zero_bind,add_zero]

theorem root_insertion_contraction (obs : X → Configuration (n+1) → ℝ) (t : ℝ) {x y : X} (hxy : x ≠ y)
    (B : Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1))) (hn : 0 < n)
    (hx : (labels P.rootIndex B).count x = 1) (hy : (labels P.rootIndex B).count y = 1) :
    P.insertionTerm obs t x y P.depth (P.mass P.rootIndex) (B ::ₘ 0) H = P.rootRateTest obs t x y B H := by
  obtain ⟨j,hj⟩ := pairAt_exists P.rootIndex B hx hy
  have hroot : PairAt x y P.depth (B ::ₘ 0) j := .common B 0 hj (fun _ hm => (notMem_zero _ hm).elim)
  let d := P.actualCascade obs t
  let A : Tree X P.depth := B ::ₘ 0
  let u := P.mass P.rootIndex
  have hxA : (labels P.depth A).count x = 1 := by change (labels P.depth (B ::ₘ 0)).count x = 1; rw [P.root_labels,hx]
  have hyA : (labels P.depth A).count y = 1 := by change (labels P.depth (B ::ₘ 0)).count y = 1; rw [P.root_labels,hy]
  let coef (i : Coord (n+1)) := ∑ m ∈ Finset.Ico j P.depth, P.halfVariance i m
  let test (σ τ : Configuration (n+1)) := P.rootPairValue obs t x y B H σ τ
  have hswap : (∑ i : Coord (n+1), coef i * (∑ σ, ∑ τ, feature i σ*feature i τ*test σ τ)) =
      ∑ σ, ∑ τ, (∑ i : Coord (n+1), coef i*feature i σ*feature i τ)*test σ τ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hstate (i : Coord (n+1)) :
      ((d.changeMark x (feature i)).changeMark y (feature i)).value P.depth u A H =
      ∑ σ, ∑ τ, feature i σ*feature i τ*test σ τ :=
    d.value_change_pair_stateSum hxy (feature i) (feature i) P.depth u A hxA hyA H
  have hmain : P.insertionTerm obs t x y P.depth u A H =
      ∑ σ, ∑ τ, (∑ i : Coord (n+1), coef i*feature i σ*feature i τ)*test σ τ := by
    refine Eq.trans ?_ hswap
    unfold insertionTerm
    apply Finset.sum_congr rfl
    intro i _
    have hv : commonRate x y (P.halfVariance i) P.depth A = coef i := hroot.commonRate_eq _
    change commonRate x y (P.halfVariance i) P.depth A *
      ((d.changeMark x (feature i)).changeMark y (feature i)).value P.depth u A H = _
    rw [hv,hstate]
  rw [hmain]
  unfold rootRateTest
  rw [hj.pairHeight_eq]
  by_cases hdiag : j=0
  · rw [ite_eq_left hdiag]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
    by_cases hστ : σ=τ
    · subst τ
      simp only [coef,halfVariance,hdiag,P.covariance_diagonal hn,zero_mul]
    · have hz : test σ τ = 0 := d.pairValue_coincident_ne hxy hστ hroot hdiag u H
      rw [hz,mul_zero]
  · rw [ite_eq_right hdiag]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [show (∑ i : Coord (n+1), coef i*feature i σ*feature i τ) = _ from
      P.covariance_contraction hj.le hn σ τ]

set_option maxHeartbeats 1100000 in
theorem root_derivative (obs : X → Configuration (n+1) → ℝ) {x y : X} (hxy : x ≠ y)
    (A : Tree X P.rootIndex) (hn : 0 < n) (hx : x ∉ labels P.rootIndex A) (hy : y ∉ labels P.rootIndex A)
    (H : FiniteStateField (Configuration (n+1))) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun q => P.rootValue obs q A H)
      (many P.mass P.rootIndex (P.mass P.rootIndex) [x,y] A
        (fun B => P.rootRateTest obs t x y B H)) (Icc 0 1) t := by
  have hd := P.value_derivative_insert obs hxy P.depth (P.mass P.rootIndex) (A ::ₘ 0)
    (fun h => by change k+3=0 at h; omega) (P.root_labels A ▸ hx) (P.root_labels A ▸ hy) H ht
  rw [many_singleton_root] at hd
  apply hd.congr_deriv
  apply many_labels
  intro B hB
  have hxB : (labels P.rootIndex B).count x = 1 := by
    rw [hB]
    change ((x ::ₘ y ::ₘ 0)+labels P.rootIndex A).count x = 1
    simp [hxy,count_eq_zero.mpr hx]
  have hyB : (labels P.rootIndex B).count y = 1 := by
    rw [hB]
    change ((x ::ₘ y ::ₘ 0)+labels P.rootIndex A).count y = 1
    simp [hxy.symm,count_eq_zero.mpr hy]
  exact P.root_insertion_contraction obs t hxy B H hn hxB hyB

def centeredRootTest (obs : X → Configuration (n+1) → ℝ) (g : ℝ → ℝ) (t : ℝ) (x y : X)
    (B : Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1))) : ℝ :=
  let j := pairHeight x y P.rootIndex B
  if j = 0 then 0 else ∑ σ, ∑ τ,
    lastProduct σ τ*(overlap n (restConfiguration σ) (restConfiguration τ)-g (P.level j)) *
      P.rootPairValue obs t x y B H σ τ

theorem centeredRootTest_eq (obs : X → Configuration (n+1) → ℝ) (g : ℝ → ℝ) (t : ℝ) (x y : X)
    (B : Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1)))
    (hg : let j := pairHeight x y P.rootIndex B; j ≠ 0 → P.scalarRate*P.clock (P.level j) =
      P.fieldRate*P.level j+P.alpha*g (P.level j)) :
    P.rootRateTest obs t x y B H = (P.alpha/2)*P.centeredRootTest obs g t x y B H := by
  let j := pairHeight x y P.rootIndex B
  change j ≠ 0 → _ at hg
  by_cases hj : j=0
  · simp [rootRateTest,centeredRootTest,show pairHeight x y P.rootIndex B = 0 from hj]
  · have hj' : pairHeight x y P.rootIndex B ≠ 0 := hj
    simp only [rootRateTest,centeredRootTest,ite_eq_right hj',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [fieldDifference,hg hj]
    ring

theorem root_derivative_centered (obs : X → Configuration (n+1) → ℝ) (g : ℝ → ℝ) {x y : X} (hxy : x ≠ y)
    (A : Tree X P.rootIndex) (hn : 0 < n) (hx : x ∉ labels P.rootIndex A) (hy : y ∉ labels P.rootIndex A)
    (hs : Supported (many P.mass P.rootIndex (P.mass P.rootIndex) [x,y] A) (fun B =>
      let j := pairHeight x y P.rootIndex B
      j ≠ 0 → P.scalarRate*P.clock (P.level j) = P.fieldRate*P.level j+P.alpha*g (P.level j)))
    (H : FiniteStateField (Configuration (n+1))) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun q => P.rootValue obs q A H)
      ((P.alpha/2)*many P.mass P.rootIndex (P.mass P.rootIndex) [x,y] A
        (fun B => P.centeredRootTest obs g t x y B H)) (Icc 0 1) t := by
  apply (P.root_derivative obs hxy A hn hx hy H ht).congr_deriv
  rw [← (finite_many_pair P.mass x y P.rootIndex (P.mass P.rootIndex) A).mul]
  apply hs
  exact fun B hB => P.centeredRootTest_eq obs g t x y B H hB

end
end SKSharp.Heat.SKRow.Schedule
