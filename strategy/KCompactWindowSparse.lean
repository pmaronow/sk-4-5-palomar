module
public import KCompactWindowSupport
public import KCompactRunLinear
import all HeatCompactBound
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open private square_add_bound from HeatCompactBound

variable {X : Type}

private theorem window_edge_bound (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    {m C D : ℝ} (hν : ν.real univ ≤ m) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (I J : Set ClockLevel) (hJ : MeasurableSet J) (f : ClockLevel → ℝ)
    (hCb : ∀ q, q ∉ J → ‖f q‖ ≤ C) (hDb : ∀ q, ‖f q‖ ≤ D) :
    ‖∫ q in I,f q ∂ν‖ ≤ m*C+ν.real J*D := by
  let G (q : ClockLevel) := C+J.indicator (fun _ => D) q
  have hi : Integrable G (ν.restrict I) := (integrable_const C).add ((integrable_const D).indicator hJ)
  have h : ∀ q, ‖f q‖ ≤ G q := by
    intro q
    change ‖f q‖ ≤ C+J.indicator (fun _ => D) q
    by_cases hq : q∈J
    · rw [indicator_of_mem hq]
      exact (hDb q).trans (le_add_of_nonneg_left hC)
    · rw [indicator_of_notMem hq,add_zero]
      exact hCb q hq
  refine (norm_integral_le_of_norm_le hi (.of_forall h)).trans ?_
  have hM : (ν.restrict I).real univ ≤ m := by
    rw [measureReal_restrict_apply_univ]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans hν
  have hJm : ((ν.restrict I).restrict J).real univ ≤ ν.real J := by
    rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self J)
  change (∫ q in I,C+J.indicator (fun _ => D) q ∂ν) ≤ m*C+ν.real J*D
  rw [integral_add (integrable_const C) ((integrable_const D).indicator hJ),integral_indicator hJ,
    integral_const,integral_const,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hM hC) (mul_le_mul_of_nonneg_right hJm hD)

set_option maxHeartbeats 1200000 in
mutual
  theorem CompactTree.choose_window_bound (w : CompactWeights) [IsFiniteMeasure w.free]
      {b m C D : ℝ} (hw : w.Bounded b m) (hC : 0 ≤ C) (hD : 0 ≤ D)
      (x : X) (a : ClockLevel) (J : Set ClockLevel) (hJ : MeasurableSet J)
      (T : CompactTree X) (f : CompactTree X → ℝ)
      (hCb : ∀ U, U.size ≤ T.size+2 → U.windowForks J = T.windowForks J → ‖f U‖ ≤ C)
      (hDb : ∀ U, U.size ≤ T.size+2 → ‖f U‖ ≤ D) :
      ‖T.choose w x a f‖ ≤ (1+b+m)*(T.size:ℝ)^2*C+(T.size:ℝ)*w.free.real J*D := by
    cases T with
    | leaf A =>
      have hLeaf : ‖f (.leaf (x ::ₘ A))‖ ≤ C := hCb _ (by simp [CompactTree.size]) rfl
      have hsz (q : ClockLevel) : ((CompactTree.leaf A).branchAt q x).size ≤ (CompactTree.leaf A).size+2 := by
        norm_num [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]
      have hEdge := window_edge_bound w.free hw.free hC hD (Ioc a 1) J hJ
        (fun q => f ((CompactTree.leaf A).branchAt q x))
        (fun q hq => hCb _ (hsz q) (CompactTree.windowForks_branch J q x _ hq)) (fun q => hDb _ (hsz q))
      simp only [CompactTree.choose,CompactTree.size,Nat.cast_one,one_pow,mul_one,one_mul]
      exact ((norm_sub_le _ _).trans (add_le_add hLeaf hEdge)).trans
        (by nlinarith only [mul_nonneg hw.b_nonneg hC])
    | fork q cs =>
      let N : ℝ := cs.size
      let K := 1+b+m
      let P := w.free.real J
      have hK : 0 ≤ K := add_nonneg (add_nonneg zero_le_one hw.b_nonneg) hw.m_nonneg
      have hN : 0 ≤ N := Nat.cast_nonneg _
      have hL : (cs.length:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast cs.length_le_size
      have hCO : ‖CompactTree.chooseChildren w x q cs (fun ds => f (.fork q ds))‖ ≤ K*N^2*C+N*P*D := by
        apply CompactForest.choose_window_bound w hw hC hD x q J hJ cs
        · intro ds hs hd
          apply hCb _ _ (by simp only [CompactTree.windowForks,hd])
          simp only [CompactTree.size]
          omega
        · intro ds hs
          apply hDb
          simp only [CompactTree.size]
          omega
      have hBirth : ‖f (.fork q (.cons (CompactTree.twig x) cs))‖ ≤ C := by
        apply hCb
        · simp only [CompactTree.size,CompactForest.size,CompactTree.twig]
          omega
        · simp only [CompactTree.windowForks,CompactForest.windowForks,CompactTree.windowForks_twig,zero_add]
      have hsz (r : ClockLevel) : ((CompactTree.fork q cs).branchAt r x).size ≤ (CompactTree.fork q cs).size+2 := by
        simp only [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]
        omega
      have hEdge := window_edge_bound w.free hw.free hC hD (Ioo a q) J hJ
        (fun r => f ((CompactTree.fork q cs).branchAt r x))
        (fun r hr => hCb _ (hsz r) (CompactTree.windowForks_branch J r x _ hr)) (fun r => hDb _ (hsz r))
      have hc : ‖w.left q-(cs.length:ℝ)*w.right q‖ ≤ b+N*b := by
        refine (norm_sub_le _ _).trans (add_le_add (hw.left q) ?_)
        rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hL (hw.right q) (norm_nonneg _) hN
      have hm : ‖(w.left q-(cs.length:ℝ)*w.right q)*f (.fork q (.cons (CompactTree.twig x) cs))‖ ≤ (b+N*b)*C := by
        rw [norm_mul]
        exact mul_le_mul hc hBirth (norm_nonneg _) (add_nonneg hw.b_nonneg (mul_nonneg hN hw.b_nonneg))
      have hs : K*N^2+(b+N*b)+m ≤ K*(1+N)^2 := by
        dsimp only [K]
        nlinarith only [hN,hw.b_nonneg,hw.m_nonneg,mul_nonneg hN hw.b_nonneg,mul_nonneg hN hw.m_nonneg]
      simp only [CompactTree.choose,CompactTree.size,Nat.cast_add,Nat.cast_one]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hCO hm)) hEdge) |>.trans ?_
      change (K*N^2*C+N*P*D+(b+N*b)*C)+(m*C+P*D) ≤ K*(1+N)^2*C+(1+N)*P*D
      linarith only [mul_le_mul_of_nonneg_right hs hC]
  termination_by structural T

  theorem CompactForest.choose_window_bound (w : CompactWeights) [IsFiniteMeasure w.free]
      {b m C D : ℝ} (hw : w.Bounded b m) (hC : 0 ≤ C) (hD : 0 ≤ D)
      (x : X) (a : ClockLevel) (J : Set ClockLevel) (hJ : MeasurableSet J)
      (cs : CompactForest X) (f : CompactForest X → ℝ)
      (hCb : ∀ ds, ds.size ≤ cs.size+2 → ds.windowForks J = cs.windowForks J → ‖f ds‖ ≤ C)
      (hDb : ∀ ds, ds.size ≤ cs.size+2 → ‖f ds‖ ≤ D) :
      ‖CompactTree.chooseChildren w x a cs f‖ ≤ (1+b+m)*(cs.size:ℝ)^2*C+(cs.size:ℝ)*w.free.real J*D := by
    cases cs with
    | nil => simp [CompactTree.chooseChildren,CompactForest.size]
    | cons T ts =>
      have h₁ := CompactTree.choose_window_bound w hw hC hD x a J hJ T (fun U => f (.cons U ts))
        (fun U hU hw₁ => hCb _ (by simp only [CompactForest.size]; omega)
          (by simp only [CompactForest.windowForks,hw₁]))
        (fun U hU => hDb _ (by simp only [CompactForest.size]; omega))
      have h₂ := CompactForest.choose_window_bound w hw hC hD x a J hJ ts (fun us => f (.cons T us))
        (fun us hu hw₂ => hCb _ (by simp only [CompactForest.size]; omega)
          (by simp only [CompactForest.windowForks,hw₂]))
        (fun us hu => hDb _ (by simp only [CompactForest.size]; omega))
      simp only [CompactTree.chooseChildren,CompactForest.size,Nat.cast_add]
      refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      have h := square_add_bound (K := 1+b+m) (Nat.cast_nonneg (α := ℝ) T.size) (Nat.cast_nonneg (α := ℝ) ts.size)
        (by linarith only [hw.b_nonneg,hw.m_nonneg]) hC
      linarith only [h]
  termination_by structural cs
end

def compactRunSparseEnvelope (K C : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, m => K*(m:ℝ)^2*compactRunSparseEnvelope K C k (m+2)+
      (m:ℝ)*compactRunEnvelope K C k (m+2)

theorem compactRunSparseEnvelope_nonneg {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ k m, 0 ≤ compactRunSparseEnvelope K C k m
  | 0, _ => le_rfl
  | k+1, m => add_nonneg (mul_nonneg (mul_nonneg hK (sq_nonneg _))
      (compactRunSparseEnvelope_nonneg hK hC k (m+2)))
        (mul_nonneg (Nat.cast_nonneg _) (compactRunEnvelope_nonneg hK hC _ _))

set_option maxHeartbeats 1200000 in
theorem CompactTree.run_window_sparse_bound (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m D : ℝ} (hw : w.Bounded b m) (hD : 0 ≤ D) (a : ClockLevel)
    (J : Set ClockLevel) (hJ : MeasurableSet J) (xs : List X) (T : CompactTree X)
    (f : CompactTree X → ℝ) (hDb : ∀ U, ‖f U‖ ≤ D)
    (hzero : ∀ U, U.windowForks J = T.windowForks J → f U = 0) (k : ℕ) (hk : T.size ≤ k) :
    ‖T.run w a xs f‖ ≤ compactRunSparseEnvelope (1+b+m) D xs.length k*w.free.real J := by
  let K := 1+b+m
  let P := w.free.real J
  have hK : 0 ≤ K := add_nonneg (add_nonneg zero_le_one hw.b_nonneg) hw.m_nonneg
  have hP : 0 ≤ P := measureReal_nonneg
  induction xs generalizing T k with
  | nil => simp [CompactTree.run,compactRunSparseEnvelope,hzero T rfl]
  | cons x xs ih =>
    let B := compactRunSparseEnvelope K D xs.length (k+2)
    let C := compactRunEnvelope K D xs.length (k+2)
    have hB : 0 ≤ B := compactRunSparseEnvelope_nonneg hK hD _ _
    have hC : 0 ≤ C := compactRunEnvelope_nonneg hK hD _ _
    have h := T.choose_window_bound w hw (mul_nonneg hB hP) hC x a J hJ (fun U => U.run w a xs f)
      (fun U hU hwin => ih U (fun V hV => hzero V (hV.trans hwin)) (k+2) (by omega))
      (fun U hU => U.run_bound w hw hD a xs f hDb (k+2) (by omega))
    change ‖T.run w a (x::xs) f‖ ≤ (K*(k:ℝ)^2*B+(k:ℝ)*C)*P
    refine h.trans ?_
    change K*(T.size:ℝ)^2*(B*P)+(T.size:ℝ)*P*C ≤ (K*(k:ℝ)^2*B+(k:ℝ)*C)*P
    have h₁ : K*(T.size:ℝ)^2*(B*P) ≤ K*(k:ℝ)^2*(B*P) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) _) hK)
        (mul_nonneg hB hP)
    have h₂ : (T.size:ℝ)*P*C ≤ (k:ℝ)*P*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hP) hC
    calc
      _ ≤ K*(k:ℝ)^2*(B*P)+(k:ℝ)*P*C := add_le_add h₁ h₂
      _ = _ := by ring

end
end SKSharp.Heat
