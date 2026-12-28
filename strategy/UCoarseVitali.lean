module
public import UWindowPrepared
public import Mathlib.MeasureTheory.Covering.Vitali

@[expose] public section

open MeasureTheory Set Metric SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def coarseDiscard (s : Finset (ℝ × ℝ)) : Set ℝ :=
  ⋃ p ∈ s, closedBall p.1 (5*p.2)

theorem coarseDiscard_closed (s : Finset (ℝ × ℝ)) : IsClosed (coarseDiscard s) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closedBall

set_option maxHeartbeats 1200000 in
theorem coarse_discard (μ : Measure ℝ) [IsFiniteMeasure μ] {K H : ℝ} (hK : 0 < K) (hH : 0 < H) :
    ∃ s : Finset (ℝ×ℝ),
      (∀ p ∈ s, H ≤ 2*p.2) ∧
      (s.card:ℝ)*(K*H) ≤ μ.real univ ∧
      (∑ p ∈ s, 10*p.2) ≤ 5*(μ.real univ/K) ∧
      ∀ x ∉ coarseDiscard s, ∀ a b : ℝ, x ∈ Icc a b →
        μ.real (Icc a b) ≤ K*(b-a+H) := by
  classical
  let B := fun p : ℝ×ℝ => closedBall p.1 p.2
  let T := {p : ℝ×ℝ | H ≤ 2*p.2 ∧ K*(2*p.2) < μ.real (B p)}
  have hR (p : ℝ×ℝ) (hp : p ∈ T) : p.2 ≤ μ.real univ/(2*K) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*K)).mpr
    have hA := hp.2.le.trans (measureReal_mono (subset_univ _))
    linarith only [hA]
  obtain ⟨U,hUT,hUD,hUC⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall T
    Prod.fst Prod.snd (μ.real univ/(2*K)) hR 5 (by norm_num)
  have hSum (s : Finset (ℝ×ℝ)) (hs : (s:Set (ℝ×ℝ)) ⊆ U) :
      (s.card:ℝ)*(K*H) ≤ μ.real univ ∧ K*(∑ p ∈ s, 2*p.2) ≤ μ.real univ := by
    have hu : ∑ p ∈ s, μ.real (B p) ≤ μ.real univ :=
      sum_measureReal_le_measureReal_univ (fun _ _ => isClosed_closedBall.measurableSet)
        (fun _ hp _ hq hne => hUD (hs hp) (hs hq) hne)
    constructor
    · calc
        _ = ∑ _p ∈ s, K*H := by simp only [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun p hp =>
          (mul_le_mul_of_nonneg_left (hUT (hs hp)).1 hK.le).trans (hUT (hs hp)).2.le)
        _ ≤ _ := hu
    · rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun p hp => (hUT (hs hp)).2.le).trans hu
  have hU : U.Finite := by
    by_contra hInf
    have hItems (j : ℕ) : ∃ s : Finset (ℝ×ℝ), (s:Set (ℝ×ℝ)) ⊆ U ∧ s.card = j := by
      induction j with
      | zero => exact ⟨∅,by simp,rfl⟩
      | succ j ih =>
        obtain ⟨s,hs,hsj⟩ := ih
        obtain ⟨b,hBU,hBS⟩ := Set.Infinite.exists_notMem_finset hInf s
        exact ⟨insert b s,by rw [Finset.coe_insert]; exact insert_subset_iff.mpr ⟨hBU,hs⟩,
          by rw [Finset.card_insert_of_notMem hBS,hsj]⟩
    obtain ⟨j,hj⟩ := exists_nat_gt (μ.real univ/(K*H))
    obtain ⟨s,hs,hsj⟩ := hItems j
    have h := (hSum s hs).1
    rw [hsj] at h
    exact hj.not_ge ((le_div_iff₀ (mul_pos hK hH)).mpr h)
  let s := hU.toFinset
  have hSet : (s:Set (ℝ×ℝ)) = U := hU.coe_toFinset
  have hS := hSum s hSet.le
  refine ⟨s,fun p hp => (hUT (hSet.le hp)).1,hS.1,?_,?_⟩
  · have hL : (∑ p ∈ s, 2*p.2) ≤ μ.real univ/K := by
      apply (le_div_iff₀ hK).mpr
      rw [mul_comm]
      exact hS.2
    calc
      _ = 5*(∑ p ∈ s, 2*p.2) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)
  · intro x hx a b hxab
    have hLarge (a b : ℝ) (hh : H ≤ b-a) (hxmem : x ∈ Icc a b) : μ.real (Icc a b) ≤ K*(b-a) := by
      by_contra! hbad
      let p := ((a+b)/2,(b-a)/2)
      have he : B p = Icc a b := by
        change closedBall p.1 p.2 = Icc a b
        rw [Real.closedBall_eq_Icc]
        congr 1 <;> dsimp [p] <;> ring
      have hpT : p ∈ T := by
        refine ⟨by dsimp [p]; linarith only [hh],?_⟩
        rw [he]
        exact (by dsimp [p]; linarith only [hbad])
      obtain ⟨q,hq,hSub⟩ := hUC p hpT
      have hMem : x ∈ B p := by rwa [he]
      exact hx (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hSet.ge hq,hSub hMem⟩⟩)
    by_cases hb : H ≤ b-a
    · exact (hLarge a b hb hxab).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH.le) hK.le)
    · have hS' : Icc a b ⊆ Icc a (a+H) := Icc_subset_Icc le_rfl (by linarith only [lt_of_not_ge hb])
      have hBig := hLarge a (a+H) (by linarith) (hS' hxab)
      refine (measureReal_mono hS').trans (hBig.trans ?_)
      apply mul_le_mul_of_nonneg_left _ hK.le
      linarith only [hxab.1,hxab.2]

end
end SKSharp.UpperFlank
