module
public import HeatCompactChooseMeasure

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Classical

namespace SKSharp.Heat.TreeTests
noncomputable section

open CompactShape

variable {X : Type} {L : Type*} {l : Filter L} [l.IsCountablyGenerated]
variable {ν : Measure ClockLevel} [IsFiniteMeasure ν]

def addChoice (F : TreeTests l X) (hν : ∀ p, ν {p} = 0) (round : L → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p))
    (s : ℝ) (a : ClockLevel) (x : X) : TreeTests l X where
  grid k t := CompactTree.choose (.ofFree s (ν.map (round k))) x a t (F.grid k)
  limit t := CompactTree.choose (.ofFree s ν) x a t F.limit
  measurable k t := by
    let _ := ν.isFiniteMeasure_map (round k)
    let w := CompactWeights.ofFree s (ν.map (round k))
    let _ : IsFiniteMeasure w.free := by dsimp [w,CompactWeights.ofFree]; infer_instance
    let g (_ : Unit) := F.grid k
    have hg : TreeTestMeasurable g := fun u => (F.measurable k u).comp measurable_snd
    have h := choose_measurable w (CompactWeights.ofFree_left_measurable s _) (CompactWeights.ofFree_right_measurable s _) x t hg
    have hpair : Measurable (fun q : clocks t => ((), a, q)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact h.comp hpair
  bounded m := by
    let c := ν.real univ
    let b := ‖s‖+c
    have hc : 0 ≤ c := measureReal_nonneg
    have hb : 0 ≤ b := add_nonneg (norm_nonneg _) hc
    obtain ⟨C,hC,h⟩ := F.bounded (m+2)
    refine ⟨(1+b+c)*(m:ℝ)^2*C,by positivity,fun k t ht => ?_⟩
    let _ := ν.isFiniteMeasure_map (round k)
    let w := CompactWeights.ofFree s (ν.map (round k))
    let _ : IsFiniteMeasure w.free := by dsimp [w,CompactWeights.ofFree]; infer_instance
    have hv : (ν.map (round k)).real univ = c := by
      change (ν.map (round k) univ).toReal = (ν univ).toReal
      rw [Measure.map_apply (hr k) MeasurableSet.univ,preimage_univ]
    have hw : w.Bounded b c := by
      have hh := CompactWeights.ofFree_bounded s (ν.map (round k))
      rw [hv] at hh
      exact hh
    have ht' : (t.size:ℝ) ≤ m := by exact_mod_cast ht
    refine (CompactTree.choose_bound w hw hC x a t (F.grid k) (fun u hu => h k u (hu.trans (Nat.add_le_add_right ht 2)))).trans ?_
    have ht₂ : (t.size:ℝ)^2 ≤ (m:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht' _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ (by positivity)) hC
  converge t q Q hq := F.choose_converge hν round hr hrlim s x tendsto_const_nhds t hq

def runFamily (F : TreeTests l X) (hν : ∀ p, ν {p} = 0) (round : L → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p))
    (s : ℝ) (a : ClockLevel) : List X → TreeTests l X
  | [] => F
  | x::xs => (runFamily F hν round hr hrlim s a xs).addChoice hν round hr hrlim s a x

theorem runFamily_grid (F : TreeTests l X) (hν : ∀ p, ν {p} = 0) (round : L → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p))
    (s : ℝ) (a : ClockLevel) (xs : List X) (k : L) (t : CompactTree X) :
    (F.runFamily hν round hr hrlim s a xs).grid k t = CompactTree.run (.ofFree s (ν.map (round k))) a xs t (F.grid k) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [runFamily,addChoice,CompactTree.run]
    rw [funext ih]

theorem runFamily_limit (F : TreeTests l X) (hν : ∀ p, ν {p} = 0) (round : L → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p))
    (s : ℝ) (a : ClockLevel) (xs : List X) (t : CompactTree X) :
    (F.runFamily hν round hr hrlim s a xs).limit t = CompactTree.run (.ofFree s ν) a xs t F.limit := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [runFamily,addChoice,CompactTree.run]
    rw [funext ih]

theorem run_converge (F : TreeTests l X) (hν : ∀ p, ν {p} = 0) (round : L → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p))
    (s : ℝ) (a : ClockLevel) (xs : List X) (t : CompactShape X)
    {q : L → clocks t} {Q : clocks t} (hq : clockTendsto l t q Q) :
    Tendsto (fun k => CompactTree.run (.ofFree s (ν.map (round k))) a xs (realize t (q k)) (F.grid k)) l
      (𝓝 (CompactTree.run (.ofFree s ν) a xs (realize t Q) F.limit)) := by
  simpa only [runFamily_grid,runFamily_limit] using (F.runFamily hν round hr hrlim s a xs).converge t hq

end
end SKSharp.Heat.TreeTests
