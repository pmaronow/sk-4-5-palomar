module
public import LowerWindowDecompose

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open Finset

theorem rankLag_moment {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {Q : ℝ → Level} (hQ : Monotone Q) {u : ℝ} (hu : 0 < u) (j : ℕ) :
    (∫ ω, ((∫ z in (0:ℝ)..1, ‖x D (Q z) ω - x D (Q (z-u)) ω‖^2)/u)^(j+2) ∂law D) ≤
      (16*((j:ℝ)+2))^(j+2) := by
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let n := ⌈1/u⌉₊
  let f (z : ℝ) (ω : Point D) := ‖x D (Q z) ω - x D (Q (z-u)) ω‖^2
  have hf : Measurable (Function.uncurry f) := by
    have h₁ := (x_joint D).comp ((hQ.measurable.comp
      (measurable_fst (β := Point D))).prodMk measurable_snd)
    have h₂ := (x_joint D).comp ((hQ.measurable.comp
      ((measurable_fst (β := Point D)).sub_const u)).prodMk measurable_snd)
    exact (h₁.sub h₂).norm.pow_const 2
  have hb (z : ℝ) (ω : Point D) : f z ω ∈ Set.Icc 0 4 := by
    refine ⟨sq_nonneg _,?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (meanNorm D _ _) (meanNorm D _ _))) 2).trans_eq (by norm_num)
  have hn : 1 ≤ (n:ℝ)*u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have hmesh := LowerShiftGrid.phase_moment (P := law D) (a := 0) hf hb
    (h := 1) zero_lt_one hu n (j+2) hn (C := (16*((j:ℝ)+2))^(j+2))
  rw [zero_add (1:ℝ)] at hmesh
  apply hmesh
  intro θ _
  let q (i : ℕ) := Q (0+θ+(i:ℝ)*u-u)
  have hq : Monotone q := by
    intro i l hil
    have hil' : (i:ℝ) ≤ (l:ℝ) := by exact_mod_cast hil
    exact hQ (sub_le_sub_right (add_le_add_right (mul_le_mul_of_nonneg_right hil' hu.le) (0+θ)) _)
  obtain ⟨F,_,hM⟩ := martingale (D:=D) hN hρ
  let G : Filtration ℕ (inferInstance : MeasurableSpace (Point D)) := {
    seq := fun i => F (q i)
    mono' := fun _ _ hi => F.mono (hq hi)
    le' := fun i => F.le (q i)
  }
  let X (i : ℕ) (ω : Point D) := x D (q i) ω
  have hX : Martingale X G (law D) :=
    ⟨fun i => hM.stronglyAdapted (q i), fun _ _ hi => hM.condExp_ae_eq (hq hi)⟩
  have hB : ∀ i ω, ‖X i ω‖ ≤ 1 := fun _ _ => meanNorm D _ _
  have he (ω : Point D) : DiscreteSquare.energy X n ω =
      ∑ i ∈ range n, ‖x D (Q (0+θ+(i:ℝ)*u)) ω - x D (Q (0+θ+(i:ℝ)*u-u)) ω‖^2 := by
    unfold DiscreteSquare.energy X q
    apply Finset.sum_congr rfl
    intro i _
    have ha' : 0+θ+((i+1:ℕ):ℝ)*u-u = 0+θ+(i:ℝ)*u := by push_cast; ring
    rw [ha']
  have hm := LowerDoob.discreteSquare_terminal_le hX zero_le_one hB j n
  simp_rw [he] at hm
  have hEnd : (∫ ω, (‖X n ω‖^2)^(j+2) ∂law D) ≤ 1 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (integrable_const (1:ℝ)) (.of_forall fun ω => ?_)).trans_eq (by simp)
    exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hB n ω))
  exact hm.trans (mul_le_of_le_one_right (by positivity) hEnd)

end
end SKSharp.Path
