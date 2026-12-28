module
public import LowerPathBasics
public import LowerPhaseMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset SKUpper QuantitativePaper

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

def lagSquare (D : Trial) (u z : ℝ) (ω : Point D) : ℝ :=
  ‖realPath D (z-u) ω-realPath D (z-2*u) ω‖^2

theorem lagSquare_measurable (D : Trial) (u : ℝ) :
    Measurable (Function.uncurry (lagSquare D u)) := by
  have h (c : ℝ) : Measurable (fun p : ℝ × Point D => realPath D (p.1-c) p.2) := by
    have hm : Measurable (fun p : ℝ × Point D => (p.1-c,p.2)) :=
      (measurable_fst.sub_const c).prodMk measurable_snd
    simpa only [Function.comp_def,Function.uncurry] using (realPath_measurable D).comp hm
  change Measurable (fun z : ℝ × Point D =>
    ‖realPath D (z.1-u) z.2-realPath D (z.1-2*u) z.2‖^2)
  exact ((h u).sub (h (2*u))).norm.pow_const 2

theorem lagSquare_continuous (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (u : ℝ) (ω : Point D) : Continuous (fun z => lagSquare D u z ω) :=
  (((realPath_continuous D hN hρ ω).comp (continuous_id.sub continuous_const)).sub
    ((realPath_continuous D hN hρ ω).comp (continuous_id.sub continuous_const))).norm.pow 2

theorem lagSquare_bounds (D : Trial) (u z : ℝ) (ω : Point D) :
    lagSquare D u z ω ∈ Set.Icc 0 4 := by
  refine ⟨sq_nonneg _,?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (realPath_norm D _ _) (realPath_norm D _ _))) 2).trans_eq (by norm_num)

theorem lagSquareWindow (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a h u : ℝ} (hh : 0 < h) (hu : 0 < u) (n j : ℕ) (hn : h ≤ (n:ℝ)*u)
    {C : ℝ}
    (hEnd : ∀ θ ∈ Ioc (0:ℝ) u,
      (∫ ω, (‖realPath D (a+θ+(n:ℝ)*u-2*u) ω‖^2)^(j+2) ∂law D) ≤ C) :
    (∫ ω, ((∫ z in a..a+h, lagSquare D u z ω)/u)^(j+2) ∂law D) ≤
      (16*((j:ℝ)+2))^(j+2)*C := by
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  refine LowerShiftGrid.phase_moment (P := law D) (a := a) (lagSquare_measurable D u)
    (lagSquare_bounds D u) hh hu n (j+2) hn ?_
  intro θ hθ
  let q (i : ℕ) := projIcc 0 1 zero_le_one (a+θ+(i:ℝ)*u-2*u)
  have hq : Monotone q := by
    intro i l hil
    apply monotone_projIcc
    have hil' : (i:ℝ) ≤ (l:ℝ) := by exact_mod_cast hil
    exact sub_le_sub_right (add_le_add_right (mul_le_mul_of_nonneg_right hil' hu.le) (a+θ)) _
  obtain ⟨F,_,hM⟩ := martingale (D:=D) hN hρ
  let G : Filtration ℕ (inferInstance : MeasurableSpace (Point D)) := {
    seq := fun i => F (q i)
    mono' := fun _ _ hi => F.mono (hq hi)
    le' := fun i => F.le (q i)
  }
  let X (i : ℕ) (ω : Point D) := realPath D (a+θ+(i:ℝ)*u-2*u) ω
  have hX : Martingale X G (law D) :=
    ⟨fun i => hM.stronglyAdapted (q i), fun _ _ hi => hM.condExp_ae_eq (hq hi)⟩
  have hB : ∀ i ω, ‖X i ω‖ ≤ 1 := fun _ _ => realPath_norm D _ _
  have he (ω : Point D) : DiscreteSquare.energy X n ω =
      ∑ i ∈ range n, lagSquare D u (a+θ+(i:ℝ)*u) ω := by
    unfold DiscreteSquare.energy lagSquare X
    apply Finset.sum_congr rfl
    intro i _
    have ha' : a+θ+((i+1:ℕ):ℝ)*u-2*u = a+θ+(i:ℝ)*u-u := by push_cast; ring
    rw [ha']
  have hm := LowerDoob.discreteSquare_terminal_le hX zero_le_one hB j n
  simp_rw [he] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (hEnd θ hθ) (by positivity))

end
end SKSharp.Path
