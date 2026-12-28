module
public import PathDraw
public import PathJensen

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {a b : Level}

abbrev Branch (D : Trial) := Point D × Configuration D.N
abbrev branchLaw (D : Trial) (a : Level) := law D ⊗ₘ draw D a

def read (D : Trial) (a : Level) (F : Branch D → ℝ) (ω : Point D) :=
  ∫ σ, F (ω,σ) ∂draw D a ω

lemma read_sum (D : Trial) (a : Level) (F : Branch D → ℝ) (ω : Point D) :
    read D a F ω = ∑ σ, weight D a σ ω * F (ω,σ) := by
  rw [read,integral_fintype Integrable.of_finite]
  rfl

lemma read_sub (D : Trial) (a : Level) (F G : Branch D → ℝ) :
    read D a (F-G) = read D a F - read D a G := by
  ext ω
  exact integral_sub Integrable.of_finite Integrable.of_finite

lemma read_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b)
    {F : Branch D → ℝ} (hf : ∀ σ, Measurable[past D b] (fun ω => F (ω,σ))) :
    StronglyMeasurable[past D b] (read D a F) := by
  let _ : MeasurableSpace (Point D) := past D b
  conv => arg 1; ext ω; rw [read_sum]
  exact (Finset.measurable_sum _ fun σ _ =>
    (((weight_known hN ht a σ).mono (pastMono D hab)).measurable.mul (hf σ))).stronglyMeasurable

lemma read_joint {T : Type*} [MeasurableSpace T] {t : T → Level} (ht : Measurable t)
    {F : T → Branch D → ℝ} (hf : ∀ σ, Measurable (fun z : T × Point D => F z.1 (z.2,σ))) :
    Measurable (fun z : T × Point D => read D (t z.1) (F z.1) z.2) := by
  simp_rw [read_sum]
  exact Finset.measurable_sum _ fun σ _ =>
    (((weight_meas D σ).comp ((ht.comp measurable_fst).prodMk measurable_snd)).mul (hf σ))

theorem redraw (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {F : Branch D → ℝ}
    (hm : ∀ σ, StronglyMeasurable[past D a] (fun ω => F (ω,σ)))
    (hb : ∀ σ, MemLp (fun ω => F (ω,σ)) ⊤ (law D)) :
    read D a F =ᵐ[law D] (law D)[fun ω => F (ω,ω.2)|past D a] := by
  let f := fun σ (ω : Point D) => F (ω,σ)
  let b := fun σ : Configuration D.N => ({σ} : Set _).indicator (1 : Configuration D.N → ℝ)
  let g := fun σ (ω : Point D) => b σ ω.2
  have hg (σ) : MemLp (g σ) ⊤ (law D) := by
    have h := (measurable_of_finite (b σ)).comp (measurable_sample D).snd
    refine MemLp.of_bound h.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    change ‖b σ ω.2‖ ≤ 1
    simp only [b,Set.indicator,Pi.one_apply]
    split <;> simp
  have he : (fun ω : Point D => F (ω,ω.2)) = ∑ σ, f σ * g σ := by
    ext ω
    simp only [f,g,b,Set.indicator,Finset.sum_apply,Pi.mul_apply,Pi.one_apply,
      mem_singleton_iff,mul_ite,mul_one,mul_zero]
    exact (Finset.sum_ite_eq_of_mem _ ω.2 (fun σ => F (ω,σ)) (Finset.mem_univ _)).symm
  have hi (σ) : Integrable (f σ * g σ) (law D) :=
    (Delay.bounded_mul (hb σ) (hg σ)).integrable le_top
  have hf (σ) : (law D)[f σ * g σ|past D a] =ᵐ[law D] (f σ * weight D a σ) := by
    refine (condExp_mul_of_stronglyMeasurable_left (hm σ) (hi σ)
      ((hg σ).integrable le_top)).trans ?_
    filter_upwards [draw_cond hN ht a (b σ)] with ω hω
    simp only [Pi.mul_apply,g,← hω]
    rw [show (∫ τ, b σ τ ∂draw D a ω) = weight D a σ ω from
      integral_indicator_one (measurableSet_singleton _)]
  rw [he]
  refine Filter.EventuallyEq.symm ((condExp_finsetSum (fun σ _ => hi σ) _).trans ?_)
  filter_upwards [ae_all_iff.mpr hf] with ω hω
  rw [Finset.sum_apply,read_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact (hω σ).trans (mul_comm _ _)

end
end SKSharp.Path
