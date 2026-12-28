module
public import SitesPrices

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

lemma abs_delta (hn : 0 < n) (a : Fin 4 → O) (w : O → Configuration n) : |delta a w| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_overlap_le_one hn _ _) (abs_overlap_le_one hn _ _)).trans_eq
    (by norm_num))

def spinPrice (n : ℕ) (β : ℝ) := (4+2*β^2)/(n+1:ℝ)

lemma spinPrice_nonneg : 0 ≤ spinPrice n Q.beta := by unfold spinPrice; positivity

theorem delta_error (a : Fin 4 → O) (w : O → Configuration (n+1)) :
    errorTest Q (delta a) (delta a) w ≤ spinPrice n Q.beta := by
  have h := SKRow.restOverlap_difference_error Q.n_pos (w (a 0)) (w (a 3)) (w (a 2))
  have hα := Q.alpha_pos
  refine (add_le_add h (mul_le_mul (div_le_div_of_nonneg_right (alpha_le Q)
    (show (0:ℝ) ≤ n+1 by positivity)) (abs_delta (by omega) a w) (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold spinPrice
  ring

lemma original_mono (T : CompactTree (Name O)) {F G : (O → Configuration (n+1)) → ℝ}
    (he : ∀ w, F w ≤ G w) :
    original Q μ F T ≤ original Q μ G T := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration (n+1)) t
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  exact integral_mono Integrable.of_finite Integrable.of_finite (fun _ => he _)

lemma original_affine (T : CompactTree (Name O)) (F : (O → Configuration (n+1)) → ℝ) (B C : ℝ) :
    original Q μ (fun z => B*(C+F z)) T = B*(C+original Q μ F T) := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration (n+1)) t
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  unfold original endpointValue
  dsimp only
  rw [integral_const_mul,integral_add (integrable_const _) Integrable.of_finite,integral_const,
    probReal_univ,one_smul]

theorem delta_cost (a : Fin 4 → O) (T : CompactTree (Name O)) :
    siteError Q μ (delta a) (delta a) T ≤ spinPrice n Q.beta := by
  refine (original_mono Q μ T (G := fun _ => spinPrice n Q.beta) (delta_error Q a)).trans_eq ?_
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  unfold original endpointValue
  dsimp only
  rw [integral_const,probReal_univ,one_smul]

lemma side_error (a : Fin 4 → O) (z : O → Configuration (n+1)) (H G : ℝ) (hG : 0 ≤ G) :
    |H * delta a (SKRow.restConfiguration ∘ z) - G * delta a z| +
        Q.alpha/(n+1:ℝ)*|G * delta a z| ≤
      |H-G| * 2 + G * spinPrice n Q.beta := by
  let U := delta a (SKRow.restConfiguration ∘ z)
  let V := delta a z
  have h : |H*U-G*V| ≤ |H-G| * 2 + G*|U-V| := by
    rw [show H*U-G*V = (H-G)*U + G*(U-V) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hG]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_delta Q.n_pos a _) (abs_nonneg _)) le_rfl
  have he := mul_le_mul_of_nonneg_left (delta_error Q a z) hG
  change G*(|U-V| + Q.alpha/(n+1:ℝ)*|V|) ≤ _ at he
  change |H*U-G*V| + Q.alpha/(n+1:ℝ)*|G*V| ≤ _
  rw [abs_mul,abs_of_nonneg hG]
  linarith only [h,he]

end
end SKSharp.Heat.Sites
