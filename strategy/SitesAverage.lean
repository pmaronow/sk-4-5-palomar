module
public import WeakClock
public import SitesExchange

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

def Symmetric (F : Assignment (Configuration n) M → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) w, F (permute π w) = F w

theorem namedAverage (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (F : Fin (n+1) → Assignment (Configuration (n+1)) M → ℝ) (T : CompactTree X) :
    (∑ i, Q.namedEndpoint μ M (F i) T) =
      Q.namedEndpoint μ M (fun w => ∑ i, F i w) T := by
  unfold namedEndpoint endpointValue
  dsimp only
  let _ := spinLaw_probability Q.physicalModel μ Q.floor (shapeOf T).1
    (mapClocks id _ (clip 0 _ (shapeOf T).2))
  let _ := outcomeSingleton (S := Configuration (n+1)) (shapeOf T).1
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]

theorem named_overlap (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1)
    (F : Assignment (Configuration (n+1)) M → ℝ) (hs : Symmetric F) (a b : M)
    (T : CompactTree X) (hc : ∀ x ∈ M, T.labels.count x = 1) (i : Fin (n+1)) :
    let Q := ofTrial D hn hρ clock
    Q.namedEndpoint D.profile.val M
      (fun w => F w * (Paper.spinSign (w a i) * Paper.spinSign (w b i))) T =
    Q.namedEndpoint D.profile.val M (fun w => F w * overlap (n+1) (w a) (w b)) T := by
  intro Q
  let G := fun (j : Fin (n+1)) (w : Assignment (Configuration (n+1)) M) =>
    F w * (Paper.spinSign (w a j) * Paper.spinSign (w b j))
  have he (j : Fin (n+1)) :
      Q.namedEndpoint D.profile.val M (G j) T = Q.namedEndpoint D.profile.val M (G i) T := by
    rw [← namedExchange D hn hρ clock hN (Equiv.swap i j) M (G i) T hc]
    congr 1
    funext w
    simp only [G,hs (Equiv.swap i j) w,permute,siteSpinPermutation_apply,Equiv.swap_apply_left]
  have eq := namedAverage Q D.profile.val G T
  simp only [he,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  rw [← mul_right_inj' (show ((n+1 : ℕ) : ℝ) ≠ 0 by positivity)]
  refine eq.trans ?_
  unfold namedEndpoint endpointValue
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [G,← Finset.mul_sum,overlap]
  field_simp

end
end SKSharp.Heat.Sites
