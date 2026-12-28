module
public import WeakClock
public import SitesCoefficient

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

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

def pair (a b : O) (σ : O → Bool) : ℝ := Paper.spinSign (σ a) * Paper.spinSign (σ b)

omit [Fintype O] in
lemma pair_abs (a b : O) (σ : O → Bool) : |pair a b σ| = 1 := by
  unfold pair
  cases σ a <;> cases σ b <;> norm_num [Paper.spinSign]

def Invariant (G : (O → Configuration n) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) w, G (fun o => siteSpinPermutation π (w o)) = G w

abbrev timesOverlap (G : (O → Configuration n) → ℝ) (a b : O) (w : O → Configuration n) :=
  G w * overlap n (w a) (w b)

omit [Fintype O] in
theorem observe_rest (a b : O) (F : (O → Configuration n) → ℝ)
    (G : (O → Configuration (n+1)) → ℝ) (T : CompactTree (Name O)) :
    |Q.W μ F (pair a b) true ∅ ∅ T - original Q μ
      (fun w => G w * pair a b (fun o => w o (Fin.last n))) T| ≤ siteError Q μ F G T := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration (n+1)) t
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  unfold CompactRow.W siteError original endpointValue
  dsimp only
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite Integrable.of_finite ?_)
  intro σ
  simp only [fullObservable,compactRestPart,lastPart,Finset.prod_empty,mul_one,ite_true,old]
  rw [← sub_mul,abs_mul,pair_abs,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg Q.alpha_pos.le (by positivity)) (abs_nonneg _))

theorem observe (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1) (a b : O)
    (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (hi : Invariant G) (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val) :
    let Q := ofTrial D hn hρ clock
    |Q.W D.profile.val F (pair a b) true ∅ ∅ T -
      original Q D.profile.val (timesOverlap G a b) T| ≤ siteError Q D.profile.val F G T := by
  intro Q
  let H (w : Assignment (Configuration (n+1)) (emptyNames O)) := G (fun o => w (oldName o))
  have h : Symmetric H := fun π w => hi π _
  have e := named_overlap D hn hρ clock hN H h (oldName a) (oldName b) T (old_once ht) (Fin.last n)
  have he : original Q D.profile.val (fun w => G w * pair a b (fun o => w o (Fin.last n))) T =
      original Q D.profile.val (timesOverlap G a b) T := e
  rw [← he]
  exact observe_rest Q D.profile.val a b F G T

end
end SKSharp.Heat.Sites
