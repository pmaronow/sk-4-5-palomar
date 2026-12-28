module
public import PathBudget
public import DelayMarked
public import UPhysicalMomentCS
public import UPhysicalRoot

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def splitWeight (D : Trial) (q : Level) := oneLeaf D q 1 2

lemma splitWeight_mark (D : Trial) (q : Level) :
    Delay.Mark (law D) (splitWeight D q) 4 := by
  have hm : Measurable (fun ω : Point D => (q,ω)) := measurable_const.prodMk measurable_id
  refine ⟨by norm_num,((oneLeaf_meas D 1 2).comp hm).aestronglyMeasurable,.of_forall fun ω => ?_⟩
  exact ⟨oneLeaf_nonneg _ _ _ _ _,(oneLeaf_bound D q 1 2 ω).trans_eq (by norm_num)⟩

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T} [IsFiniteMeasure χ]
  {t : T → Level} {b : Budget} {u M : ℝ}

lemma splitWeight_integral (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    (∫ ω, splitWeight D q ω ∂law D) = replicaVariance D q := by
  let f := fun s : PairSpin D => (overlap D.N s.1 s.2 - expectedSelfOverlap D q)^2
  have hi := (finiteObservable (P := branchLaw D q) (branch_pair D) f).integrable le_top
  have h := branch_replica hN ht q f
  rw [Measure.integral_compProd hi] at h
  refine Eq.trans ?_ (h.trans (replica_centered_square D ht q))
  simp only [splitWeight,oneLeaf,read,X,div_one,sq_abs,f]

lemma splitWeight_pair (D : Trial) (q : Level) {F : Point D → ℝ}
    (hf : MemLp F ⊤ (law D)) :
    Delay.markTest (law D) (splitWeight D q) F =
      ∫ z, F z.1 * (X D q z)^2 ∂branchLaw D q := by
  have hp : MeasurePreserving Prod.fst (branchLaw D q) (law D) := by
    refine ⟨measurable_fst,Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_fst hs,Measure.compProd_apply (measurable_fst hs)]
    have he (ω : Point D) : (draw D q ω) (Prod.mk ω ⁻¹' (Prod.fst ⁻¹' s)) =
        s.indicator (fun _ => (1:ENNReal)) ω := by
      by_cases h : ω ∈ s
      · rw [indicator_of_mem h,show (Prod.mk ω ⁻¹' (Prod.fst ⁻¹' s)) = (univ : Set _)
          by ext σ; simp [h],measure_univ]
      rw [indicator_of_notMem h,show (Prod.mk ω ⁻¹' (Prod.fst ⁻¹' s)) = (∅ : Set _)
        by ext σ; simp [h],measure_empty]
    simp_rw [he]
    simp [lintegral_indicator hs]
  have h2 : MemLp (fun z => X D q z ^ 2) ⊤ (branchLaw D q) :=
    finiteObservable (branch_pair D)
      (fun s => (overlap D.N s.1 s.2 - expectedSelfOverlap D q)^2)
  have hu : Integrable (fun z => F z.1 * X D q z ^ 2) (branchLaw D q) :=
    (Delay.bounded_mul (hf.comp_measurePreserving hp) h2).integrable le_top
  rw [Measure.integral_compProd hu]
  simp only [Delay.markTest,splitWeight,oneLeaf,read,div_one,sq_abs,integral_const_mul]

namespace Budget

def price (b : Budget) (u M D : ℝ) :=
  Delay.bill (2*b.m) u M b.R (4*b.error + b.delay) D

theorem Valid.price_mark (d : b.Valid D χ t) (hu : 0 < u) (p : Level)
    {Z : Point D → ℝ} (hz : Delay.Mark (law D) Z M) :
    ∃ g : T → ℝ, Integrable g χ ∧
      (∫ z, g z ∂χ) ≤ b.price u M (∫ ω, Z ω ∂law D) ∧
      ∀ᵐ z ∂χ, Delay.Covers (law D) Z (oneLeaf D (t z) b.w (b.j+1))
        (history D ((t z:ℝ)-b.h)) (history D ((t z:ℝ)+b.h)) (past D p) (g z) := by
  have h := d.localEstimates
  have hb := h.hb
  have he := h.he
  exact h.marginal.charge hz hu h.hh d.dual
    (by positivity : 0 < (b.B+b.δ)^(b.j+1))
    (by positivity : 0 < (b.j+1:ℝ)*b.δ*(b.B+b.δ)^b.j)
    (history_mono D) (fun _ => pastLe h.hN h.ht _) (pastLe h.hN h.ht p)
    (oneLeaf_joint D h.hm b.w (b.j+1)) h.leaf_near
    (.of_forall fun _ ω => oneLeaf_nonneg _ _ _ _ ω) d.error_pos d.oneLeaf_ceiling

theorem Valid.fixed_split (d : b.Valid D χ t) (hu : 0 < u) (q p : Level) :
    ∃ g : T → ℝ, Integrable g χ ∧ (∫ z, g z ∂χ) ≤ b.price u 4 (replicaVariance D q) ∧
      ∀ᵐ z ∂χ, Delay.Covers (law D) (splitWeight D q) (oneLeaf D (t z) b.w (b.j+1))
        (history D ((t z:ℝ)-b.h)) (history D ((t z:ℝ)+b.h)) (past D p) (g z) := by
  rw [← splitWeight_integral d.localEstimates.hN d.localEstimates.ht]
  exact d.price_mark hu p (splitWeight_mark D q)

end Budget

end
end SKSharp.Path
