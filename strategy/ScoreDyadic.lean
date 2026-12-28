module
public import ScoreHistory
public import ScoreApprox
public import EnergyMarked

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Planted
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

namespace Test
variable (T : Test)

variable {K B : ℝ}

lemma meas_value (hr : T.Regular K B) {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → Paper.Overlap} {x : Ω → ℝ} (hq : Measurable q) (hx : Measurable x) :
    Measurable (fun ω => T.value (q ω) (x ω)) :=
  (hr.kernel.comp hq).mul ((hx.sub (hr.center.comp hq)).pow_const _)

lemma meas_slope (hr : T.Regular K B) {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → Paper.Overlap} {x : Ω → ℝ} (hq : Measurable q) (hx : Measurable x) :
    Measurable (fun ω => T.slope (q ω) (x ω)) :=
  (hr.kernel.comp hq).mul (measurable_const.mul ((hx.sub (hr.center.comp hq)).pow_const _))

def grid (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1) (i : ℕ)
    (p : VectorDisorderBrownianSample n × Configuration n) :=
  ∫ q, T.value (round i q) (vectorDyadicOverlapScore μ β t ht q i p) ∂parisiFreeMeasure μ a

def gridEnergy (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1) (i : ℕ)
    (p : VectorDisorderBrownianSample n × Configuration n) :=
  (∫ q, T.slope (round i q) (vectorDyadicOverlapScore μ β t ht q i p)^2 *
    Energy.finiteMarkedEnergy (Paper.parisiGridRSBScheme μ (vectorDyadicIndex i))
      β t ht (round i q) p ∂parisiFreeMeasure μ a) / (n:ℝ)^2

lemma grid_eq (hr : T.Regular K B) (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a) (i : ℕ)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    T.grid μ a β t ht i p =
      T.history (Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)) β t a
        (vectorFiniteHistory (Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)) β t ht
          (vectorDyadicIndex i+3) p.1,p.2) := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)
  have he := T.history_eq s β t a ht ha.1 (parisiGridRSBScheme_floor μ a hμ _)
    (Paper.parisiGridSchemeOverlap_one _) p
  rw [show Paper.parisiSchemeMeasure s = Paper.parisiGridMeasure μ (vectorDyadicIndex i) from
    FRSB.parisiSchemeMeasure_grid_eq μ (vectorDyadicIndex i)] at he
  have hm := T.meas_value hr measurable_id (measurable_vectorFiniteOverlapScore_level s β t ht p)
  exact (integral_parisiFreeMeasure_grid μ a ha hμ _ _ hm).symm.trans he.symm

lemma gridEnergy_eq (hr : T.Regular K B) (μ : Paper.ParisiMeasure) (a β t : ℝ) (ht : t ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a) (i : ℕ)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    T.gridEnergy μ a β t ht i p =
      T.budget (Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)) β t a
        (vectorFiniteHistory (Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)) β t ht
          (vectorDyadicIndex i+3) p.1,p.2) := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)
  have he := T.budget_eq s β t a ht ha.1 (parisiGridRSBScheme_floor μ a hμ _)
    (Paper.parisiGridSchemeOverlap_one _) p
  rw [show Paper.parisiSchemeMeasure s = Paper.parisiGridMeasure μ (vectorDyadicIndex i) from
    FRSB.parisiSchemeMeasure_grid_eq μ (vectorDyadicIndex i)] at he
  have hm := T.meas_slope hr measurable_id (measurable_vectorFiniteOverlapScore_level s β t ht p)
  have hu : Measurable (fun q => Energy.finiteMarkedEnergy s β t ht q p) :=
    by
      let Z : Paper.Overlap → Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) :=
        fun q => (q,p)
      let A := fun z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
        Energy.finiteMarkedEnergy s β t ht z.1 z.2
      have hz : Measurable Z := measurable_id.prodMk measurable_const
      have hA : Measurable A := Energy.measurable_uncurry_finiteMarkedEnergy s β t ht
      exact (show Measurable (A ∘ Z) from hA.comp hz)
  have hi := integral_parisiFreeMeasure_grid μ a ha hμ (vectorDyadicIndex i) _
    ((hm.pow_const 2).mul hu)
  exact (congrArg (fun v : ℝ => v/(n:ℝ)^2) hi.symm).trans he.symm

theorem dyadic (hr : T.Regular K B) (hn : 0 < n) (μ : Paper.ParisiMeasure) (a β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a)
    (i : ℕ) (c : ℝ) (m : ℕ) :
    let P := vectorFiniteSpinPathLaw (Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)) β t a ht.le
    let F := fun p : VectorDisorderBrownianSample n × Configuration n =>
      T.grid μ a β t ht.le i p - c
    variance (fun p => F p ^ (m+1)) P ≤
      ∫ p, (((m:ℝ)+1)*(F p)^m)^2 * T.gridEnergy μ a β t ht.le i p ∂P := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex i)
  let F := fun p : FiniteHistory (VectorState n) (vectorDyadicIndex i+3) × Configuration n =>
    T.history s β t a p - c
  let G := T.budget (n := n) s β t a
  have hf : Measurable F := (T.history_meas s β t a).sub_const c
  have hg : Measurable G := T.budget_meas s β t a
  have hv : variance (fun p => (F (vectorEuclideanJointMap s β t p))^(m+1))
        (vectorEuclideanJointLaw s β t a) ≤
      ∫ p, (((m:ℝ)+1)*(F (vectorEuclideanJointMap s β t p))^m)^2 *
        G (vectorEuclideanJointMap s β t p) ∂vectorEuclideanJointLaw s β t a := by
    simpa only [F,G,history_map,budget_map] using
      T.finite hn s β t a hβ ht (Paper.parisiGridSchemeOverlap_one _)
        (parisiGridRSBScheme_floor μ a hμ _) c m
  simp only [T.grid_eq hr μ a β t ht.le ha hμ i,T.gridEnergy_eq hr μ a β t ht.le ha hμ i]
  exact Energy.finiteMarkedPowerVariance_transport s β t a hβ ht _ _ hf hg m hv

end Test

end
end SKSharp.Planted
