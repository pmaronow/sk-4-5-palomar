module
public import ShortThermalPrefixOverlap
public import EnergyThermalFixedEnvelopes
public import EnergyThermalWeightedNative

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def weightedPathPair (D : Trial) (p : Level) (H : Sample D → ℝ) (F : Path.Point D → ℝ) : ℝ :=
  ∫ ω, H ω*longitudinalResidual D p ω*F ω ∂Path.law D

def weightedLaterCov (D : Trial) (p q : Level) (H : Sample D → ℝ) : ℝ :=
  weightedPathPair D p H (planted D q)

def weightedLaterResidual (D : Trial) (p q : Level) (H : Sample D → ℝ) : ℝ :=
  weightedPathPair D p H (longitudinalResidual D q)

def weightedLaterProjected (D : Trial) (p q u : Level) (H : Sample D → ℝ) : ℝ :=
  weightedPathPair D p H (fun ω => longitudinalResidual D q ω-direction D q u ω)

theorem rawPrefixWeight_memLp (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p : Level}
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {K : ℝ} (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ K) :
    MemLp (fun z : Path.Point D => H z) ⊤ (Path.law D) ∧
      StronglyMeasurable[Path.past D p] (fun z : Path.Point D => H z) := by
  have hM : Measurable[Path.past D p] (fun z : Path.Point D => H z) :=
    hH.mono (rawPast_le D hN ht p) le_rfl
  refine ⟨MemLp.of_bound (hM.mono (Path.pastLe hN ht p) le_rfl).aestronglyMeasurable K hHb,hM.stronglyMeasurable⟩

theorem weightedLaterProjected_eq_condExp (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {q u : Level} (hqu : q ≤ u) (H : Sample D → ℝ) :
    weightedLaterProjected D p q u H =
      weightedPathPair D p H ((Path.law D)[longitudinalResidual D q|Path.past D u]) := by
  apply integral_congr_ae
  filter_upwards [directionProjection hN ht hqu] with ω hω
  rw [← hω,sub_sub_cancel]

theorem weightedPathPair_sub (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {H : Sample D → ℝ} {F G : Path.Point D → ℝ}
    (hH : MemLp (fun z : Path.Point D => H z) ⊤ (Path.law D))
    (hF : MemLp F ⊤ (Path.law D)) (hG : MemLp G ⊤ (Path.law D)) :
    weightedPathPair D p H (fun ω => F ω-G ω) =
      weightedPathPair D p H F - weightedPathPair D p H G := by
  have A : MemLp (fun ω : Path.Point D => H ω*longitudinalResidual D p ω) ⊤ (Path.law D) :=
    hH.fun_mul (directionMemLp hN ht p p ⊤)
  unfold weightedPathPair
  simp_rw [mul_sub]
  exact integral_sub ((A.fun_mul hF).integrable le_top) ((A.fun_mul hG).integrable le_top)

theorem weightedPathPair_add (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {H : Sample D → ℝ} {F G : Path.Point D → ℝ}
    (hH : MemLp (fun z : Path.Point D => H z) ⊤ (Path.law D))
    (hF : MemLp F ⊤ (Path.law D)) (hG : MemLp G ⊤ (Path.law D)) :
    weightedPathPair D p H (fun ω => F ω+G ω) =
      weightedPathPair D p H F + weightedPathPair D p H G := by
  have A : MemLp (fun ω : Path.Point D => H ω*longitudinalResidual D p ω) ⊤ (Path.law D) :=
    hH.fun_mul (directionMemLp hN ht p p ⊤)
  unfold weightedPathPair
  simp_rw [mul_add]
  exact integral_add ((A.fun_mul hF).integrable le_top) ((A.fun_mul hG).integrable le_top)

theorem weightedPathPair_const_mul (D : Trial) (p : Level) (H : Sample D → ℝ)
    (F : Path.Point D → ℝ) (c : ℝ) :
    weightedPathPair D p H (fun ω => c*F ω) = c*weightedPathPair D p H F := by
  unfold weightedPathPair
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => by ring)

theorem planted_memLp_top (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    MemLp (planted D q) ⊤ (Path.law D) := by
  have hA : Measurable (fun ω : Path.Point D => (q,ω)) := measurable_const.prodMk measurable_id
  exact MemLp.of_bound ((planted_joint_measurable D hN ht).comp hA).aestronglyMeasurable 4
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (planted_abs_le D q ω))

theorem prefixOldNew_split (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level)
    {H : Sample D → ℝ} (hH : Measurable H) (hI : MemLp (fun ω : Path.Point D => H ω) ⊤ (Path.law D)) :
    prefixOldNew D p q H = weightedLaterCov D p q H-weightedLaterResidual D p q H :=
  (prefixOldNew_projected D p q hH).trans (weightedPathPair_sub D hN ht p hI
    (planted_memLp_top D hN ht q) (directionMemLp hN ht q q ⊤))

theorem prefixParallel_split (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level)
    {q u : Level} (hqu : q ≤ u) {H : Sample D → ℝ} (hH : Measurable H)
    (hI : MemLp (fun ω : Path.Point D => H ω) ⊤ (Path.law D)) :
    prefixParallel D p q u H =
      weightedLaterCov D p q H-2*weightedLaterResidual D p q H+weightedLaterProjected D p q u H := by
  rw [prefixParallel_projected D hN ht p hqu hH,weightedLaterProjected_eq_condExp D hN ht p hqu H]
  let F := (Path.law D)[longitudinalResidual D q|Path.past D u]
  have hYe (z : Path.Point D) : centeredSelf D q z = planted D q z-2*longitudinalResidual D q z := by
    rw [planted_eq_residual]
    ring
  simp_rw [hYe]
  change weightedPathPair D p H (fun z => (planted D q z-2*longitudinalResidual D q z)+F z) = _
  have hj : MemLp (longitudinalResidual D q) ⊤ (Path.law D) := directionMemLp hN ht q q ⊤
  have hy := planted_memLp_top D hN ht q
  have hF : MemLp F ⊤ (Path.law D) := hj.condExp le_top
  let C := fun z : Path.Point D => 2*longitudinalResidual D q z
  have hC : MemLp C ⊤ (Path.law D) := hj.const_mul 2
  have hB : MemLp (fun z => planted D q z-C z) ⊤ (Path.law D) := hy.sub hC
  change weightedPathPair D p H (fun z => (planted D q z-C z)+F z) = _
  rw [weightedPathPair_add D hN ht p hI hB hF,weightedPathPair_sub D hN ht p hI hy hC]
  unfold C
  rw [weightedPathPair_const_mul]
  rfl

end
end SKSharp.Energy
