module
public import HeatCubicCellEnergy

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {X : Type} (D : Trial)

instance cellPairMeasure_finite (a b : ℝ) : IsFiniteMeasure (cellPairMeasure a b) := by
  unfold cellPairMeasure
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

set_option maxHeartbeats 1350000 in
theorem armEnergy_equals_projection_increment (T : CompactTree X) (F : ForkChild D T → ℝ)
    {u : Level} (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D u] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) {x y : ℝ} (hxy : x≤y) (hux : u≤level x)
    (hx : clockOrdered (level x) (shapeOf T).1 (shapeOf T).2)
    (hy : clockOrdered (level y) (shapeOf T).1 (shapeOf T).2) :
    let M (t : ℝ) := brownianPast D (max u (level t))
    let V := armTerminal D (shapeOf T).1 (shapeOf T).2 F
    armEnergy D W T F (level x) (level y) =
      projectionEnergy (physicalLaw D) M V W y-projectionEnergy (physicalLaw D) M V W x := by
  intro M V
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hM (v : ℝ) : M v ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  have hMono : Monotone M := fun _ _ hv => vectorSpinPast_mono (max_le_max le_rfl (level_mono hv))
  have hMW (v : ℝ) : StronglyMeasurable[M v] W := hW.mono (vectorSpinPast_mono (le_max_left _ _))
  have hTerm : MemLp V ⊤ P := armTerminal_memLp D _ _ _
  have e := projectionEnergy_increment (P := P) (mΩ := Prod.instMeasurableSpace)
    M hM hMono hTerm hMW hWb hxy
  rw [←e]
  have huy := hux.trans (level_mono hxy)
  have hEq : M x=brownianPast D (level x) := by unfold M; rw [max_eq_right hux]
  have hEq' : M y=brownianPast D (level y) := by unfold M; rw [max_eq_right huy]
  rw [hEq,hEq']
  obtain ⟨C,hC⟩ := (finite_range (fun z : ForkChild D T => ‖F z‖)).bddAbove
  have hbF (z : ForkChild D T) : ‖F z‖ ≤ C := hC (mem_range_self z)
  have hp := armProjection_condExp D (level x) _ _ hx F hbF
  have hq := armProjection_condExp D (level y) _ _ hy F hbF
  apply integral_congr_ae
  filter_upwards [hp,hq] with ω hP hQ
  rw [hP,hQ]

set_option maxHeartbeats 1750000 in
theorem armEnergy_cells (T : CompactTree X) (F : ForkChild D T → ℝ)
    {u v : Level} (huv : u≤v) (hv : clockOrdered v (shapeOf T).1 (shapeOf T).2)
    (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D u] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) (hW₀ : 0 ≤ᵐ[physicalLaw D] W)
    (L : List (ℝ×ℝ)) (hL : L.Pairwise (fun a b => a.2≤b.1))
    (a b H : ℝ) (hab : a≤b) (hH : 0≤H)
    (hCell : ∀ w∈L,a≤w.1 ∧ w.1<w.2 ∧ w.2≤b ∧ w.2-w.1≤H)
    (χ : ℝ×ℝ → Measure (ℝ×ℝ)) (hχ : ∀ w∈L,χ w≤cellPairMeasure w.1 w.2)
    (hSupport : ∀ w∈L,∀ᵐ z ∂χ w,u≤level (min z.1 z.2) ∧
      clockOrdered (level (min z.1 z.2)) (shapeOf T).1 (shapeOf T).2 ∧
      clockOrdered (level (max z.1 z.2)) (shapeOf T).1 (shapeOf T).2) :
    (L.map (fun w => ∫ z,armEnergy D W T F (level (min z.1 z.2)) (level (max z.1 z.2)) ∂χ w)).sum ≤
      H*(∫ ω,W ω*compactArm D v T (fun z => F z^2) ω ∂physicalLaw D) := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let M (v : ℝ) := brownianPast D (max u (level v))
  have hM (v : ℝ) : M v ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  have hMono : Monotone M := fun _ _ hv => vectorSpinPast_mono (max_le_max le_rfl (level_mono hv))
  have hMW (v : ℝ) : StronglyMeasurable[M v] W := hW.mono (vectorSpinPast_mono (le_max_left _ _))
  let V := armTerminal D (shapeOf T).1 (shapeOf T).2 F
  have hTerm : MemLp V ⊤ P := armTerminal_memLp D _ _ _
  let C := ∫ ω,W ω*V ω^2 ∂P
  let E := projectionEnergy P M V W
  have hE : Monotone E := projectionEnergy_mono M hM hMono hTerm hMW hWb hW₀
  have hE₀ (x : ℝ) : 0≤E x := projectionEnergy_nonneg M V hW₀ x
  have hE₁ (x : ℝ) : E x≤C := projectionEnergy_le M hM hTerm hMW hWb hW₀ x
  let A (w : ℝ×ℝ) := ∫ z,armEnergy D W T F (level (min z.1 z.2)) (level (max z.1 z.2)) ∂χ w
  let B (w : ℝ×ℝ) := ∫ z,E (max z.1 z.2)-E (min z.1 z.2) ∂cellPairMeasure w.1 w.2
  have hb₀ (z : ℝ×ℝ) : 0≤E (max z.1 z.2)-E (min z.1 z.2) := sub_nonneg.mpr (hE min_le_max)
  have hZ (w : ℝ×ℝ) (hw : w∈L) : A w≤B w := by
    unfold A B
    have heq : (∫ z,armEnergy D W T F (level (min z.1 z.2)) (level (max z.1 z.2)) ∂χ w)=
        ∫ z,E (max z.1 z.2)-E (min z.1 z.2) ∂χ w := by
      apply integral_congr_ae
      filter_upwards [hSupport w hw] with z hz
      exact armEnergy_equals_projection_increment D T F W hW hWb min_le_max hz.1 hz.2.1 hz.2.2
    rw [heq]
    have hI : Integrable (fun z : ℝ×ℝ => E (max z.1 z.2)-E (min z.1 z.2)) (cellPairMeasure w.1 w.2) :=
      Integrable.of_bound
        ((hE.measurable.comp (measurable_fst.max measurable_snd)).sub
          (hE.measurable.comp (measurable_fst.min measurable_snd))).aestronglyMeasurable C
        (.of_forall fun z => by rw [Real.norm_of_nonneg (hb₀ z)]; exact (sub_le_self _ (hE₀ _)).trans (hE₁ _))
    exact integral_mono_measure (hχ w hw) (.of_forall hb₀) hI
  have hSum : (L.map A).sum≤(L.map B).sum := by
    clear hL hCell hχ hSupport
    induction L with
    | nil => simp only [List.map_nil,List.sum_nil,le_rfl]
    | cons w L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (hZ w List.mem_cons_self) (ih fun z hz => hZ z (List.mem_cons_of_mem _ hz))
  refine hSum.trans ((cellPair_energy_family E hE L hL a b H hab hH hCell).trans
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (hE₀ _)).trans ((hE₁ b).trans ?_)) hH))
  exact armTerminal_weighted_sq_le D v _ _ hv F (hW.mono (vectorSpinPast_mono huv)) hWb hW₀

end
end SKSharp.Heat.Cubic
