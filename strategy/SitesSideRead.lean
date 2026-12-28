module
public import SpineForestMap
public import SitesScalarDrop
public import ShortThermalPrefixResponse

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

variable (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
  (i : ℕ) (T U : CompactTree (Name O))

variable (b : Fin 4 → O)
local instance : DecidableEq (Name O) := Classical.decEq _

theorem side_read {Y : Type} (hN : 2 ≤ D.N) (p q : Level)
    {u v : X} (huv : u ≠ v) (e : Y → X) (P : CompactForest X)
    (he : ∀ r, e r ∈ CompactTree.forestLabels P)
    (hn : ((side u v p q).plug (.fork p P)).labels.Nodup)
    (H : PairSpin D → ℝ) (F : (Y → Configuration D.N) → ℝ) :
    ((side u v p q).plug (.fork p P)).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => H (w u,w v) * F (w ∘ e)) =
      ∫ z, rawSidePair D p q H (standardSKMarkedCompression z) *
        forestValue (trialCompleted D ht) D.profile.val p P (fun w => F (w ∘ e))
          (trialState D ht p z) ∂trialNativeLaw D ht := by
  let S := side u v p q
  let V := S.plug (.fork p P)
  let B := trialCompleted D ht
  let μ := D.profile.val
  let M := V.labels.toFinset
  have hu : u ∈ S.labels := by simp [S,side_labels]
  have hv : v ∈ S.labels := by simp [S,side_labels]
  have huM : u ∈ M := Multiset.mem_toFinset.mpr (by unfold V; rw [plug_labels]; exact Multiset.mem_add.mpr (.inl hu))
  have hvM : v ∈ M := Multiset.mem_toFinset.mpr (by unfold V; rw [plug_labels]; exact Multiset.mem_add.mpr (.inl hv))
  have heM (r : Y) : e r ∈ M :=
    Multiset.mem_toFinset.mpr (by unfold V; rw [plug_labels]; exact Multiset.mem_add.mpr (.inr (he r)))
  have hc (x : X) (hx : x ∈ M) : V.labels.count x = 1 :=
    le_antisymm (Multiset.nodup_iff_count_le_one.mp hn _) (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))
  let J (w : Assignment (Configuration D.N) M) :=
    H (readAssignment w u,readAssignment w v) * F (readAssignment w ∘ e)
  let G (z : ForkOutcome D.N P) := F (readForkChild P z ∘ e)
  have hf (z : AnisotropicDisorderBrownianSample D.N × (SideOutcome D.N S × ForkOutcome D.N P)) :
      J (readNames M (S.continuationShape (.fork p P)) (S.readFork p P z)) =
        SidePairRead D S u v H z.2.1 * G z.2.2 := by
    unfold J G SidePairRead
    rw [S.readFork_side p P M u huM hu (hc u huM),S.readFork_side p P M v hvM hv (hc v hvM)]
    exact congrArg (_ * ·) (congrArg F (funext fun r =>
      S.readFork_active p P M _ (heM r) (he r) (hc _ (heM r)) z))
  have hp : S.cut 0 ≤ p := by unfold S; rw [side_cut]; exact min_le_left _ _
  have eq := S.namedFork_detached B μ D.s (side_ordered _ _ _ _) hp P M J hc
    (SidePairRead D S u v H) G hf
  let f (ω : AnisotropicDisorderBrownianSample D.N) :=
    (∫ b, SidePairRead D S u v H b ∂S.sideKernel B μ ω) *
      (∫ z, G z ∂forestKernel B μ p (forestShapeOf P).1 (forestShapeOf P).2
        (anisotropicNativeObservation B μ p ω))
  have hfm : Measurable f := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
    exact ((measurable_of_finite (SidePairRead D S u v H)).stronglyMeasurable.integral_kernel.measurable).mul
      (((measurable_of_finite G).stronglyMeasurable.integral_kernel.measurable).comp
        (measurable_anisotropicNativeObservation B μ p))
  have hMP := measurePreserving_anisotropicMeasureSpinPathLaw_fst B μ D.s
  have hC : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards with σ
    unfold J
    rw [read_mem _ huM,read_mem _ hvM]
    exact congrArg (_ * ·) (congrArg F (funext fun r => (read_mem (readNames M (shapeOf V).1 σ) (heM r)).symm))
  · change (∫ ω, f ω ∂anisotropicMeasureSampleLaw B μ D.s) = _
    rw [← hMP.map_eq,integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [chartSidePair_projection D hN ht p q huv H,
      hC.quasiMeasurePreserving.ae (rawSidePair_projected D hN ht p q H)] with z h₁ h₂
    exact congrArg (· * _) (h₁.trans h₂.symm)

end
end SKSharp.Heat.Sites
