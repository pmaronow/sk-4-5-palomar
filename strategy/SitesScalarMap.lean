module
public import WeakClock
public import SitesScalarTrim
public import ShortThermalNormalized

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

mutual
  theorem rename_comp {Y Z : Type} (g : Y → Z) (k : X → Y) (W : CompactTree X) :
      (W.rename k).rename g = W.rename (g ∘ k) := by
    cases W with
    | leaf A => simp [CompactTree.rename,Multiset.map_map]
    | fork _ _ => simp only [CompactTree.rename,rename_comp_forest]
  theorem rename_comp_forest {Y Z : Type} (g : Y → Z) (k : X → Y) (W : CompactForest X) :
      (W.rename k).rename g = W.rename (g ∘ k) := by
    cases W with
    | nil => rfl
    | cons _ _ => simp only [CompactForest.rename,rename_comp,rename_comp_forest]
end

abbrev oldIncl (b : Fin 4 → O) : ThermalMark → Name O := Sum.map b id

lemma oldIncl_injective (hb : Function.Injective b) : Function.Injective (oldIncl b) := by
  rintro (a|a) (c|c) e
  · exact congrArg _ (hb (Sum.inl.inj e))
  · cases e
  · cases e
  · exact congrArg _ (Sum.inr.inj e)

abbrev sixIncl (b : Fin 4 → O) (i : ℕ) := oldIncl b ∘ thermalHeatName i

lemma sixIncl_injective (hb : Function.Injective b) : Function.Injective (sixIncl b i) :=
  (oldIncl_injective b hb).comp (thermalHeatName_injective i)

lemma m_oldIncl (hb : Function.Injective b) (l : Bool) (A : Labels)
    (P : CompactTree ThermalMark) (hp : P.labels.Nodup) :
    Q.m μ (pair (b 0) (b 1)) l A (P.rename (oldIncl b)) =
      Q.m μ observedScalarPair l A P := by
  rw [m_named,m_named,CompactTree.restore_rename]
  exact CompactTree.namedEval_rename_on_range _ _ _ _ (oldIncl b) (oldIncl_injective b hb)
    (by rwa [CompactTree.restore_labels]) (fun z => lastPart observedScalarPair l A (fun x => z x 0))

def sixLabels : Multiset FourNames :=
  4 ::ₘ 5 ::ₘ 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0

theorem sixLabels_nodup : sixLabels.Nodup := by simp [sixLabels,Multiset.nodup_cons]

theorem thermalTags_six (i : ℕ) :
    sixLabels.map (thermalHeatName i) = thermalTags i := by
  change (↑([4,5].map (thermalHeatName i)) : Multiset _) +
    (actualFourFork i 0).labels = _
  rw [show [4,5].map (thermalHeatName i) = tags (marks (O := Fin 4)) {i} by
    simp [tags,marks,thermalHeatName]]
  exact thermalTags_eq i 0

theorem scalar_six (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) (hb : Function.Injective b)
    (P : CompactTree FourNames) (hp : P.labels = sixLabels) :
    scalarFactor (ofTrial D hn hρ h) D.profile.val (pair (b 0) (b 1)) {i} (P.rename (sixIncl b i)) =
      sixNameScalarCovariance D h P 0 1 4 5 := by
  have hP : P.labels.Nodup := by rw [hp]; exact sixLabels_nodup
  have hm : (P.rename (thermalHeatName i)).labels.Nodup := by
    rw [CompactTree.rename_labels]; exact Multiset.Nodup.map (thermalHeatName_injective i) hP
  rw [← scalarCharge_sixNames D h i P hP,
    ← scalarCharge_eq_cumulant D hn hN hρ h i _ (by rw [CompactTree.rename_labels,hp,thermalTags_six])]
  rw [sixIncl,← rename_comp,scalarFactor]
  exact cumulant_congr (fun l A _ => m_oldIncl _ _ b hb l A _ hm)

end
end SKSharp.Heat.Sites
