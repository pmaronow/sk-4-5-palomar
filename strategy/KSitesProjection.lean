module
public import SitesResponse
public import SitesScalarTrim
public import KScalarPairMarginal
public import HeatNamedContinuity

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Spine SKSharp.Thermal
variable {O : Type} [Fintype O]

local instance : DecidableEq (Name O) := Classical.decEq _

def movingObserved (a b : O) (i : ℕ) : Finset (Name O) :=
  ((active {i}).erase (.inl a)).erase (.inl b)

def IgnoresMovingPair {D : Trial} (G : (O → Configuration D.N) → ℝ) (a b : O) : Prop :=
  ∀ z z', (∀ o, o≠a → o≠b → z o=z' o) → G z=G z'

theorem movingObserved_old (a b o : O) (i : ℕ) (ha : o≠a) (hb : o≠b) :
    Sum.inl o ∈ movingObserved a b i := by
  simp [movingObserved,ha,hb]

theorem movingObserved_mark (a b : O) (i : ℕ) (flag : Bool) :
    mark i flag ∈ movingObserved a b i := by
  refine Finset.mem_erase.mpr ⟨by simp [mark],Finset.mem_erase.mpr ⟨by simp [mark],?_⟩⟩
  exact (active_mark {i} i flag).mpr (Finset.mem_singleton_self _)

theorem movingObserved_subset (a b : O) (i : ℕ) : movingObserved a b i ⊆ active {i} :=
  Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)

theorem moving_response_trim (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (T U : CompactTree (Name O)) (ho : T.orderedForks) (hT : T.labels.Nodup)
    (hM : ∀ z ∈ movingObserved a b i, z∈T.labels)
    (hU : T.trimKeep (fun z => z∈movingObserved a b i) = some U) :
    response D ht G i T = response D ht G i U := by
  let M := movingObserved a b i
  have hx : mark i false∈M := movingObserved_mark a b i false
  have hy : mark i true∈M := movingObserved_mark a b i true
  have hpair := T.trim_pair_geometry (fun z => z∈M) U ho hx hy
    (Multiset.count_eq_one_of_mem hT (hM _ hx)) (Multiset.count_eq_one_of_mem hT (hM _ hy)) hU
  unfold response
  rw [hpair.2]
  refine T.eval_trim _ _ _ (forward _ T (Deletion.from_strict ho)) hT hM hU _ ?_
  intro z z' he
  have heG : G (old z) = G (old z') :=
    hG _ _ (fun o ha hb => he _ (movingObserved_old a b o i ha hb))
  unfold atPair
  rw [he _ hx,he _ hy,heG]

theorem moving_clipped_trim (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (T U : CompactTree (Name O)) (ho : T.orderedForks) (hT : T.labels.Nodup)
    (hM : ∀ z ∈ movingObserved a b i, z∈T.labels)
    (hU : T.trimKeep (fun z => z∈movingObserved a b i) = some U) :
    clipped D ht G i T = clipped D ht G i U := by
  have hUo := (CompactTree.trimKeep_facts (fun z => z∈movingObserved a b i) 0 T ho U hU).ordered
  rw [clipped_ordered D ht G i T (Deletion.from_strict ho),
    clipped_ordered D ht G i U (Deletion.from_strict hUo)]
  exact moving_response_trim D ht G a b hG i T U ho hT hM hU

theorem moving_clipped_eq_of_same_trim (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (T V : CompactTree (Name O)) (hTo : T.orderedForks) (hVo : V.orderedForks)
    (hT : T.labels.Nodup) (hV : V.labels.Nodup)
    (hM : ∀ z ∈ movingObserved a b i, z∈T.labels)
    (hMV : ∀ z ∈ movingObserved a b i, z∈V.labels)
    (he : T.trimKeep (fun z => z∈movingObserved a b i) = V.trimKeep (fun z => z∈movingObserved a b i)) :
    clipped D ht G i T = clipped D ht G i V := by
  obtain ⟨U,hU,_,_,_,_⟩ := T.trim_selected hTo hT (movingObserved a b i)
    ⟨mark i false,movingObserved_mark a b i false⟩ hM
  exact (moving_clipped_trim D ht G a b hG i T U hTo hT hM hU).trans
    (moving_clipped_trim D ht G a b hG i V U hVo hV hMV (he.symm.trans hU)).symm

set_option maxHeartbeats 700000 in
omit [Fintype O] in
theorem continuous_clipped_shape (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    (i : ℕ) (T : CompactShape (Name O)) : Continuous (fun p : clocks T => clipped D ht G i (CompactShape.realize T p)) := by
  let _ := clockSecondCountable T
  apply continuous_iff_continuousAt.mpr
  intro p
  exact endpointValue_tendsto (trialCompleted D ht) D.s tendsto_const_nhds monotone_id rfl continuous_id
    (fun _ => pairObservable D G i) (pairObservable D G i) T
    ((clockTendsto_iff T _ _).mpr tendsto_id) (fun σ => by
    unfold pairObservable
    have h : Continuous (expectedSelfOverlap D) :=
      continuous_vectorMeanOverlap D.profile.val D.β (SKUpper.oldTime D) D.s (oldTimeBound D)
    exact ((continuous_const.sub (h.comp (continuous_sharedLevel (mark i false) (mark i true) T))).mul
      continuous_const).continuousAt.tendsto)

end
end SKSharp.Heat.Sites
