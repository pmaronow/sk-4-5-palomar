module
public import ShortMixedAnchorTrim
public import ShortMixedDoublePath

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem Spine.trimSide_labels (keep : X → Prop) (S : Spine X) :
    (S.trimSide keep).labels=(S.labels).filter keep := by
  induction S with
  | hole => simp [Spine.trimSide,Spine.labels]
  | fork q L S R ih =>
    have hL := CompactForest.trimKeep_labels keep L
    have hR := CompactForest.trimKeep_labels keep R
    simp only [Spine.trimSide,Spine.labels,Multiset.filter_add]
    split_ifs with h
    · rw [← hL,← hR,h.1,h.2]
      simpa only [CompactTree.forestLabels,zero_add,add_zero] using ih
    · rw [Spine.labels,hL,hR,ih]

theorem Spine.trimSide_sideOrdered (keep : X → Prop) (S : Spine X) (hS : S.sideOrdered) :
    (S.trimSide keep).sideOrdered := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    rw [Spine.trimSide]
    split_ifs
    · exact ih hS.2.2
    · exact ⟨CompactForest.trimKeep_forward keep q L hS.1,
        CompactForest.trimKeep_forward keep q R hS.2.1,ih hS.2.2⟩

theorem Spine.namedSide_integral_eq_sum (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (S : Spine X) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ x∈M,S.labels.count x=1) (ω : AnisotropicDisorderBrownianSample n) :
    (∫ y,F (readNames M (.fork S.sideShape) y) ∂S.sideKernel D μ ω) =
      ∑ a,F a*S.nativeWeight D μ (indicatorObs (fun _ _ => 1) M a) ω := by
  let _ := S.sideKernel_markov D μ
  have hc (x : X) (hx : x∈M) : (shapeLabels (.fork S.sideShape)).count x=1 := by
    rw [shapeLabels,S.sideShape_labels]
    exact hM x hx
  rw [← joint_integral M F (.fork S.sideShape) (S.sideKernel D μ ω) hc]
  apply Finset.sum_congr rfl
  intro a _
  change F a * (∫ z, forestTensor (indicatorObs (fun _ _ => 1) M a) S.sideShape z
    ∂S.sideKernel D μ ω) = _
  rw [S.sideKernel_tensor]

theorem Spine.namedSide_integral_trim (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (S : Spine X) (hS : S.sideOrdered) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ x∈M,S.labels.count x=1) (keep : X → Prop) (hK : ∀ x∈M,keep x)
    (ω : AnisotropicDisorderBrownianSample n) :
    (∫ y,F (readNames M (.fork S.sideShape) y) ∂S.sideKernel D μ ω) =
      ∫ y,F (readNames M (.fork (S.trimSide keep).sideShape) y) ∂(S.trimSide keep).sideKernel D μ ω := by
  have hM' (x : X) (hx : x∈M) : (S.trimSide keep).labels.count x=1 := by
    rw [S.trimSide_labels,Multiset.count_filter_of_pos (hK x hx)]
    exact hM x hx
  rw [S.namedSide_integral_eq_sum D μ M F hM,(S.trimSide keep).namedSide_integral_eq_sum D μ M F hM']
  apply Finset.sum_congr rfl
  intro a _
  rw [S.nativeWeight_trimSide D μ _ keep ?_ hS ω]
  intro x hx σ
  unfold indicatorObs
  split_ifs with h
  · exact (hx (hK x h)).elim
  · rfl

namespace Sites

open MarkedNames Cavity Thermal
variable {O : Type}
local instance : DecidableEq (Name O) := Classical.decEq _

theorem rawPrefixRead_trim (D : Trial) (ht : 0<D.ρ) (S : Spine (Name O)) (hS : S.sideOrdered)
    (G : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o∈R,f o=g o) → G f=G g) (hR : ∀ o∈R,Sum.inl o∈S.labels)
    (hN : S.labels.Nodup) (keep : Name O → Prop) (hK : ∀ o∈R,keep (.inl o)) :
    rawPrefixRead D S G=ᵐ[Path.law D] rawPrefixRead D (S.trimSide keep) G := by
  let ι : O ↪ Name O := ⟨Sum.inl,Sum.inl_injective⟩
  let M := R.map ι
  let F (a : Assignment (Configuration D.N) M) := G (old (readAssignment a))
  have hMap (o : O) (ho : o∈R) : Sum.inl o∈M := Finset.mem_map.mpr ⟨o,ho,rfl⟩
  have hCount (x : Name O) (hx : x∈M) : S.labels.count x=1 := by
    obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hx
    exact Multiset.count_eq_one_of_mem hN (hR o ho)
  have hKeep (x : Name O) (hx : x∈M) : keep x := by
    obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hx
    exact hK o ho
  have hRead (U : Spine (Name O)) (v : Spine.SideOutcome D.N U) :
      G (fun o => U.readSide v (.inl o))=F (readNames M (.fork U.sideShape) v) := by
    apply hG
    intro o ho
    have he := read_mem (readNames M (.fork U.sideShape) v) (hMap o ho)
    exact he.symm
  have hE (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
      rawPrefixRead D S G (standardSKMarkedCompression z)=
        rawPrefixRead D (S.trimSide keep) G (standardSKMarkedCompression z) := by
    unfold rawPrefixRead
    simp_rw [hRead,← S.trialSideKernel_completed D ht hS z,
      ← (S.trimSide keep).trialSideKernel_completed D ht (S.trimSide_sideOrdered keep hS) z]
    exact S.namedSide_integral_trim (trialCompleted D ht) D.profile.val hS M F hCount keep hKeep z.1
  have hResult := (ae_map_iff (μ := trialNativeLaw D ht)
    (measurable_standardSKMarkedCompression (n := D.N)).aemeasurable
    (measurableSet_eq_fun (rawPrefixRead_measurable D S G) (rawPrefixRead_measurable D (S.trimSide keep) G))).mpr
      (.of_forall hE)
  rw [trialNativeLaw_compression D ht] at hResult
  exact hResult

end Sites

end
end SKSharp.Heat
