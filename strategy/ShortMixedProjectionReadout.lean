module
public import ShortMixedProjectedMoment
public import KSitesLinearPhysical

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity Thermal
variable {O : Type}
local instance : DecidableEq (Name O) := Classical.decEq _

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (D : Trial) (ht : 0<D.ρ)

abbrev AnchoredOutcome (S : Spine (Name O)) :=
  (AnisotropicDisorderBrownianSample D.N × Configuration D.N) × Spine.SideOutcome D.N S

def anchoredSpins (S : Spine (Name O)) (A : Multiset (Name O)) (z : AnchoredOutcome D S) :
    Name O → Configuration D.N :=
  readName (S.sideSpinShape A) (S.readSideSpin A z)

def anchoredLaw (S : Spine (Name O)) : Measure (AnchoredOutcome D S) :=
  S.sideSpinLaw (trialCompleted D ht) D.profile.val D.s

theorem anchoredLaw_probability (S : Spine (Name O)) : IsProbabilityMeasure (anchoredLaw D ht S) := by
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  unfold anchoredLaw Spine.sideSpinLaw
  infer_instance

theorem anchoredSpins_measurable (S : Spine (Name O)) (A : Multiset (Name O)) (x : Name O) :
    Measurable (fun z => anchoredSpins D S A z x) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  exact (measurable_of_finite (fun z => readName (S.sideSpinShape A) z x)).comp (S.readSideSpin_measurable A)

theorem namedEval_anchored (S : Spine (Name O)) (hS : S.ordered 0) (A : Multiset (Name O))
    (hN : (S.plug (.leaf A)).labels.Nodup) (F : (Name O → Configuration D.N) → ℝ) :
    (S.plug (.leaf A)).namedEval (trialCompleted D ht) D.profile.val D.s F =
      ∫ z, F (anchoredSpins D S A z) ∂anchoredLaw D ht S := by
  let T := S.plug (.leaf A)
  let M : Finset (Name O) := ⟨T.labels,hN⟩
  have ht₀ : shapeLabels (shapeOf (S.plug (.leaf A))).1=M.val := (labels_realize _ _).symm.trans (congrArg CompactTree.labels
    (realize_shapeOf T))
  have he : shapeLabels (S.sideSpinShape A)=M.val := S.sideSpinShape_labels A
  have hCount (z : Name O) (hz : z∈M) : T.labels.count z=1 := Multiset.count_eq_one_of_mem hN hz
  have hr := S.namedSideSpin_integral (trialCompleted D ht) D.profile.val D.s hS A M
    (fun a => F (Rearranged.extend a)) hCount
  change (∫ z,F (readName (shapeOf T).1 z) ∂spinLaw (trialCompleted D ht) D.profile.val D.s (shapeOf T).1 (shapeOf T).2)=_
  simpa only [Rearranged.complete_read ht₀,Rearranged.complete_read he,anchoredSpins,anchoredLaw] using hr

theorem mixedProjectedMoment_anchored (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a : O) (i : ℕ) (M : Finset (Name O)) (S : Spine (Name O)) (A : Multiset (Name O))
    (hA : Sum.inl a∈A) (hTo : (S.plug (.leaf A)).forward 0) (hTn : (S.plug (.leaf A)).labels.Nodup)
    (R : Finset O) (hG : ∀ f g, (∀ x∈R, f x=g x) → G f=G g)
    (hRM : ∀ x∈R, Sum.inl x∈M) (hM : ∀ x∈M, x∈(S.plug (.leaf A)).labels)
    (hi₁ : mark i false∈M) (hi₂ : mark i true∈M) :
    let T := S.plug (.leaf A)
    mixedProjectedMoment D ht G p a i M T =
      ∫ z, anchorPredictor D ht p z.1.1 *
        (G (old (anchoredSpins D S A z))*markedFluctuation D i T (anchoredSpins D S A z)) ∂anchoredLaw D ht S := by
  intro T
  have hTa : Sum.inl a∈T.labels := S.mem_plug (.leaf A) hA
  have hS : S.omitsOutside (.inl a) := S.omitsOutside_of_plug_nodup (.leaf A) hTn hA
  have hE := S.focus_plug (.inl a) A hA hS
  have hCount (x : Name O) (hx : x∈M) : T.labels.count x=1 := Multiset.count_eq_one_of_mem hTn (hM x hx)
  unfold mixedProjectedMoment
  rw [clippedAnchorNamed_eq _ _ _ _ T hTo _ _ _ hTn hTa,CompactTree.anchoredNamed,hE,Option.elim_some,
    S.anchoredNamed_sideLaw _ _ _ A M _ _ (anchorPredictor_measurable _ _ _) (anchorPredictor_bound _ _ _) hCount]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only [mixedProjectedTest]
    let v := readNames M (S.sideSpinShape A) (S.readSideSpin A z)
    have hG' : G (old (readAssignment v))=G (old (anchoredSpins D S A z)) :=
      hG _ _ (fun x hx => read_mem _ (hRM x hx))
    have hI₁ : readAssignment v (mark i false)=anchoredSpins D S A z (mark i false) := read_mem _ hi₁
    have hI₂ : readAssignment v (mark i true)=anchoredSpins D S A z (mark i true) := read_mem _ hi₂
    change anchorPredictor D ht p z.1.1 *
      (G (old (readAssignment v))*markedFluctuation D i T (readAssignment v))=_
    rw [hG']
    unfold markedFluctuation atPair
    rw [hI₁,hI₂]

theorem productMoment_anchored (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (hij : i≠j)
    (S : Spine (Name O)) (hS : S.ordered 0) (A : Multiset (Name O)) (hn : (S.plug (.leaf A)).labels.Nodup) :
    let T := S.plug (.leaf A)
    productMoment D ht G {i,j} T =
      ∫ z, (G (old (anchoredSpins D S A z))*markedFluctuation D i T (anchoredSpins D S A z))*
        markedFluctuation D j T (anchoredSpins D S A z) ∂anchoredLaw D ht S := by
  intro T
  rw [productMoment,namedEval_anchored D ht S hS A hn]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    rw [Finset.prod_insert (by simpa using hij),Finset.prod_singleton,mul_assoc]

theorem observedCharge_anchored (G : (O → Configuration D.N) → ℝ) (i : ℕ)
    (S : Spine (Name O)) (hS : S.ordered 0) (A : Multiset (Name O)) (hn : (S.plug (.leaf A)).labels.Nodup) :
    let T := S.plug (.leaf A)
    observedCharge D ht G i T =
      ∫ z, G (old (anchoredSpins D S A z))*markedFluctuation D i T (anchoredSpins D S A z) ∂anchoredLaw D ht S := by
  intro T
  unfold observedCharge
  by_cases hs : T.shareLeaf (mark i false) (mark i true)
  · simp [hs,markedFluctuation]
  · simp only [hs,ite_false,response]
    rw [namedEval_anchored D ht S hS A hn]
    apply integral_congr_ae
    exact .of_forall fun z => by simp [markedFluctuation,hs,mul_comm]

end
end SKSharp.Heat.Sites
