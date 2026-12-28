module
public import HeatCubicArmMarginal
public import HeatCubicProductMoment
public import KCompactClockGate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic MarkedNames Cavity

variable {O : Type} (D : Trial)

def sitePairPayoff (T : CompactTree (Name O)) (i : ℕ) (σ τ : Configuration D.N) : ℝ :=
  if T.shareLeaf (mark i false) (mark i true) then 0 else
    overlap D.N σ τ-expectedSelfOverlap D (T.sharedLevel (mark i false) (mark i true))

theorem sitePairPayoff_marked (T : CompactTree (Name O)) (i : ℕ) (w : Name O → Configuration D.N) :
    sitePairPayoff D T i (w (mark i false)) (w (mark i true))=markedFluctuation D i T w := rfl

theorem sitePairPayoff_move (T : CompactTree (Name O)) {p p' : ClockLevel} (hp : p≠1)
    (i : ℕ) (hi : T.sharedLevel (mark i false) (mark i true)≠p) :
    sitePairPayoff D (T.retimeClocks (Function.update id p p')) i=sitePairPayoff D T i := by
  let f := Function.update id p p'
  have htop : f 1=1 := Function.update_of_ne hp.symm p' id
  funext σ τ
  unfold sitePairPayoff
  rw [propext (retime_shareLeaf f _ _ T),retime_sharedLevel f htop _ _ T]
  rw [show f (T.sharedLevel (mark i false) (mark i true))=T.sharedLevel (mark i false) (mark i true) from
    Function.update_of_ne hi p' id]

theorem clip_abs_le_input {τ x : ℝ} (hτ : 0≤τ) : |SKUpper.clip τ x|≤|x| := by
  rw [abs_le,SKUpper.clip]
  exact ⟨(le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hτ) (neg_abs_le x)).trans (le_max_right _ _),
    max_le ((neg_nonpos.mpr hτ).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩

theorem clip_abs_bound {τ x : ℝ} (hτ : 0≤τ) : |SKUpper.clip τ x|≤τ :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq_input {τ x : ℝ} (h : |x|≤τ) : SKUpper.clip τ x=x := by
  rw [SKUpper.clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

def truncatedProductMoment (ht : 0 < D.ρ) (τ : ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O)) : ℝ :=
  T.namedEval (trialCompleted D ht) D.profile.val D.s
    (fun w => G (old w)*∏ i ∈ A,SKUpper.clip τ (markedFluctuation D i T w))

theorem forkPairValue_eq_productMoment (ht : 0 < D.ρ) (S : Spine (Name O)) (p : Level)
    {k : ℕ} (T : Fin k → CompactTree (Name O)) (A : Labels) (G : (O → Configuration D.N) → ℝ) :
    let U := S.plug (.fork p (indexedForest T))
    forkPairValue D ht S p T A (fun i => mark i false) (fun i => mark i true) (sitePairPayoff D U) (G ∘ old) =
      productMoment D ht G A U := rfl

theorem forkPairValue_eq_truncatedProductMoment (ht : 0 < D.ρ) (τ : ℝ) (S : Spine (Name O)) (p : Level)
    {k : ℕ} (T : Fin k → CompactTree (Name O)) (A : Labels) (G : (O → Configuration D.N) → ℝ) :
    let U := S.plug (.fork p (indexedForest T))
    forkPairValue D ht S p T A (fun i => mark i false) (fun i => mark i true)
      (fun i σ s => SKUpper.clip τ (sitePairPayoff D U i σ s)) (G ∘ old) =
      truncatedProductMoment D ht τ G A U := rfl

end
end SKSharp.Heat.Sites
