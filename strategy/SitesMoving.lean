module
public import WeakClock
public import SitesResponse
public import KCompactWindowSupport
public import KCompactWindowFrame
public import HeatTrimSelected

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

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

def markedFluctuation (D : Trial) (i : ℕ) (T : CompactTree (Name O))
    (w : Name O → Configuration D.N) : ℝ :=
  if T.shareLeaf (mark i false) (mark i true) then 0 else
    atPair i w - expectedSelfOverlap D (T.sharedLevel (mark i false) (mark i true))

def productMoment (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    (A : Labels) (T : CompactTree (Name O)) : ℝ :=
  T.namedEval (trialCompleted D ht) D.profile.val D.s
    (fun w => G (old w) * ∏ i ∈ A, markedFluctuation D i T w)

def productResponse (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (A : Labels) : ℝ :=
  T.run (.ofFree D.s (freeMeasure D)) 0 (tags marks A) (fun U =>
    scalarFactor Q D.profile.val L A U * productMoment D ht G A U)

omit [Fintype O] in
theorem productResponse_singleton (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (i : ℕ) :
    productResponse D ht Q G L T {i} = linearResponse D ht Q G L T i := by
  have hl : tags (marks (O := O)) {i} = [mark i false,mark i true] := by simp [tags,marks]
  unfold productResponse linearResponse
  rw [hl]
  congr 1
  funext U
  by_cases h : U.shareLeaf (mark i false) (mark i true)
  · simp [productMoment,markedFluctuation,h,CompactTree.namedEval]
  · simp only [h,ite_false,productMoment,Finset.prod_singleton,markedFluctuation,response]
    congr 2
    funext w
    rw [mul_comm]

theorem marked_cast (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1)
    {A : Labels} {U : CompactTree (Name O)} (hl : U.labels = (active (O := O) A).val)
    (hs : ∀ q ∈ U.forkNodes, q ∈ freeSupport D)
    (i : ℕ) (hi : i ∈ A) (w : Name O → Configuration D.N) :
    let Q := ofTrial D hn hρ clock
    compactRestPair Q.alpha Q.center i U (castConfiguration hN ∘ w) =
      Q.alpha/2 * markedFluctuation D i U w := by
  intro Q
  by_cases hd : U.shareLeaf (mark i false) (mark i true)
  · simp [compactRestPair,markedFluctuation,hd]
  have hm (b : Bool) : mark i b ∈ U.labels := by rw [hl]; simpa using hi
  let q := U.sharedLevel (mark i false) (mark i true)
  have hq : q ∈ freeSupport D := hs _ (CompactTree.sharedLevel_mem
    (by rw [hl]; exact (active A).nodup) (hm false) (hm true) hd)
  have he : Q.center q = expectedSelfOverlap D q := by
    have he' := ofTrial_center D hn hN hρ clock q
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hE,_⟩ := clock
    exact he'.trans (hE _ hq).1
  simp only [compactRestPair,markedFluctuation,hd,ite_false,Function.comp_apply,overlap_cast,atPair]
  rw [he]

theorem restored_product (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1)
    (G : (O → Configuration (n+1)) → ℝ) (G' : (O → Configuration D.N) → ℝ)
    (hG : Casts D hN G G') (A : Labels) (U : CompactTree (Name O)) (ho : U.orderedForks)
    (hl : U.labels = (active (O := O) A).val)
    (hs : ∀ q ∈ U.forkNodes, q ∈ freeSupport D) :
    let Q := ofTrial D hn hρ clock
    restored Q D.profile.val G A U = (Q.alpha/2)^A.card * productMoment D hρ.1 G' A U := by
  intro Q
  rw [restored_named Q D.profile.val G U ho]
  refine (named_cast D hρ.1 hN U (compactRestPart Q.alpha Q.center G A U)).trans ?_
  unfold productMoment
  rw [← CompactTree.namedEval_const_mul]
  congr 1
  funext w
  simp only [compactRestPart, Function.comp_apply]
  rw [show (fun o => castConfiguration hN (w (Sum.inl o))) = castConfiguration hN ∘ old w from rfl,hG]
  rw [Finset.prod_congr rfl (fun i hi => marked_cast D hn hρ clock hN hl hs i hi w),
    Finset.prod_mul_distrib,Finset.prod_const]
  ring

end
end SKSharp.Heat.Sites
