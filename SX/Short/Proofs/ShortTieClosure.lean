module
public import SX.Short.Statements.TiesTrace

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Short.Proofs

private lemma mem_domain_iff (D : SKUpper.Trial) (j : ℕ) (rel : SKUpper.Level → SKUpper.Level → Prop)
    (x : JointTimes j) :
    x ∈ jointDomain D j rel ↔
      (List.ofFn x.1 ++ [x.2]).Pairwise rel ∧
        ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D :=
  Iff.rfl

private lemma mem_cont_iff (D : SKUpper.Trial) (j : ℕ) (rel : SKUpper.Level → SKUpper.Level → Prop)
    (y : JointTimes (j+1)) :
    y ∈ jointContinuation D j rel ↔
      (List.ofFn y.1).Pairwise rel ∧
        (∀ p ∈ List.ofFn y.1, p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) ∧
        y.1 (Fin.last j) ≤ y.2 ∧ y.2 < 1 :=
  Iff.rfl

private lemma strict_sub_weak (D : SKUpper.Trial) (j : ℕ) :
    jointDomain D j (· < ·) ⊆ jointDomain D j (· ≤ ·) := by
  intro x hx
  rw [mem_domain_iff] at hx ⊢
  exact ⟨hx.1.imp (fun h => le_of_lt h), hx.2⟩

private lemma ofFn_snoc_eq {k : ℕ} (p : Fin k → SKUpper.Level) (a : SKUpper.Level) :
    List.ofFn (Fin.snoc p a : Fin (k+1) → SKUpper.Level) = List.ofFn p ++ [a] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma continuous_snoc_pair (k : ℕ) :
    Continuous (fun q : (Fin k → SKUpper.Level) × SKUpper.Level =>
      (Fin.snoc q.1 q.2 : Fin (k+1) → SKUpper.Level)) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using continuous_snd
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp continuous_fst

private lemma continuous_append (j : ℕ) :
    Continuous (fun x : JointTimes j => shortTieAppend x) :=
  continuous_snoc_pair j

private lemma continuous_child (D : SKUpper.Trial) {j : ℕ} (G : JointTest j D.N) (W : ℝ) :
    Continuous (fun p : SKUpper.Level => shortTieChild D G p W) := by
  have hE : Continuous (SKUpper.expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
      (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)
  refine continuous_pi fun w => ?_
  exact (continuous_const.mul (continuous_const.sub hE)).div_const W

private lemma contOn_slice {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α × β → γ} {S : Set α} {R : Set β}
    (hF : ContinuousOn F (S ×ˢ R)) {b : β} (hb : b ∈ R) :
    ContinuousOn (fun a => F (a, b)) S :=
  hF.comp (f := fun a => (a, b)) (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ha => Set.mk_mem_prod ha hb)

private lemma eq_on_weak {α : Type} [TopologicalSpace α] {U V : Set α} {f g : α → ℝ}
    (hUV : U ⊆ V) (hVU : V ⊆ closure U) (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (h : ∀ y ∈ U, f y = g y) {y : α} (hy : y ∈ V) : f y = g y :=
  Set.EqOn.of_subset_closure h hf hg hUV hVU hy

private lemma append_mem_cont (D : SKUpper.Trial) (n : ℕ) (x : JointTimes (n+1))
    (hx : x ∈ jointDomain D (n+1) (· ≤ ·)) :
    (shortTieAppend x, x.2) ∈ jointContinuation D (n+1) (· ≤ ·) := by
  rw [mem_domain_iff] at hx
  obtain ⟨hpair, hsupp⟩ := hx
  have hlist : List.ofFn (shortTieAppend x) = List.ofFn x.1 ++ [x.2] :=
    ofFn_snoc_eq x.1 x.2
  have hlast : x.2 ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D :=
    hsupp x.2 (by simp)
  rw [mem_cont_iff]
  dsimp only
  refine ⟨?_, ?_, ?_, hlast.1.2⟩
  · rw [hlist]
    exact hpair
  · intro p hp
    rw [hlist] at hp
    exact hsupp p hp
  · simp [shortTieAppend]

public theorem ShortTieClosure : SKSharp.ShortTieClosureStatement := by
  intro d T n h0 h1 hsub hS x hx G hG
  have hUV := strict_sub_weak d.D (n+1)
  have hdense := h0.dense

  have offC : ∀ G' : JointTest (n+1) d.D.N,
      ContinuousOn (fun y : JointTimes (n+1) => T.off (n+1) (y, G'))
        (jointDomain d.D (n+1) (· ≤ ·)) :=
    fun G' => contOn_slice (h0.offCont.mono (Set.prod_mono hsub (Subset.refl _))) (mem_univ G')
  have termsC : ContinuousOn (fun y : JointTimes (n+1) => T.terms (n+1) (y, G) 1)
      (jointDomain d.D (n+1) (· ≤ ·)) :=
    (continuous_apply (1 : Fin 8)).comp_continuousOn (contOn_slice h0.termsCont (mem_univ G))
  have mixC : ContinuousOn (fun y : JointTimes (n+1) => T.mixed (n+1) (y, G))
      (jointDomain d.D (n+1) (· ≤ ·)) :=
    contOn_slice h0.mixedCont (mem_univ G)
  unfold ShortTieOffAt ShortTieSlopeAt
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact eq_on_weak hUV hdense termsC (offC G)
      (fun y hy => (hS y hy G hG).1.1) hx
  · intro c
    exact eq_on_weak hUV hdense (offC (fun w => G w - c)) (offC G)
      (fun y hy => (hS y hy G hG).1.2.1 c) hx
  · intro c
    exact eq_on_weak hUV hdense (offC (fun w => c * G w)) (continuousOn_const.mul (offC G))
      (fun y hy => (hS y hy G hG).1.2.2 c) hx
  · intro W hW
    have hφc : Continuous (fun y : JointTimes (n+1) =>
        ((shortTieAppend y, y.2), shortTieChild d.D G y.2 W)) :=
      ((continuous_append (n+1)).prodMk continuous_snd).prodMk
        ((continuous_child d.D G W).comp continuous_snd)
    have hmaps : MapsTo (fun y : JointTimes (n+1) =>
        ((shortTieAppend y, y.2), shortTieChild d.D G y.2 W))
        (jointDomain d.D (n+1) (· ≤ ·))
        (jointContinuation d.D (n+1) (· ≤ ·) ×ˢ (univ : Set (JointTest (n+1+1) d.D.N))) :=
      fun y hy => Set.mk_mem_prod (append_mem_cont d.D n y hy) (mem_univ _)
    have hSl : ContinuousOn (fun y : JointTimes (n+1) =>
        W * T.slope (n+1+1) ((shortTieAppend y, y.2), shortTieChild d.D G y.2 W))
        (jointDomain d.D (n+1) (· ≤ ·)) :=
      continuousOn_const.mul (h1.slopeCont.comp hφc.continuousOn hmaps)
    exact eq_on_weak hUV hdense mixC hSl (fun y hy => (hS y hy G hG).2 W hW) hx

end SKSharp.Short.Proofs
