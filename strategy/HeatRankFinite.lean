module
public import HeatRankYoung

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames Signed Cavity

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

abbrev rankVariation (A : Labels) (T : P.MarkTree O) :=
  variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) T

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in

theorem finiteRankYoungExpansion (H R : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1) (hn : 0<n) (hα : P.alpha≠0)
    (base : P.MarkTree O) (hBase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    (c : ℕ → P.MarkTree O → ℝ) (hc : ∀ i T, 0<c i T) {u : ℝ} (hu : 0<u) :
    let A := Finset.range 2
    let D := P.finiteMarkedNormalized (fun w => H w*R w) L hn hα base hBase
    |D.W true ∅ ∅ base 1 - ∑ j ∈ Finset.range 2,
      poolAverage A j (fun S => D.K.apply S base (fun t => cumulant (D.m t) S * D.W false S ∅ t 1)) / (j ! : ℝ)| ≤
      jointRemainderFactor P.scalarRate 1 (leaves P.rootIndex base) *
        ((u/2)*(P.rankVariation A base (P.rankMassTest c A)*P.originalSquare (base := base) H R) +
          (1/(2*u))*P.rankVariation A base (P.rankFourthTest c H A)) := by
  let A := Finset.range 2
  let D := P.finiteMarkedNormalized (fun w => H w*R w) L hn hα base hBase
  let q := leaves P.rootIndex base
  let C : ℝ := 2^((1+2)^2:ℕ)
  let K := partitionLoss P.scalarRate (q+4)
  let z := P.originalSquare (base := base) H R
  let S := P.rankVariation A base
  let a := P.rankMassTest c A
  let b := P.rankFourthTest c H A
  let E := C*K*((u/2)*(S a*z)+(1/(2*u))*S b)
  have hC : 1≤C := one_le_pow₀ (by norm_num)
  have hK : 0≤K := (Real.exp_pos _).le
  have hZ := P.originalSquare_nonneg (base := base) H R hH
  have ha (U : P.MarkTree O) : 0≤a U := Finset.sum_nonneg fun i _ => (hc i U).le
  have hb (U : P.MarkTree O) : 0≤b U :=
    Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (hc i U).le)
      (P.normalizedPower_nonneg H hH A (singlePower i 4) U)
  have hSA : 0≤S a := P.signedGrid.nonneg (tags marks A) hLive a ha
  have hSB : 0≤S b := P.signedGrid.nonneg (tags marks A) hLive b hb
  have hE : 0≤E := by unfold E; positivity
  have hCard : A.card=2 := Finset.card_range _
  have hW (B : P.MarkTree O) (hR : Reach P.rootIndex (tags marks A) base B)
      (w : Bool) (U : Labels) (ζ : ℝ) (hζ : ζ∈I) :
      |D.W w A U B ζ|≤K*((u/2)*(a B*z)+(1/(2*u))*b B) := by
    have hq := hR.leaves_le
    rw [tags_len (fun _ => rfl),hCard] at hq
    exact P.normalizedW_rank_young hn hα H R hH L hL hBase hLive hCard hR w U hu hζ hq c hc
  have hKern : D.K = Kernel.ofChoices P.mass P.rootIndex (P.mass P.rootIndex) (marks (O := O)) := rfl
  have hBound (F : P.MarkTree O → ℝ) (hF : ∀ B, Reach P.rootIndex (tags marks A) base B →
      |F B|≤C*(K*((u/2)*(a B*z)+(1/(2*u))*b B))) :
      |D.K.apply A base F|≤E := by
    rw [hKern,apply_choices]
    refine (P.signedGrid.dominate hLive hF).trans_eq ?_
    change S (fun B => C*(K*((u/2)*(a B*z)+(1/(2*u))*b B)))=E
    have hs : FiniteSum S := finite_variationSum ..
    have he : (fun B => a B*z)=fun B => z*a B := funext fun B => mul_comm ..
    unfold E
    rw [hs.mul C _,hs.mul K _,hs.add (fun B => (u/2)*(a B*z)) (fun B => (1/(2*u))*b B),
      hs.mul (u/2) _,hs.mul (1/(2*u)) _,he,hs.mul z _]
    ring
  have eqPool {U : Labels} (hU : U⊆A) (h : U.card=2) : U=A :=
    Finset.eq_of_subset_of_card_le hU (hCard.trans h.symm).le
  refine (D.expansion_pool A 1 (by decide) E (fun _ => E) ?_ ?_).trans ((factorial_budget 1 hE).trans_eq ?_)
  · intro U hU hu' ζ hζ
    obtain rfl := eqPool hU hu'
    unfold Marked.B
    exact hBound _ fun B hB => (hW B hB true A ζ hζ).trans (le_mul_of_one_le_left
      (by positivity [ha B,hb B,hZ]) hC)
  · intro U V hUV hd hCard' ζ hζ
    have hAnn : (U∪V).card=2 := (Finset.card_union_of_disjoint hd).trans hCard'
    have he := eqPool hUV hAnn
    unfold Marked.C
    rw [he]
    apply hBound
    intro B hB
    have hSub : U⊆A := he ▸ Finset.subset_union_left
    have hNorm (w : Bool) (Z : Labels) (_hZ : Z⊆U) : |D.m B w Z|≤1 :=
      P.abs_scalarMoment_bound L le_rfl hL w (reach_valid hBase hB)
    have hc' := abs_cumulant_le (D.m B) zero_le_one (A := U) (hNorm true) (hNorm false)
    have hu' : U.card≤2 := (Finset.card_le_card hSub).trans_eq hCard
    have hc'' : |cumulant (D.m B) U|≤C := by
      rw [one_mul] at hc'
      exact hc'.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2))
    rw [abs_mul]
    exact mul_le_mul hc'' (hW B hB false V ζ hζ) (abs_nonneg _) (zero_le_one.trans hC)
  · unfold E C K jointRemainderFactor S a b A z q
    ring_nf

end
end SKSharp.Heat.SKRow.Schedule
