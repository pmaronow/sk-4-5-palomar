module
public import HeatAbsoluteTransfer

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
theorem finiteAbsoluteExpansion (F : (O → Configuration n) → ℝ)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1) (hn : 0<n) (hα : P.alpha≠0)
    (base : P.MarkTree O) (hBase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    (pool : Labels) (k₀ : ℕ) (hpool : k₀+1 ≤ pool.card) :
    let D := P.finiteMarkedNormalized F L hn hα base hBase
    |D.W true ∅ ∅ base 1 - ∑ j ∈ Finset.range (k₀+1),
      poolAverage pool j (fun S => D.K.apply S base (fun t => cumulant (D.m t) S * D.W false S ∅ t 1)) / (j ! : ℝ)| ≤
      jointRemainderFactor P.scalarRate k₀ (leaves P.rootIndex base) *
        (∑ A ∈ pool.powersetCard (k₀+1),
            variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) base
              (P.normalizedPower (fun w => |F w|) A (fun _ => 1))) := by
  let H w := |F w|
  have hH : ∀ w, 0 ≤ H w := fun _ => abs_nonneg _
  let D := P.finiteMarkedNormalized F L hn hα base hBase
  let q := leaves P.rootIndex base
  let c : ℝ := 2^((k₀+2)^2)
  let K := partitionLoss P.scalarRate (q+2*(k₀+1))
  let J (A : Labels) := P.normalizedPower H A (fun _ => 1)
  let V (A : Labels) := variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) base (J A)
  let VV := ∑ A ∈ pool.powersetCard (k₀+1), V A
  let M := c*K*VV
  have hc : 1≤c := one_le_pow₀ (by norm_num)
  have hK : 0≤K := (Real.exp_pos _).le
  have hV (A : Labels) : 0≤V A :=
    P.signedGrid.nonneg (tags marks A) hLive _ (P.normalizedPower_nonneg H hH A (fun _ => 1))
  have hVV : 0≤VV := Finset.sum_nonneg (fun A _ => hV A)
  have hM : 0≤M := by
    have hc₀ : 0≤c := zero_le_one.trans hc
    unfold M
    positivity
  have hKern : D.K = Kernel.ofChoices P.mass P.rootIndex (P.mass P.rootIndex) (marks (O := O)) := rfl
  have hW (A : Labels) (hA : A.card=k₀+1) (B : P.MarkTree O)
      (hR : Reach P.rootIndex (tags marks A) base B) (b : Bool) (U : Labels) (ζ : ℝ) (hζ : ζ∈I) :
      |D.W b A U B ζ| ≤ K*J A B := by
    have hq := hR.leaves_le
    rw [tags_len (fun _ => rfl),hA] at hq
    exact P.normalizedW_abs hn hα F L hL hBase hLive hR b U hζ hq
  have hbound (A : Labels) (hA : A ∈ pool.powersetCard (k₀+1))
      (F : P.MarkTree O → ℝ) (hF : ∀ B, Reach P.rootIndex (tags marks A) base B →
          |F B| ≤ c*(K*J A B)) :
      |D.K.apply A base F| ≤ M := by
    rw [hKern,apply_choices]
    let S := variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags (marks (O := O)) A) base
    have h := P.signedGrid.dominate hLive hF
    change |many P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) base F| ≤
      S (fun B => c*(K*J A B)) at h
    have hJ : S (J A) ≤ VV := Finset.single_le_sum (fun A _ => hV A) hA
    have hs : FiniteSum S := finite_variationSum ..
    rw [hs.mul c _,hs.mul K (J A),← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hJ (mul_nonneg (zero_le_one.trans hc) hK))
  refine (D.expansion_pool pool k₀ hpool M (fun _ => M) ?_ ?_).trans ((factorial_budget k₀ hM).trans_eq ?_)
  · intro A ha hCard ζ hζ
    unfold Marked.B
    apply hbound A (Finset.mem_powersetCard.mpr ⟨ha,hCard⟩)
    intro B hB
    exact (hW A hCard B hB true A ζ hζ).trans (le_mul_of_one_le_left
      (by positivity [P.normalizedPower_nonneg H hH A (fun _ => 1) B]) hc)
  · intro S V hSV hd hCard ζ hζ
    have hA : (S ∪ V).card=k₀+1 := (Finset.card_union_of_disjoint hd).trans hCard
    unfold Marked.C
    apply hbound (S ∪ V) (Finset.mem_powersetCard.mpr ⟨hSV,hA⟩)
    intro B hB
    have hNorm (b : Bool) (U : Labels) (hU : U ⊆ S ∪ V) : |D.m B b U| ≤ 1 :=
      P.abs_scalarMoment_bound L le_rfl hL b (reach_valid hBase hB)
    have he := abs_cumulant_le (D.m B) zero_le_one (A := S)
      (fun U hu => hNorm true U (hu.trans Finset.subset_union_left))
      (fun U hu => hNorm false U (hu.trans Finset.subset_union_left))
    have hc' : |cumulant (D.m B) S| ≤ c := by
      rw [one_mul] at he
      exact he.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2))
    rw [abs_mul]
    exact mul_le_mul hc' (hW (S ∪ V) hA B hB false V ζ hζ) (abs_nonneg _) (zero_le_one.trans hc)
  · unfold M c K jointRemainderFactor
    ring

end SKRow.Schedule
end
end SKSharp.Heat
