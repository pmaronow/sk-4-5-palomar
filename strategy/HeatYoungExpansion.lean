module
public import HeatYoungPrice
public import HeatRestrictedTaylor

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

def jointRemainderFactor (d : ℝ) (r ℓ : ℕ) : ℝ :=
  (r+2:ℝ)*2^((r+2)^2)*partitionLoss d (ℓ+2*(r+1))

def jointRowMass (r ℓ : ℕ) : ℝ :=
  (2*((ℓ:ℝ)+2*(r+1:ℝ)))^(2*(r+1))

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

abbrev originalSquare {base : P.MarkTree O} (H R : (O → Configuration n) → ℝ) : ℝ :=
  (P.normalizer (O := O) 1)⁻¹ * P.W (fun w => H w*(R w)^2) (fun _ => 1) false ∅ ∅ base 1

theorem originalSquare_nonneg {base : P.MarkTree O} (H R : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w) :
    0≤P.originalSquare (base := base) H R := by
  have h := P.one_jointValue_nonneg (M := active (O := O) ∅)
    (F := P.markedJointTest (fun w => H w*(R w)^2) (fun _ => 1) false ∅ ∅ base) ?_ 1 base
  · exact mul_nonneg (inv_nonneg.mpr (Cascade.rootNormalizer_pos _ _).le) h
  · intro a
    unfold markedJointTest markedJointTestOn restPart lastPart
    simp only [Finset.prod_empty,mul_one,Bool.false_eq_true,ite_false]
    exact mul_nonneg (hH _) (sq_nonneg _)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
theorem finiteYoungExpansion (H R : (O → Configuration n) → ℝ) (hH : ∀ w, 0≤H w)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1) (hn : 0<n) (hα : P.alpha≠0)
    (base : P.MarkTree O) (hBase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    (pool : Labels) (k₀ : ℕ) (hpool : k₀+1 ≤ pool.card) {u : ℝ} (hu : 0<u) :
    let D := P.finiteMarkedNormalized (fun w => H w*R w) L hn hα base hBase
    |D.W true ∅ ∅ base 1 - ∑ j ∈ Finset.range (k₀+1),
      poolAverage pool j (fun S => D.K.apply S base (fun t => cumulant (D.m t) S * D.W false S ∅ t 1)) / (j ! : ℝ)| ≤
      jointRemainderFactor P.scalarRate k₀ (leaves P.rootIndex base) *
        ((u/2)*(jointRowMass k₀ (leaves P.rootIndex base)*P.originalSquare (base := base) H R) +
          (1/(2*u))*(∑ A ∈ pool.powersetCard (k₀+1),
            variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) base
              (P.normalizedPower H A (fun _ => 2)))) := by
  let D := P.finiteMarkedNormalized (fun w => H w*R w) L hn hα base hBase
  let q := leaves P.rootIndex base
  let c : ℝ := 2^((k₀+2)^2)
  let K := partitionLoss P.scalarRate (q+2*(k₀+1))
  let z := P.originalSquare (base := base) H R
  let J (A : Labels) := P.normalizedPower H A (fun _ => 2)
  let V (A : Labels) := variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) base (J A)
  let VV := ∑ A ∈ pool.powersetCard (k₀+1), V A
  let M := c*K*((u/2)*(jointRowMass k₀ q*z)+(1/(2*u))*VV)
  have hc : 1≤c := one_le_pow₀ (by norm_num)
  have hK : 0≤K := (Real.exp_pos _).le
  have hz : 0≤z := P.originalSquare_nonneg H R hH
  have hV (A : Labels) : 0≤V A :=
    P.signedGrid.nonneg (tags marks A) hLive _ (P.normalizedPower_nonneg H hH A (fun _ => 2))
  have hVV : 0≤VV := Finset.sum_nonneg (fun A _ => hV A)
  have hM : 0≤M := by
    have : 0≤jointRowMass k₀ q := by unfold jointRowMass; positivity
    have hc₀ : 0≤c := zero_le_one.trans hc
    unfold M
    positivity
  have hKern : D.K = Kernel.ofChoices P.mass P.rootIndex (P.mass P.rootIndex) (marks (O := O)) := rfl
  have hW (A : Labels) (hA : A.card=k₀+1) (B : P.MarkTree O)
      (hR : Reach P.rootIndex (tags marks A) base B) (b : Bool) (U : Labels) (ζ : ℝ) (hζ : ζ∈I) :
      |D.W b A U B ζ| ≤ K*((u/2)*z+(1/(2*u))*J A B) := by
    have hq := hR.leaves_le
    rw [tags_len (fun _ => rfl),hA] at hq
    exact P.normalizedW_young hn hα H R hH L hL hBase hLive hR b U hu hζ hq
  have hbound (A : Labels) (hA : A ∈ pool.powersetCard (k₀+1))
      (F : P.MarkTree O → ℝ) (hF : ∀ B, Reach P.rootIndex (tags marks A) base B →
          |F B| ≤ c*(K*((u/2)*z+(1/(2*u))*J A B))) :
      |D.K.apply A base F| ≤ M := by
    rw [hKern,apply_choices]
    let S := variationSum P.mass P.rootIndex (P.mass P.rootIndex) (tags (marks (O := O)) A) base
    have h := P.signedGrid.dominate hLive hF
    change |many P.mass P.rootIndex (P.mass P.rootIndex) (tags marks A) base F| ≤
      S (fun B => c*(K*((u/2)*z+(1/(2*u))*J A B))) at h
    let R₀ := 2*((q:ℝ)+2*(k₀+1:ℝ))
    have hl : (tags (marks (O := O)) A).length = 2*(k₀+1) := by
      rw [tags_len (fun _ => rfl),(Finset.mem_powersetCard.mp hA).2]
    have hb : 2*(q+((tags (marks (O := O)) A).length:ℝ)) ≤ R₀ := by rw [hl]; push_cast; rfl
    have hmass : S (fun _ => 1) ≤ jointRowMass k₀ q := by
      have h := P.signedGrid.mass (tags (marks (O := O)) A) hLive hb
      rw [hl] at h
      exact h
    have hJ : S (J A) ≤ VV := Finset.single_le_sum (fun A _ => hV A) hA
    have he : S (fun B => c*(K*((u/2)*z+(1/(2*u))*J A B))) =
        c*K*((u/2)*(S (fun _ => 1)*z)+(1/(2*u))*S (J A)) := by
      have hs : FiniteSum S := finite_variationSum ..
      have hConst : S (fun _ => z) = z*S (fun _ => 1) := by
        simpa only [mul_one] using hs.mul z (fun _ => 1)
      rw [hs.mul c _,hs.mul K _,hs.add (fun _ => (u/2)*z) (fun B => (1/(2*u))*J A B),
        hs.mul (u/2) (fun _ => z),hs.mul (1/(2*u)) (J A),hConst]
      ring
    rw [he] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hmass hz) (by positivity)) (mul_le_mul_of_nonneg_left hJ (by positivity)))
      (mul_nonneg (zero_le_one.trans hc) hK)
  refine (D.expansion_pool pool k₀ hpool M (fun _ => M) ?_ ?_).trans ((factorial_budget k₀ hM).trans_eq ?_)
  · intro A ha hCard ζ hζ
    unfold Marked.B
    apply hbound A (Finset.mem_powersetCard.mpr ⟨ha,hCard⟩)
    intro B hB
    exact (hW A hCard B hB true A ζ hζ).trans (le_mul_of_one_le_left
      (by positivity [P.normalizedPower_nonneg H hH A (fun _ => 2) B]) hc)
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
