module
public import UShortActualProductSquares
public import UShortWeightedSums

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale

def normalizedRankProduct {T J : Type*} [Fintype J] (D : Trial)
    (ζ : Measure Level) (x : T → ℝ) (q : T → Level) (H W : ℝ)
    (u : J → Option ℝ) (flags : J → Bool) (z : T) (p : Sample D) :=
  ∏ j, normalizedSlot H W (flags j) (rawPlanted D (rankHistoryMark ζ x q (u j) z) p)

theorem normalizedRankProduct_joint {T J : Type*} [MeasurableSpace T] [Fintype J]
    (D : Trial) (ζ : Measure Level) [IsFiniteMeasure ζ] {x : T → ℝ} {q : T → Level}
    (hx : Measurable x) (hq : Measurable q) {H W : ℝ} (hH : 0 < H) (hW : 0 < W)
    (u : J → Option ℝ) (flags : J → Bool) :
    Measurable (Function.uncurry (normalizedRankProduct D ζ x q H W u flags)) := by
  have hMark (j : J) : Measurable (rankHistoryMark ζ x q (u j)) := by
    rcases hEq : u j with _ | l
    · simpa only [hEq,rankHistoryMark] using hq
    · simpa only [hEq,rankHistoryMark] using (rankMark_measurable ζ l).comp hx
  have he : Function.uncurry (normalizedRankProduct D ζ x q H W u flags) =
      markedProductTest D (fun j => rankHistoryMark ζ x q (u j)) (fun _ => 1)
        (fun j => normalizedSlot H W (flags j)) (rawPlanted D) := by
    funext p
    simp only [normalizedRankProduct,Function.uncurry,markedProductTest,one_mul]
  rw [he]
  exact markedProductTest_joint D hMark measurable_const
    (fun j => (normalizedSlot_lipschitz hH hW (flags j)).continuous.measurable) (rawPlanted_joint D)

theorem normalizedRankProduct_bound {T J : Type*} [Fintype J] (D : Trial)
    (ζ : Measure Level) (x : T → ℝ) (q : T → Level) {H W : ℝ} (hH : 0 < H) (hW : 0 < W)
    (u : J → Option ℝ) (flags : J → Bool) (z : T) (p : Sample D) :
    |normalizedRankProduct D ζ x q H W u flags z p| ≤ ∏ j,normalizedSlotRange W (flags j) := by
  rw [normalizedRankProduct,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => normalizedSlot_range hH hW (flags j) _

set_option maxHeartbeats 2300000 in
theorem trial_rank_weighted_history_square {T : Type*} [MeasurableSpace T] {β top C Q : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      let H := rankWidth (radius n) A
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        MomentTrial D → ∀ m : ℕ, ((8*m:ℕ):ℝ) ≤ (root n)⁻¹ →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ t ∂ν, t ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
          ∀ {χ : Measure T} [IsFiniteMeasure χ] {x : T → ℝ} {q : T → Level},
            Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
            (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
            χ.real univ ≤ 2*v →
            ∀ {B : Type} [Fintype B] (len : B → ℕ), (∀ b, 1 ≤ len b ∧ len b ≤ m) →
            ∀ (u : ∀ b, Fin (len b) → Option ℝ) (flags : ∀ b, Fin (len b) → Bool),
              (∀ b j, rankHistoryActive ζ x χ (u b j)) →
              (∀ b j, ∀ᵐ z ∂χ, rankHistoryMark ζ x q (u b j) z ∈ pinCarrier D v) →
              ∀ (a : B → T → ℝ) (P : B → ℝ), (∀ b, Measurable (a b)) →
                (∀ b, 0 < P b) → (∀ b, ∀ᵐ z ∂χ, |a b z| ≤ P b) →
                ∀ {I : Type} [Fintype I], ∀ η : I → Measure T,
                (∀ i, IsFiniteMeasure (η i)) → (∑ i,η i) ≤ χ →
                ∀ w : I → T → ℝ, (∀ i, Measurable (w i)) → (∀ i z, |w i z| ≤ 1) →
                (∑ i,variance (fun p => ∫ z,w i z*
                  (∑ b,a b z*normalizedRankProduct D ζ x q H W (u b) (flags b) z p) ∂(η i))
                    (physicalLaw D)) ≤
                  (Fintype.card B:ℝ)*(∑ b,(P b)^2)*((2:ℝ)^(K*(m+1)^2)*A^8/(M*W^2)) := by
  obtain ⟨K,hK⟩ := trial_rank_history_square (T:=T) hβ hC hQ hTop
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hK] with n hn hSq
  intro ρ hρ ht O hO hOrd μ hp
  dsimp only
  intro Δ hCDF hΔ hEarly v hv hv₁ hD m hm ν ζ hνI hζI hν hBand hζ χ hχI x q hx hq hχq hqζ hx₀ hLinked
    hMass B hB len hLen u flags hActive hCarrier a P ha hP hPa I hI η hηI hη w hw hWgt
  let _ : ∀ i, IsFiniteMeasure (η i) := hηI
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let H := rankWidth (radius n) A
  let M := clockMass D.N D.β D.ρ
  let S := (2:ℝ)^(K*(m+1)^2)*A^8/(M*W^2)
  let F (b : B) := normalizedRankProduct D ζ x q H W (u b) (flags b)
  have hr := radius_pos (show 0 < n by omega)
  have hA : 1 ≤ A := one_le_div (sq_pos_of_pos hr) |>.mpr hρ
  have hW : 0 < W := by unfold W width; positivity
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hM := Energy.clockMass_pos D hD.2.2.1
  have hEach (b : B) (d : I → T → ℝ) (hd : ∀ i, Measurable (d i))
      (hdB : ∀ i z, |d i z| ≤ 1) :
      (∑ i,variance (fun p => ∫ z,d i z*F b z p ∂(η i)) (physicalLaw D)) ≤ S := by
    have hOrder : ((8*len b:ℕ):ℝ) ≤ ((8*m:ℕ):ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 8 (hLen b).2)
    have hSmall : ((8*len b:ℕ):ℝ) ≤ (root n)⁻¹ := hOrder.trans hm
    have h := hSq ρ hρ ht O hO hOrd μ hp Δ hCDF hΔ hEarly v hv hv₁ hD
      (J:=Fin (len b)) (by simpa only [Fintype.card_fin] using (hLen b).1)
      (by simpa only [Fintype.card_fin] using hSmall) hν hBand hζ hx hq hχq hqζ hx₀ hLinked
      (u b) (hActive b) (hCarrier b) hMass η hηI hη (flags b) d hd hdB
    have he : K*(len b+1)^2 ≤ K*(m+1)^2 := by gcongr; exact (hLen b).2
    have hExp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
    have h' : (∑ i,variance (fun p => ∫ z,d i z*F b z p ∂(η i)) (physicalLaw D)) ≤
        (2:ℝ)^(K*(len b+1)^2)*A^8/(M*W^2) := by
      simpa only [F,normalizedRankProduct,markedProductTest,Fintype.card_fin,D,A,W,H,M] using h
    exact h'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (by positivity))
      (mul_nonneg hM.le (sq_nonneg W)))
  let _ : IsProbabilityMeasure (physicalLaw D) := QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  have h := partition_variance_weighted_sum_le (physicalLaw D) χ η hη Finset.univ F
    (fun b _ => normalizedRankProduct_joint D ζ hx hq hH hW (u b) (flags b))
    (fun b _ => normalizedRankProduct_bound D ζ x q hH hW (u b) (flags b)) a (fun b _ => ha b)
    (fun b _ => hP b) (fun b _ => hPa b) w hw hWgt (fun b _ => hEach b)
  rw [← Finset.sum_mul,← mul_assoc] at h
  simpa only [Finset.card_univ,F,D,A,W,H,M,S] using h

end
end SKSharp.UpperFlank
