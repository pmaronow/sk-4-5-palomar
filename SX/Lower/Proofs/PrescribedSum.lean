module
public import SX.Lower.Statements.Prescribed

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open SKSharp.Heat (ClockLevel)
open SKSharp.Heat.Placement SKSharp.Low SKUpper

private theorem p11_sum_abs_le {α : Type} (l : List α) (f : α → ℝ) (c : ℝ)
    (h : ∀ a ∈ l, |f a| ≤ c) : |(l.map f).sum| ≤ (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    calc |f a + (l.map f).sum| ≤ |f a| + |(l.map f).sum| := abs_add_le _ _
      _ ≤ c + (l.length : ℝ) * c := add_le_add ha hl
      _ = ((l.length : ℝ) + 1) * c := by ring

private theorem p11_section {F : ℝ → Level → Level → ℝ}
    (hF : Measurable (fun t : ℝ × Level × Level => F t.1 t.2.1 t.2.2)) (x : ℝ) :
    Measurable (Function.uncurry (F x)) :=
  hF.comp (measurable_const.prodMk measurable_id)

private theorem p11_press_nonneg (ν : Measure Level) (K : Level → Level → ℝ)
    (hK : ∀ q z, 0 ≤ K q z) : 0 ≤ press ν K := by
  unfold press
  exact add_nonneg (integral_nonneg fun q => hK q q)
    (integral_nonneg fun q => integral_nonneg fun z => hK q z)

private theorem p11_free_mass_le (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  have h0 : 0 < D.s := D.floorRange.1
  have h1 : D.s ≤ 1 / 2 := D.floorRange.2
  rw [measureReal_def, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith)]
  linarith

private theorem p11_price_add3 (d C₁ C₂ M : ℕ) :
    SKSharp.Sides.price d (C₁ + C₂ + M) =
      SKSharp.Sides.price d C₁ * SKSharp.Sides.price d C₂ * (2:ℝ) ^ (M * (d + 1) ^ 2) := by
  unfold SKSharp.Sides.price
  rw [← pow_add, ← pow_add]
  congr 1
  ring

private theorem p11_final_chain (β a b c r p : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : (3 / 4 : ℝ) * β ^ 6 * a * b ≤ c) :
    (β ^ 2 / 2) ^ 3 * (a * ((b * r) * (r ^ 2 + 36 * p))) / 6 ≤ c * r * (r ^ 2 + p) := by
  have hK : 0 ≤ (β ^ 2 / 2) ^ 3 * a * b * r / 6 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (div_nonneg (sq_nonneg β) (by norm_num)) 3) ha) hb) hr) (by norm_num)
  have key : r ^ 2 + 36 * p ≤ 36 * (r ^ 2 + p) := by nlinarith [sq_nonneg r]
  calc (β ^ 2 / 2) ^ 3 * (a * ((b * r) * (r ^ 2 + 36 * p))) / 6
      = ((β ^ 2 / 2) ^ 3 * a * b * r / 6) * (r ^ 2 + 36 * p) := by ring
    _ ≤ ((β ^ 2 / 2) ^ 3 * a * b * r / 6) * (36 * (r ^ 2 + p)) :=
        mul_le_mul_of_nonneg_left key hK
    _ = ((3 / 4 : ℝ) * β ^ 6 * a * b) * r * (r ^ 2 + p) := by ring
    _ ≤ c * r * (r ^ 2 + p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hr)
          (add_nonneg (sq_nonneg r) hp)

private theorem p11_abs_slots {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    {F : Times → ℝ} (hF : SKSharp.Heat.Placement.Regular F) (L : List ClockLevel) (σ : Times) :
    |integrateSlots ν F L σ| ≤ integrateSlots ν (fun τ => |F τ|) L σ := by
  have h := integrateSlots_abs_difference ν L F (fun _ => (0:ℝ)) hF (regular_const 0) σ
  simpa only [sub_zero, integrateSlots_constant, mul_zero] using h

private theorem p11_route_term {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) (L : List ClockLevel) {F S : Times → ℝ}
    (hF : SKSharp.Heat.Placement.Regular F) (hS : SKSharp.Heat.Placement.Regular S)
    {C0 r T : ℝ} (hC0 : 0 ≤ C0)
    (hpt : ∀ τ, |F τ| ≤ C0 * (r ^ 2 + S τ))
    (hint : ∀ σ, integrateSlots ν S L σ ≤ T) (σ : Times) :
    |integrateSlots ν F L σ| ≤ C0 * (r ^ 2 + T) := by
  have hG : SKSharp.Heat.Placement.Regular (fun τ => C0 * r ^ 2 + C0 * S τ) :=
    (regular_const (C0 * r ^ 2)).add (regular_mul (regular_const C0) hS)
  have h1 : |integrateSlots ν F L σ| ≤
      integrateSlots ν (fun τ => C0 * r ^ 2 + C0 * S τ) L σ :=
    (p11_abs_slots hF L σ).trans
      (integrateSlots_mono ν L (fun τ => |F τ|) (fun τ => C0 * r ^ 2 + C0 * S τ)
        (fun τ => abs_nonneg _) hG (fun τ => (hpt τ).trans_eq (by ring)) σ)
  have h2 : integrateSlots ν (fun τ => C0 * r ^ 2 + C0 * S τ) L σ =
      integrateSlots ν (fun _ => C0 * r ^ 2) L σ + integrateSlots ν (fun τ => C0 * S τ) L σ :=
    integrateSlots_add ν L (fun _ => C0 * r ^ 2) (fun τ => C0 * S τ)
      (regular_const _) (regular_mul (regular_const C0) hS) σ
  have h3 : integrateSlots ν (fun _ => C0 * r ^ 2) L σ = ν.real univ ^ L.length * (C0 * r ^ 2) :=
    integrateSlots_constant ν L _ σ
  have h4 : integrateSlots ν (fun τ => C0 * S τ) L σ = C0 * integrateSlots ν S L σ :=
    integrateSlots_factor ν L (fun _ => C0) S (fun _ _ _ _ => rfl) σ
  have hpow : ν.real univ ^ L.length ≤ 1 := pow_le_one₀ measureReal_nonneg hm
  have h5 : ν.real univ ^ L.length * (C0 * r ^ 2) ≤ C0 * r ^ 2 :=
    mul_le_of_le_one_left (mul_nonneg hC0 (sq_nonneg r)) hpow
  have h6 : C0 * integrateSlots ν S L σ ≤ C0 * T := mul_le_mul_of_nonneg_left (hint σ) hC0
  linarith

private theorem p11_route_sum {α : Type} {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) (K : Level → Level → ℝ)
    (hSl : ∀ L : List Level, L.Nodup → L.length ≤ 6 → ∀ σ : Times,
      SKSharp.Heat.Placement.Regular (slots K L) ∧
        integrateSlots ν (slots K L) L σ ≤ 36 * press ν K)
    (rs : List α) (F : α → Times → ℝ) (Lf : α → List ClockLevel) {C0 r : ℝ} (hC0 : 0 ≤ C0)
    (hL : ∀ a ∈ rs, (Lf a).length ≤ 6 ∧ (Lf a).Nodup ∧ SKSharp.Heat.Placement.Regular (F a))
    (hpt : ∀ a ∈ rs, ∀ τ, |F a τ| ≤ C0 * (r ^ 2 + slots K (Lf a) τ)) :
    |(rs.map fun a => integrateSlots ν (F a) (Lf a) id).sum| ≤
      (rs.length : ℝ) * (C0 * (r ^ 2 + 36 * press ν K)) := by
  apply p11_sum_abs_le
  intro a ha
  obtain ⟨h6, hnd, hreg⟩ := hL a ha
  exact p11_route_term hm (Lf a) hreg (hSl (Lf a) hnd h6 id).1 hC0 (hpt a ha)
    (fun σ => (hSl (Lf a) hnd h6 σ).2) id

set_option maxHeartbeats 800000 in
public theorem PrescribedSum : SKSharp.Low.PrescribedSumStatement := by
  unfold SKSharp.Low.PrescribedSumStatement
  intro hI hGate hRoute hPanel hCover hSlots
  unfold SKSharp.Low.PrescribedGateStatement at hGate
  unfold SKSharp.Low.PrescribedRouteStatement at hRoute
  unfold SKSharp.Low.PrescribedPanelStatement at hPanel
  unfold SKSharp.Low.CoverRegularStatement at hCover
  unfold SKSharp.Low.CoverSlotsStatement at hSlots
  unfold SKSharp.Low.PrescribedBoundStatement SKSharp.Low.Uniform
  intro P
  obtain ⟨CR, hRP⟩ := hRoute hI P
  obtain ⟨CP, hPP⟩ := hPanel P
  have hGP := hGate hI P
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((3 / 4 : ℝ) * P.β ^ 6) (by norm_num : (1:ℝ) < 2)
  refine ⟨CR + CP + M, ?_⟩
  unfold SKSharp.Low.Along at hGP hRP hPP ⊢
  filter_upwards [hGP.and (hRP.and hPP)] with b hb
  filter_upwards [hb.1, hb.2.1, hb.2.2] with n h1 h2 h3
  intro X hXb hXn s hs e x hx
  have hG' := h1 X hXb hXn s hs e x hx
  have hR' := h2 X hXb hXn s hs e x hx
  have hP' := h3 X hXb hXn s hs e x hx
  obtain ⟨hcm, Bc, hBc⟩ := hCover P X s e
  have hfin : IsFiniteMeasure (freeMeasure X.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hK : SKSharp.Low.boundedKernel (X.cover s e x) := by
    unfold SKSharp.Low.boundedKernel
    exact ⟨p11_section (F := fun y q z => X.cover s e y q z) hcm x, Bc,
      fun q z => hBc x q z⟩
  have hSl : ∀ L : List Level, L.Nodup → L.length ≤ 6 → ∀ σ : Times,
      SKSharp.Heat.Placement.Regular (slots (X.cover s e x) L) ∧
        integrateSlots (freeMeasure X.D) (slots (X.cover s e x) L) L σ ≤
          36 * press (freeMeasure X.D) (X.cover s e x) :=
    fun L hnd hlen σ =>
      hSlots (freeMeasure X.D) hfin (p11_free_mass_le X.D) (X.cover s e x) hK L hnd hlen σ
  have hpress : 0 ≤ press (freeMeasure X.D) (X.cover s e x) :=
    p11_press_nonneg _ _ (fun q z => (hBc x q z).1)
  have hr : 0 ≤ X.r := (SKSharp.radius_pos (n := X.n) (by have := X.hn; omega)).le
  have hα0 : 0 ≤ X.Q.alpha / 2 :=
    div_nonneg (SKSharp.Heat.CompactRow.alpha_pos X.Q).le (by norm_num)
  have hβ : X.Q.beta = P.β := X.hβ
  have hαb : X.Q.alpha ≤ P.β ^ 2 := by
    have h := SKSharp.Heat.Sites.alpha_le X.Q
    rw [hβ] at h
    exact h

  have hA : ∀ A : SKSharp.Cavity.Labels, A.card = 3 → |X.pRun s e x A| ≤
      SKSharp.Sides.price (depth s) CR * ((SKSharp.Sides.price (depth s) CP * X.r) *
        (X.r ^ 2 + 36 * press (freeMeasure X.D) (X.cover s e x))) := by
    intro A hA3
    obtain ⟨l, hpl, hlen, hall, hrun⟩ := hR' A hA3
    have hpt : ∀ R ∈ routes 0 l (X.initial s e x), ∀ τ : Times,
        |X.pRoute s e x A R τ| ≤ (SKSharp.Sides.price (depth s) CP * X.r) *
          (X.r ^ 2 + slots (X.cover s e x) R.freeSlots τ) :=
      fun R hR τ => hP' A hA3 l hpl R hR τ
    have hC0 : 0 ≤ SKSharp.Sides.price (depth s) CP * X.r :=
      mul_nonneg (SKSharp.Sides.price_pos _ _).le hr
    have hB0 : 0 ≤ (SKSharp.Sides.price (depth s) CP * X.r) *
        (X.r ^ 2 + 36 * press (freeMeasure X.D) (X.cover s e x)) :=
      mul_nonneg hC0 (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hpress))
    have hsum := p11_route_sum (p11_free_mass_le X.D) (X.cover s e x)
      hSl (routes 0 l (X.initial s e x)) (fun R => X.pRoute s e x A R)
      (fun R => R.freeSlots) hC0 hall hpt
    rw [hrun]
    exact hsum.trans (mul_le_mul_of_nonneg_right hlen hB0)

  have hpool : |SKSharp.Cavity.poolAverage (Finset.range 4) 3
      (fun A => (X.Q.alpha / 2) ^ A.card * X.pRun s e x A)| ≤
      (P.β ^ 2 / 2) ^ 3 * (SKSharp.Sides.price (depth s) CR *
        ((SKSharp.Sides.price (depth s) CP * X.r) *
          (X.r ^ 2 + 36 * press (freeMeasure X.D) (X.cover s e x)))) := by
    apply SKSharp.Cavity.abs_poolAverage_le (Finset.range 4) (by simp)
    intro S hS
    obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.mp hS
    have hpow : (X.Q.alpha / 2) ^ 3 ≤ (P.β ^ 2 / 2) ^ 3 :=
      pow_le_pow_left₀ hα0 (by linarith) 3
    have hbnd := hA S hSc
    rw [hSc, abs_mul, abs_of_nonneg (pow_nonneg hα0 3)]
    calc (X.Q.alpha / 2) ^ 3 * |X.pRun s e x S|
        ≤ (P.β ^ 2 / 2) ^ 3 * |X.pRun s e x S| :=
          mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ ≤ (P.β ^ 2 / 2) ^ 3 * (SKSharp.Sides.price (depth s) CR *
          ((SKSharp.Sides.price (depth s) CP * X.r) *
            (X.r ^ 2 + 36 * press (freeMeasure X.D) (X.cover s e x)))) :=
          mul_le_mul_of_nonneg_left hbnd (pow_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) 3)
  have hfinal : |X.prescribed s e x| ≤ (P.β ^ 2 / 2) ^ 3 * (SKSharp.Sides.price (depth s) CR *
      ((SKSharp.Sides.price (depth s) CP * X.r) *
        (X.r ^ 2 + 36 * press (freeMeasure X.D) (X.cover s e x)))) / 6 := by
    have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hG', h6, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith [hpool]

  have hprice : (3 / 4 : ℝ) * P.β ^ 6 * SKSharp.Sides.price (depth s) CR *
      SKSharp.Sides.price (depth s) CP ≤ SKSharp.Sides.price (depth s) (CR + CP + M) := by
    rw [p11_price_add3]
    have hM2 : (2:ℝ) ^ M ≤ (2:ℝ) ^ (M * (depth s + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num)
        (le_mul_of_one_le_right (Nat.zero_le M) (Nat.one_le_pow _ _ (Nat.succ_pos _)))
    have hpos : 0 ≤ SKSharp.Sides.price (depth s) CR * SKSharp.Sides.price (depth s) CP :=
      (mul_pos (SKSharp.Sides.price_pos _ _) (SKSharp.Sides.price_pos _ _)).le
    calc (3 / 4 : ℝ) * P.β ^ 6 * SKSharp.Sides.price (depth s) CR *
          SKSharp.Sides.price (depth s) CP
        = ((3 / 4 : ℝ) * P.β ^ 6) *
            (SKSharp.Sides.price (depth s) CR * SKSharp.Sides.price (depth s) CP) := by ring
      _ ≤ (2:ℝ) ^ M * (SKSharp.Sides.price (depth s) CR * SKSharp.Sides.price (depth s) CP) :=
          mul_le_mul_of_nonneg_right hM.le hpos
      _ ≤ (2:ℝ) ^ (M * (depth s + 1) ^ 2) *
            (SKSharp.Sides.price (depth s) CR * SKSharp.Sides.price (depth s) CP) :=
          mul_le_mul_of_nonneg_right hM2 hpos
      _ = SKSharp.Sides.price (depth s) CR * SKSharp.Sides.price (depth s) CP *
            (2:ℝ) ^ (M * (depth s + 1) ^ 2) := by ring
  have hchain := p11_final_chain P.β (SKSharp.Sides.price (depth s) CR)
    (SKSharp.Sides.price (depth s) CP) (SKSharp.Sides.price (depth s) (CR + CP + M))
    X.r (press (freeMeasure X.D) (X.cover s e x)) hr hpress
    (SKSharp.Sides.price_pos _ _).le (SKSharp.Sides.price_pos _ _).le hprice
  exact hfinal.trans hchain

end SKSharp.Lower.Proofs
