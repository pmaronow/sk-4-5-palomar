module
public import SX.Short.Statements.ShiftGroups

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical

noncomputable section

private theorem held_la_add {T : Type*} [MeasurableSpace T] {χ : Measure T} {f g : T → ℝ}
    (hf : Integrable f χ) (hg : Integrable g χ) :
    SKSharp.UpperFlank.listAbs χ (fun z => f z + g z) ≤
      SKSharp.UpperFlank.listAbs χ f + SKSharp.UpperFlank.listAbs χ g := by
  unfold SKSharp.UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_add_le (f z) (g z))

private theorem held_la_smul {T : Type*} [MeasurableSpace T] {χ : Measure T} {Y : ℝ}
    (hY : 0 ≤ Y) (F : T → ℝ) :
    SKSharp.UpperFlank.listAbs χ (fun z => Y * F z) =
      Y * SKSharp.UpperFlank.listAbs χ F := by
  unfold SKSharp.UpperFlank.listAbs
  simp only [abs_mul, abs_of_nonneg hY]
  exact integral_const_mul _ _

private theorem held_list_cost {T ι : Type*} [MeasurableSpace T] {χ : Measure T}
    (g : ι → T → ℝ) (c : ℝ) (L : List ι)
    (hL : ∀ i ∈ L, Integrable (g i) χ ∧ SKSharp.UpperFlank.listAbs χ (g i) ≤ c) :
    Integrable (fun z => (L.map fun i => g i z).sum) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => (L.map fun i => g i z).sum) ≤ L.length * c := by
  induction L with
  | nil => simp [SKSharp.UpperFlank.listAbs]
  | cons i L ih =>
    obtain ⟨hi1, hi2⟩ := hL i (by simp)
    obtain ⟨hr1, hr2⟩ := ih (fun j hj => hL j (by simp [hj]))
    have hfun : (fun z => ((i :: L).map fun j => g j z).sum) =
        fun z => g i z + (L.map fun j => g j z).sum := by
      funext z
      simp
    rw [hfun]
    refine ⟨hi1.add hr1, ?_⟩
    refine (held_la_add hi1 hr1).trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [hi2, hr2]

private theorem held_fin_cost {T ι : Type*} [MeasurableSpace T] {χ : Measure T} [Fintype ι]
    (g : ι → T → ℝ) (c : ℝ)
    (hg : ∀ i, Integrable (g i) χ ∧ SKSharp.UpperFlank.listAbs χ (g i) ≤ c) :
    Integrable (fun z => ∑ i, g i z) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => ∑ i, g i z) ≤ (Fintype.card ι : ℝ) * c := by
  have h := held_list_cost g c (Finset.univ : Finset ι).toList (fun i _ => hg i)
  have e : (fun z => ∑ i, g i z) =
      fun z => ((Finset.univ : Finset ι).toList.map fun i => g i z).sum := by
    funext z
    rw [Finset.sum_map_toList]
  have hl : (((Finset.univ : Finset ι).toList.length : ℕ) : ℝ) = (Fintype.card ι : ℝ) := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [e]
  obtain ⟨h1, h2⟩ := h
  rw [hl] at h2
  exact ⟨h1, h2⟩

private theorem held_scale_cost {T : Type*} [MeasurableSpace T] {χ : Measure T} {Y : ℝ}
    (hY : 0 ≤ Y) {F1 F2 : T → ℝ} (h1 : Integrable F1 χ) (h2 : Integrable F2 χ) :
    Integrable (fun z => Y * (F1 z + F2 z)) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => Y * (F1 z + F2 z)) ≤
        Y * (SKSharp.UpperFlank.listAbs χ F1 + SKSharp.UpperFlank.listAbs χ F2) := by
  refine ⟨(h1.add h2).const_mul Y, ?_⟩
  refine (le_of_eq (held_la_smul (χ := χ) hY (fun z => F1 z + F2 z))).trans ?_
  exact mul_le_mul_of_nonneg_left (held_la_add h1 h2) hY

private theorem held_arith (Y N F T X u1 u2 : ℝ) (hY : 0 ≤ Y) (hN : 0 ≤ N) (hF : 0 ≤ F)
    (hX : 0 ≤ X) (hu1 : u1 ≤ X) (hu2 : u2 ≤ X) (hT : Y * (2 * N + F) ≤ T) :
    Y * (N * u1 + F * u2) ≤ T * X := by
  have h1 : N * u1 ≤ N * X := mul_le_mul_of_nonneg_left hu1 hN
  have h2 : F * u2 ≤ F * X := mul_le_mul_of_nonneg_left hu2 hF
  have h3 : Y * (N * u1 + F * u2) ≤ Y * (N * X + F * X) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hY
  have h4 : Y * (N * X + F * X) ≤ Y * (2 * N + F) * X := by
    nlinarith [mul_nonneg (mul_nonneg hY hN) hX]
  have h5 : Y * (2 * N + F) * X ≤ T * X := mul_le_mul_of_nonneg_right hT hX
  linarith

private theorem held_pow_le (P Q A M : ℝ) (e : ℕ) (he : e ≤ 250) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : 1 ≤ A) (hM : 0 < M) :
    P * Q * A ^ e / M ≤ P * (Q * A ^ 250 / M) := by
  have hpow : A ^ e ≤ A ^ 250 := pow_le_pow_right₀ hA he
  have h1 : Q * A ^ e / M ≤ Q * A ^ 250 / M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hQ) hM.le
  calc P * Q * A ^ e / M = P * (Q * A ^ e / M) := by ring
    _ ≤ P * (Q * A ^ 250 / M) := mul_le_mul_of_nonneg_left h1 hP

private theorem held_alpha (D : Trial) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ D.N) :
    0 ≤ incidentVariance D ∧ incidentVariance D ≤ D.β ^ 2 := by
  unfold incidentVariance oldTime
  have hN' : (1:ℝ) ≤ D.N := by exact_mod_cast hN
  have hx0 : 0 ≤ ((D.N:ℝ)-1)/D.N := div_nonneg (by linarith) (by linarith)
  have hx1 : ((D.N:ℝ)-1)/D.N ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hb : 0 ≤ D.β^2 := sq_nonneg _
  have hr0 : 0 ≤ 1 - D.ρ := by linarith [hρ.2]
  have hr1 : 1 - D.ρ ≤ 1 := by linarith [hρ.1]
  have e : D.β^2 * (1 - D.ρ) * ((D.N:ℝ)-1) / (D.N:ℝ)
      = D.β^2 * (1 - D.ρ) * (((D.N:ℝ)-1)/D.N) := by ring
  rw [e]
  constructor
  · exact mul_nonneg (mul_nonneg hb hr0) hx0
  · calc D.β^2 * (1 - D.ρ) * (((D.N:ℝ)-1)/D.N)
        ≤ D.β^2 * (1 - D.ρ) * 1 := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hb hr0)
      _ ≤ D.β^2 * 1 := by
          rw [mul_one (D.β^2 * (1 - D.ρ))]
          exact mul_le_mul_of_nonneg_left hr1 hb
      _ = D.β^2 := mul_one _

public theorem ShortShiftHeld : SKSharp.ShortShiftHeldStatement := by
  unfold SKSharp.ShortShiftHeldStatement SKSharp.ShortThen
  intro _ hPC
  obtain ⟨K, hK⟩ := hPC
  intro Z _ s a
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (66 * (s.β ^ 4 / 8) + 1) (by norm_num : (1:ℝ) < 2)
  refine Filter.eventually_atTop.2 ⟨a + (9 * K + 1 + m), fun k hk => ?_⟩
  refine Filter.Eventually.of_forall fun n x hkA u _ f w _ hP => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = a + j := ⟨k - a, by omega⟩
  have hj : 9 * K + 1 + m ≤ j := by omega
  obtain ⟨hHold, hTw, hSw⟩ := hP
  show u.Held f w (a + j)
  unfold SKSharp.ShortRun.Held
  intro d

  have hA1 : (1:ℝ) ≤ x.A :=
    le_trans (by exact_mod_cast (show 1 ≤ a + j by omega)) hkA
  have hA0 : 0 ≤ x.A := by linarith
  have hN1 : 1 ≤ x.D.N := by rw [f.size]; omega
  have hr0 : 0 ≤ x.r := (SKSharp.radius_pos (n := x.D.N) (by omega)).le
  have hβ : x.D.β = s.β := x.time.2.1
  have hM : 0 < x.M := SKSharp.Energy.clockMass_pos x.D f.ht.1
  have hαe : f.Q.alpha = incidentVariance x.D :=
    SKSharp.Heat.CompactRow.ofTrial_alpha x.D f.hm f.size f.ht f.hc
  obtain ⟨hα0, hαle⟩ := held_alpha x.D f.ht hN1
  rw [hβ] at hαle
  rw [← hαe] at hα0 hαle
  have hYS : f.Q.alpha ^ 2 / 8 ≤ s.β ^ 4 / 8 := by
    have h2 : f.Q.alpha ^ 2 ≤ (s.β ^ 2) ^ 2 := pow_le_pow_left₀ hα0 hαle 2
    have h3 : (s.β ^ 2) ^ 2 = s.β ^ 4 := by ring
    linarith
  have hYnn : 0 ≤ f.Q.alpha ^ 2 / 8 := by positivity
  have hS0 : 0 ≤ s.β ^ 4 / 8 := by positivity
  have hQ : 0 ≤ SKSharp.UpperFlank.shortPolynomial u.j := by
    unfold SKSharp.UpperFlank.shortPolynomial
    positivity
  have hP0 : ∀ c : ℕ, 0 ≤ SKSharp.Sides.price w.length c := fun c => by
    unfold SKSharp.Sides.price
    positivity
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (w.length + 1) ^ 2 := ⟨_, rfl⟩
  have ht1 : 0 < t := by rw [ht]; positivity
  have hprice : ∀ c : ℕ, SKSharp.Sides.price w.length c = 2 ^ (c * t) := by
    intro c
    unfold SKSharp.Sides.price
    rw [ht]

  have hseed : u.seed ≤ 2 := by
    unfold SKSharp.ShortRun.seed
    split_ifs <;> norm_num
  have hlen : u.len w = w.length + u.seed := rfl
  have hlen9 : (u.len w + 1) ^ 2 ≤ 9 * t := by
    rw [ht]
    have h3 : u.len w + 1 ≤ 3 * (w.length + 1) := by omega
    calc (u.len w + 1) ^ 2 ≤ (3 * (w.length + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = 9 * (w.length + 1) ^ 2 := by ring
  have hNc : (d.c.rs).length ≤ 2 ^ ((9 * K + 1) * t) := by
    have h0 := (hK d.c (by simp)).1
    have h1 : K * (u.len w + 1) ^ 2 ≤ (9 * K + 1) * t := by
      have := Nat.mul_le_mul_left K hlen9
      nlinarith
    exact h0.trans (Nat.pow_le_pow_right (by norm_num) h1)
  have hcard : Fintype.card (SKSharp.ShortShiftFlags (u.len w)) = 16 * u.len w := by
    simp only [SKSharp.ShortShiftFlags, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hFc : Fintype.card (SKSharp.ShortShiftFlags (u.len w)) ≤ 32 * 2 ^ t := by
    rw [hcard]
    have h1 : w.length + 1 < 2 ^ (w.length + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (w.length + 1) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by norm_num) (by rw [ht]; nlinarith)
    have h3 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  have hNr : ((d.c.rs).length : ℝ) ≤ 2 ^ ((9 * K + 1) * t) := by exact_mod_cast hNc
  have hFr : ((Fintype.card (SKSharp.ShortShiftFlags (u.len w)) : ℕ) : ℝ) ≤ 32 * 2 ^ t := by
    exact_mod_cast hFc
  have h2t : (2:ℝ) ^ t ≤ 2 ^ ((9 * K + 1) * t) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hsum : 2 * ((d.c.rs).length : ℝ) + ((Fintype.card (SKSharp.ShortShiftFlags (u.len w)) : ℕ) : ℝ)
      ≤ 34 * 2 ^ ((9 * K + 1) * t) := by
    linarith
  have hjt : m + (9 * K + 1) * t ≤ j * t := by
    have h1 : (9 * K + 1 + m) * t ≤ j * t := Nat.mul_le_mul_right t hj
    have h2 : m ≤ m * t := Nat.le_mul_of_pos_right m ht1
    calc m + (9 * K + 1) * t ≤ m * t + (9 * K + 1) * t := Nat.add_le_add_right h2 _
      _ = (9 * K + 1 + m) * t := by ring
      _ ≤ j * t := h1
  have hYT : f.Q.alpha ^ 2 / 8 * (2 * ((d.c.rs).length : ℝ) +
      ((Fintype.card (SKSharp.ShortShiftFlags (u.len w)) : ℕ) : ℝ)) ≤ (2:ℝ) ^ (j * t) := by
    calc f.Q.alpha ^ 2 / 8 * (2 * ((d.c.rs).length : ℝ) +
          ((Fintype.card (SKSharp.ShortShiftFlags (u.len w)) : ℕ) : ℝ))
        ≤ s.β ^ 4 / 8 * (34 * 2 ^ ((9 * K + 1) * t)) :=
          mul_le_mul hYS hsum (by positivity) hS0
      _ = (34 * (s.β ^ 4 / 8)) * 2 ^ ((9 * K + 1) * t) := by ring
      _ ≤ 2 ^ m * 2 ^ ((9 * K + 1) * t) :=
          mul_le_mul_of_nonneg_right (by linarith [hm]) (by positivity)
      _ = 2 ^ (m + (9 * K + 1) * t) := by rw [pow_add]
      _ ≤ 2 ^ (j * t) := pow_le_pow_right₀ (by norm_num) hjt

  have hr0' : 0 ≤ x.H := mul_nonneg hr0 (Real.rpow_nonneg hA0 _)
  have hW0 : 0 ≤ x.W := mul_nonneg hr0 (Real.rpow_nonneg hA0 _)
  have hΘ : 0 ≤ u.Θ := by
    unfold SKSharp.ShortRun.Θ
    split_ifs
    · exact hr0'
    · exact zero_le_one
  have hS : 0 ≤ u.S := by
    unfold SKSharp.ShortRun.S
    split_ifs
    · exact mul_nonneg hr0' hW0
    · exact hr0'
    · exact hW0
  obtain ⟨Kap, hKap0, hsw⟩ : ∃ Kap : ℝ, 0 ≤ Kap ∧
      ∀ c : ℕ, u.sweepRate w c = SKSharp.Sides.price w.length c * Kap := by
    refine ⟨(if w.length = 0 then
        SKSharp.UpperFlank.shortPolynomial u.j * u.Θ * x.r ^ 3 * x.A ^ (-(1/10:ℝ)) / u.S
      else SKSharp.UpperFlank.shortPolynomial u.j * x.r ^ 2 * x.A ^ 100), ?_, ?_⟩
    · split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hQ hΘ) (pow_nonneg hr0 3))
          (Real.rpow_nonneg hA0 _)) hS
      · exact mul_nonneg (mul_nonneg hQ (sq_nonneg _)) (pow_nonneg hA0 _)
    · intro c
      simp only [SKSharp.ShortRun.sweepRate]
      split_ifs <;> ring
  have hsw0 : 0 ≤ u.sweepRate w a := by
    rw [hsw]
    exact mul_nonneg (hP0 a) hKap0
  have hpk : SKSharp.Sides.price w.length (a + j) =
      2 ^ (j * t) * SKSharp.Sides.price w.length a := by
    rw [hprice, hprice, ← pow_add]
    congr 1
    ring
  have hswaj : u.sweepRate w (a + j) = 2 ^ (j * t) * u.sweepRate w a := by
    rw [hsw, hsw, hpk]
    ring

  refine ⟨?_, ?_⟩
  ·
    have hBh0 : 0 ≤ SKSharp.Sides.price w.length a * SKSharp.UpperFlank.shortPolynomial u.j *
        x.A ^ 200 / x.M :=
      div_nonneg (mul_nonneg (mul_nonneg (hP0 a) hQ) (pow_nonneg hA0 _)) hM.le
    have hRh0 : 0 ≤ SKSharp.Sides.price w.length a * SKSharp.UpperFlank.shortPolynomial u.j *
        x.A ^ 150 / x.M :=
      div_nonneg (mul_nonneg (mul_nonneg (hP0 a) hQ) (pow_nonneg hA0 _)) hM.le
    obtain ⟨hI1, hB1⟩ := held_list_cost
      (fun (R : SKSharp.ShortRoute (u.len w)) (z : Z) =>
        if d.regular R then u.hold f w d.c R z else 0)
      (SKSharp.Sides.price w.length a * SKSharp.UpperFlank.shortPolynomial u.j * x.A ^ 200 / x.M)
      d.c.rs (by
        intro R _
        by_cases hr : d.regular R
        · obtain ⟨hc1, hc2⟩ := hHold d R hr
          simp only [hr, ↓reduceIte]
          exact ⟨hc1, hc2⟩
        · simp only [hr, ↓reduceIte]
          refine ⟨by simp, ?_⟩
          have h0 : SKSharp.UpperFlank.listAbs u.χ (fun _ : Z => (0:ℝ)) = 0 := by
            simp [SKSharp.UpperFlank.listAbs]
          rw [h0]
          exact hBh0)
    obtain ⟨hI2, hB2⟩ := held_fin_cost
      (fun (l : SKSharp.ShortShiftFlags (u.len w)) (z : Z) => u.twigE f w d l z)
      (SKSharp.Sides.price w.length a * SKSharp.UpperFlank.shortPolynomial u.j * x.A ^ 150 / x.M)
      (fun l => by
        obtain ⟨hc1, _⟩ := hTw d l
        obtain ⟨hc1i, hc1l⟩ := hc1
        exact ⟨hc1i, hc1l⟩)
    obtain ⟨hK1, hK2⟩ := held_scale_cost hYnn hI1 hI2
    unfold SKSharp.ShortRun.Cost
    refine ⟨hK1, hK2.trans ?_⟩
    have hN0 : (0:ℝ) ≤ ((d.c.rs).length : ℝ) := Nat.cast_nonneg _
    have hF0 : (0:ℝ) ≤ ((Fintype.card (SKSharp.ShortShiftFlags (u.len w)) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hX0 : 0 ≤ SKSharp.Sides.price w.length a *
        (SKSharp.UpperFlank.shortPolynomial u.j * x.A ^ 250 / x.M) :=
      mul_nonneg (hP0 a) (div_nonneg (mul_nonneg hQ (pow_nonneg hA0 _)) hM.le)
    have hu1 := held_pow_le (SKSharp.Sides.price w.length a)
      (SKSharp.UpperFlank.shortPolynomial u.j) x.A x.M 200 (by norm_num) (hP0 a) hQ hA1 hM
    have hu2 := held_pow_le (SKSharp.Sides.price w.length a)
      (SKSharp.UpperFlank.shortPolynomial u.j) x.A x.M 150 (by norm_num) (hP0 a) hQ hA1 hM
    have hE := held_arith (f.Q.alpha ^ 2 / 8) _ _ _ _ _ _ hYnn hN0 hF0 hX0 hu1 hu2 hYT
    have hM' := mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) hYnn
    have e : (2:ℝ) ^ (j * t) * (SKSharp.Sides.price w.length a *
        (SKSharp.UpperFlank.shortPolynomial u.j * x.A ^ 250 / x.M)) =
        SKSharp.Sides.price w.length (a + j) * SKSharp.UpperFlank.shortPolynomial u.j *
          x.A ^ 250 / x.M := by
      rw [hpk]
      ring
    linarith [hM', hE, e]
  ·
    unfold SKSharp.ShortRun.Cost
    obtain ⟨hJ1, hC1⟩ := held_list_cost
      (fun (R : SKSharp.ShortRoute (u.len w)) (z : Z) =>
        if d.regular R then u.turn f w d.c R z + u.flip f w d.c R z else 0)
      (2 * u.sweepRate w a) d.c.rs (by
        intro R _
        by_cases hr : d.regular R
        · have hlive : d.live R := hr.1
          obtain ⟨hR1, hR2⟩ := hlive
          obtain ⟨hs1, hs2⟩ := hSw d.c R hR1 hR2
          obtain ⟨t1i, t1l⟩ := hs1
          obtain ⟨t2i, t2l⟩ := hs2
          simp only [hr, ↓reduceIte]
          exact ⟨t1i.add t2i, (held_la_add t1i t2i).trans (by linarith)⟩
        · simp only [hr, ↓reduceIte]
          refine ⟨by simp, ?_⟩
          have h0 : SKSharp.UpperFlank.listAbs u.χ (fun _ : Z => (0:ℝ)) = 0 := by
            simp [SKSharp.UpperFlank.listAbs]
          rw [h0]
          linarith [hsw0])
    obtain ⟨hI3, hB3⟩ := held_fin_cost
      (fun (l : SKSharp.ShortShiftFlags (u.len w)) (z : Z) => u.twigL f w d l z)
      (u.sweepRate w a)
      (fun l => by
        obtain ⟨_, hc2⟩ := hTw d l
        obtain ⟨hc2i, hc2l⟩ := hc2
        exact ⟨hc2i, hc2l⟩)
    obtain ⟨hK1, hK2⟩ := held_scale_cost hYnn hJ1 hI3
    refine ⟨hK1, hK2.trans ?_⟩
    have hM2 := mul_le_mul_of_nonneg_left (add_le_add hC1 hB3) hYnn
    have e2 := mul_le_mul_of_nonneg_right hYT hsw0
    rw [hswaj]
    linarith [hM2, e2]

end

end SKSharp.Short.Proofs
