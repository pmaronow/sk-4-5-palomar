module
public import SX.Short.Statements.ShiftGroups

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank History

private lemma choice_false_eq (r A : ℝ) (i : ℕ) :
    upperChoiceShift r A i false = upperRankShift r A i := by
  simp [upperChoiceShift]

private lemma choice_true_eq (r A : ℝ) (i : ℕ) :
    upperChoiceShift r A i true = 2 * upperRankShift r A i := by
  simp [upperChoiceShift]

private lemma rankShift_nonneg {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (i : ℕ) :
    0 ≤ upperRankShift r A i := by
  unfold upperRankShift upperShift
  positivity

private lemma choice_nonneg {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (i : ℕ) (b : Bool) :
    0 ≤ upperChoiceShift r A i b ∧ upperRankShift r A i ≤ upperChoiceShift r A i b := by
  have h := rankShift_nonneg hr hA i
  cases b
  · simp [upperChoiceShift, h]
  · simp only [upperChoiceShift, ite_true]
    constructor <;> linarith

private lemma history_le {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    ∀ v : Word, ∀ a ∈ upperHistoryShifts r A v, a ≤ upperRankShift r A v.length
  | [], a, ha => by simp [upperHistoryShifts] at ha
  | b :: t, a, ha => by
    have ih := history_le hr hA t
    have hmono := upperRankShift_mono hr hA
    simp only [upperHistoryShifts, List.mem_cons] at ha
    rcases ha with rfl | ha
    · have h2 := upperRankShift_next hr hA (Nat.lt_succ_self t.length)
      have h3 := hmono (Nat.le_succ t.length)
      have h4 := rankShift_nonneg hr hA (t.length + 1)
      have h5 := (choice_nonneg hr hA t.length b).2
      have h6 := rankShift_nonneg hr hA t.length
      simp only [List.length_cons]
      cases b
      · simp only [upperChoiceShift, Bool.false_eq_true, ite_false, one_mul] at h5 ⊢
        exact h3
      · simp only [upperChoiceShift, ite_true] at h5 ⊢
        linarith
    · exact (ih a ha).trans (upperRankShift_mono hr hA (Nat.le_succ _))

private lemma history_nonneg {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    ∀ v : Word, ∀ a ∈ upperHistoryShifts r A v, 0 ≤ a
  | [], a, ha => by simp [upperHistoryShifts] at ha
  | b :: t, a, ha => by
    have ih := history_nonneg hr hA t
    simp only [upperHistoryShifts, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact (choice_nonneg hr hA _ b).1
    · exact ih a ha

private lemma history_length (r A : ℝ) : ∀ v : Word,
    (upperHistoryShifts r A v).length = v.length
  | [] => by simp [upperHistoryShifts]
  | b :: t => by
    simp only [upperHistoryShifts, List.length_cons]
    rw [history_length r A t]

private lemma history_pairwise {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    ∀ v : Word, ((upperHistoryShifts r A v).reverse).Pairwise (· ≤ ·)
  | [] => by simp [upperHistoryShifts]
  | b :: t => by
    have ih := history_pairwise hr hA t
    have hb := history_le hr hA t
    rw [upperHistoryShifts, List.reverse_cons, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst hc
    rw [List.mem_reverse] at ha
    exact (hb a ha).trans (choice_nonneg hr hA _ b).2

private lemma rank_le_of_shift {ζ : Measure Level} [IsFiniteMeasure ζ] {x s t : ℝ}
    (hs : x + s ≤ ζ.real univ) (ht : x + t ≤ ζ.real univ) (hst : s ≤ t) :
    rankMark ζ s x ≤ rankMark ζ t x :=
  quantile_monoOn hs ht (by linarith)

section Offsets

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private lemma seed_le_two (u : ShortRun x Z) : u.seed ≤ 2 := by
  unfold ShortRun.seed
  split <;> omega

private lemma offsets_nonneg (u : ShortRun x Z) (w : Word) (hr : 0 ≤ x.r) (hA : 0 ≤ x.A)
    {i : Fin (u.len w)} {a : ℝ} (h : u.offsets w i = some a) : 0 ≤ a := by
  unfold ShortRun.offsets at h
  by_cases hc : i.val < u.seed
  · simp only [hc, ↓reduceIte] at h
    split at h
    · cases h
      exact le_refl _
    · cases h
  · simp only [hc, ↓reduceIte] at h
    exact history_nonneg hr hA _ a (List.mem_reverse.mp (List.mem_of_getElem? h))

private lemma offsets_none_of_low (u : ShortRun x Z) (w : Word) {i j : Fin (u.len w)}
    (hij : i ≤ j) (hj : u.offsets w j = none) : u.offsets w i = none := by
  have hle : i.val ≤ j.val := hij
  have hjs : j.val < u.seed := by
    by_contra hc
    unfold ShortRun.offsets at hj
    simp only [hc, ↓reduceIte] at hj
    have hjl : j.val < w.length + u.seed := j.isLt
    have hlen := List.getElem?_eq_none_iff.mp hj
    rw [List.length_reverse, history_length] at hlen
    omega
  have his : i.val < u.seed := lt_of_le_of_lt hle hjs
  have hs2 := seed_le_two u
  unfold ShortRun.offsets at hj ⊢
  simp only [hjs, his, ↓reduceIte] at hj ⊢
  by_cases hiL : (u.later && decide (i.val = 1)) = true
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hiL
    obtain ⟨hl, hi1⟩ := hiL
    have hj1 : j.val = 1 := by omega
    have hjc : (u.later && decide (j.val = 1)) = true := by simp [hl, hj1]
    simp [hjc] at hj
  · simp [hiL]

private lemma offsets_mono (u : ShortRun x Z) (w : Word) (hr : 0 ≤ x.r) (hA : 0 ≤ x.A)
    {i j : Fin (u.len w)} (hij : i ≤ j) {a b : ℝ} (ha : u.offsets w i = some a)
    (hb : u.offsets w j = some b) : a ≤ b := by
  have hle : i.val ≤ j.val := hij
  by_cases hi : i.val < u.seed
  · unfold ShortRun.offsets at ha
    simp only [hi, ↓reduceIte] at ha
    split at ha
    · cases ha
      exact offsets_nonneg u w hr hA hb
    · cases ha
  · have hj : ¬ j.val < u.seed := by omega
    unfold ShortRun.offsets at ha hb
    simp only [hi, hj, ↓reduceIte] at ha hb
    have hi2 : i.val < w.length + u.seed := i.isLt
    have hj2 : j.val < w.length + u.seed := j.isLt
    have hLen : (upperHistoryShifts x.r x.A w).reverse.length = w.length := by
      rw [List.length_reverse, history_length]
    have hi' : i.val - u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      omega
    have hj' : j.val - u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      omega
    rcases Nat.lt_or_ge (i.val - u.seed) (j.val - u.seed) with hlt | hge
    · rw [List.getElem?_eq_getElem hi'] at ha
      rw [List.getElem?_eq_getElem hj'] at hb
      cases ha
      cases hb
      exact List.pairwise_iff_getElem.mp (history_pairwise hr hA w) _ _ hi' hj' hlt
    · have hpq : i.val - u.seed = j.val - u.seed := by omega
      rw [hpq] at ha
      rw [ha] at hb
      exact le_of_eq (Option.some.inj hb)

end Offsets

private lemma chain_mono {T : Type} {ζ : Measure Level} [IsFiniteMeasure ζ] {ℓ : ℕ}
    (xf : T → ℝ) (qf : T → Level) (z : T) (a : Fin ℓ → Option ℝ)
    (hx : xf z + 0 ≤ ζ.real univ) (hq : qf z ≤ rankMark ζ 0 (xf z))
    (hpos : ∀ i t, a i = some t → 0 ≤ t ∧ xf z + t ≤ ζ.real univ)
    (hnone : ∀ i j, i ≤ j → a j = none → a i = none)
    (hsort : ∀ i j, i ≤ j → ∀ s t, a i = some s → a j = some t → s ≤ t) :
    Monotone (fun i => rankHistoryMark ζ xf qf (a i) z) := by
  intro i j hij
  cases hai : a i with
  | none =>
    cases haj : a j with
    | none => dsimp only; rw [hai, haj]
    | some t =>
      obtain ⟨ht0, htm⟩ := hpos j t haj
      dsimp only
      rw [hai, haj]
      exact hq.trans (rank_le_of_shift hx htm ht0)
  | some s =>
    cases haj : a j with
    | none =>
      have h := hnone i j hij haj
      rw [hai] at h
      cases h
    | some t =>
      obtain ⟨hs0, hsm⟩ := hpos i s hai
      obtain ⟨ht0, htm⟩ := hpos j t haj
      dsimp only
      rw [hai, haj]
      exact rank_le_of_shift hsm htm (hsort i j hij s t hai haj)

private lemma cost_of_ae {T : Type} [MeasurableSpace T] {χ : Measure T} {F G : T → ℝ} {B : ℝ}
    (hFG : F =ᵐ[χ] G) (h : Integrable G χ ∧ listAbs χ G ≤ B) :
    Integrable F χ ∧ listAbs χ F ≤ B := by
  refine ⟨h.1.congr hFG.symm, ?_⟩
  have hL : listAbs χ F = listAbs χ G := by
    unfold listAbs
    exact integral_congr_ae (hFG.fun_comp abs)
  rw [hL]
  exact h.2

private lemma ray_le {A M p : ℝ} {k₀ k m : ℕ} (hk : k₀ ≤ k) (hA : 1 ≤ A) (hM : 0 < M)
    (hp : 0 ≤ p) :
    (2:ℝ)^(k₀*(m+1)^2) * p * A^100 / M ≤ (2:ℝ)^(k*(m+1)^2) * p * A^150 / M := by
  apply div_le_div_of_nonneg_right _ hM.le
  have h1 : (2:ℝ)^(k₀*(m+1)^2) ≤ (2:ℝ)^(k*(m+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)
  have h2 : A^100 ≤ A^150 := pow_le_pow_right₀ hA (by norm_num)
  have h0 : (0:ℝ) ≤ A^100 := pow_nonneg (by linarith) _
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hp) h2 h0
    (mul_nonneg (by positivity) hp)

private lemma sweep_le {p A r : ℝ} {k₀ k m : ℕ} (hk : k₀ ≤ k) (hA : 1 ≤ A) (hp : 0 ≤ p) :
    (2:ℝ)^(k₀*(m+1)^2) * p * A^4 * r^2 ≤ (2:ℝ)^(k*(m+1)^2) * p * r^2 * A^100 := by
  have h1 : (2:ℝ)^(k₀*(m+1)^2) ≤ (2:ℝ)^(k*(m+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)
  have h2 : A^4 ≤ A^100 := pow_le_pow_right₀ hA (by norm_num)
  have h3 : (0:ℝ) ≤ A^4 := pow_nonneg (by linarith) _
  have h4 : (0:ℝ) ≤ r^2 := by positivity
  calc (2:ℝ)^(k₀*(m+1)^2) * p * A^4 * r^2
      = ((2:ℝ)^(k₀*(m+1)^2) * p * r^2) * A^4 := by ring
    _ ≤ ((2:ℝ)^(k*(m+1)^2) * p * r^2) * A^100 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp) h4) h2 h3
        (mul_nonneg (mul_nonneg (by positivity) hp) h4)
    _ = (2:ℝ)^(k*(m+1)^2) * p * r^2 * A^100 := by ring

private lemma sweep_zero {L S Θ r A C₀ B : ℝ} (hS : 0 < S) (hΘ : 0 ≤ Θ) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hC : C₀ ≤ B) (h : S * L ≤ C₀ * Θ * r^3 * A^(-(1/10:ℝ))) :
    L ≤ B * Θ * r^3 * A^(-(1/10:ℝ)) / S := by
  rw [le_div_iff₀ hS]
  have hpos : 0 ≤ Θ * r^3 * A^(-(1/10:ℝ)) := by positivity
  calc L * S = S * L := mul_comm _ _
    _ ≤ C₀ * Θ * r^3 * A^(-(1/10:ℝ)) := h
    _ ≤ B * Θ * r^3 * A^(-(1/10:ℝ)) := by
      have := mul_le_mul_of_nonneg_right hC hpos
      linarith [this, show C₀ * Θ * r^3 * A^(-(1/10:ℝ)) = C₀ * (Θ * r^3 * A^(-(1/10:ℝ))) by ring,
        show B * Θ * r^3 * A^(-(1/10:ℝ)) = B * (Θ * r^3 * A^(-(1/10:ℝ))) by ring]

private lemma rankWidth_pos_gen {r A : ℝ} (hr : 0 < r) (hA : 0 < A) : 0 < rankWidth r A := by
  unfold rankWidth
  exact mul_pos hr (Real.rpow_pos_of_pos hA _)

private lemma nat_le_two_pow (k : ℕ) : (k:ℝ) ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

public theorem ShortShiftTwigs : SKSharp.ShortShiftTwigsStatement := by
  intro h
  unfold SKSharp.ShortThen
  intro Z _ s a
  obtain ⟨L₀, C₀, k₀, hL₀, hC₀, fam⟩ :=
    h Z s.beta s.K s.B a s.top s.C s.Cw s.Q s.Cv s.interior s.c s.cw s.q s.cv
  have fam' := fam
  unfold SKSharp.ShortBandFamily at fam'
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp fam'
  refine Filter.eventually_atTop.mpr ⟨⌈L₀⌉₊ + ⌈C₀⌉₊ + k₀, fun k hk => ?_⟩
  refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
  intro x hkx u hu f w hw hL
  show u.TwigCosts f w k
  have hkk : ⌈L₀⌉₊ + ⌈C₀⌉₊ + k₀ ≤ k := hk
  have hLk : L₀ ≤ (k:ℝ) :=
    (Nat.le_ceil L₀).trans (by exact_mod_cast (by omega : ⌈L₀⌉₊ ≤ k))
  have hC0k : C₀ ≤ (k:ℝ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast (by omega : ⌈C₀⌉₊ ≤ k))
  have hk0 : k₀ ≤ k := by omega
  have hLA : L₀ ≤ x.A := hLk.trans hkx
  have hA1 : (1:ℝ) ≤ x.A := x.one
  have hA0 : (0:ℝ) ≤ x.A := by linarith
  have hN0 : 0 < x.D.N := by rw [f.size]; omega
  have hr0 : 0 < x.r := radius_pos hN0
  have hM : 0 < x.M := by
    show (0:ℝ) < (x.D.N : ℝ) * (x.D.β ^ 2 * x.D.ρ)
    exact mul_pos (Nat.cast_pos.mpr x.D.positiveSize)
      (mul_pos (sq_pos_of_pos x.D.positiveBeta) f.ht.1)
  have hcapN : x.O.ρ / hardStart x.O.N ≤ (radius x.O.N) ^ (-(7/20:ℝ)) := by
    have e : radius x.O.N = radius n := by rw [x.time.1]
    rw [e]
    exact x.cap
  have hsp1 : (1:ℝ) ≤ shortPolynomial u.j := by
    unfold shortPolynomial
    exact one_le_pow₀ (by linarith [(Nat.cast_nonneg u.j : (0:ℝ) ≤ u.j)])
  have hsp0 : (0:ℝ) ≤ shortPolynomial u.j := by linarith

  have hfam := hN₁ n hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty x.controls x.delta
    hLA hcapN x.poly x.i x.high x.band x.near x.U x.coarse x.geometry
  have hO := hfam f.m f.hm f.size f.ht f.hc

  obtain ⟨bc, hcap⟩ := hu.caps
  have := hu.finite
  have := hu.listFinite
  have hgr := hu.growth
  have hspans := hu.spans
  have hMk := hL.1
  have hStg := hL.2.1
  have hlen2 : u.len w ≤ w.length + 2 := by
    have := seed_le_two u
    show w.length + u.seed ≤ w.length + 2
    omega
  have hcell : ∀ᵐ z ∂u.χ, u.q z ≤ rankMark u.ζ 0 (u.o z) ∧
      cellIndex x.W (u.q z) = cellIndex x.W (rankMark u.ζ 0 (u.o z)) := by
    filter_upwards [hgr.linked, hspans] with z h1 h2
    exact ⟨h2.1, h1⟩
  have hgood : ∀ᵐ z ∂u.χ, u.o z ∈ Ioo 0 (u.ζ.real univ) := hgr.good
  have hact : ∀ i : Fin (u.len w), ∀ᵐ z ∂u.χ, ∀ t : ℝ, u.offsets w i = some t →
      u.o z + t ∈ Ioo 0 (u.ζ.real univ) := by
    intro i
    rcases hoi : u.offsets w i with _ | t0
    · exact ae_of_all _ (fun z t ht => by cases ht)
    · have hi := hMk.1 i
      rw [hoi] at hi
      filter_upwards [hi] with z hz
      intro t ht
      cases ht
      exact hz
  have hall : ∀ᵐ z ∂u.χ, ∀ i : Fin (u.len w), ∀ t : ℝ, u.offsets w i = some t →
      u.o z + t ∈ Ioo 0 (u.ζ.real univ) := ae_all_iff.mpr hact
  have hmono : ∀ᵐ z ∂u.χ, Monotone
      (fun i : Fin (u.len w) => rankHistoryMark u.ζ u.o u.q (u.offsets w i) z) := by
    filter_upwards [hall, hgood, hspans] with z hz1 hz2 hz3
    refine chain_mono u.o u.q z (u.offsets w) ?_ hz3.1 ?_ ?_ ?_
    · rw [add_zero]
      exact hz2.2.le
    · intro i t ht
      exact ⟨offsets_nonneg u w hr0.le hA0 ht, (hz1 i t ht).2.le⟩
    · exact fun i j hij hj => offsets_none_of_low u w hij hj
    · exact fun i j hij s t hs ht => offsets_mono u w hr0.le hA0 hij hs ht
  have e0 : ∀ z, rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z) = u.p w.length false z :=
    fun z => by simp only [ShortRun.p, Function.comp_apply, choice_false_eq]
  have e1 : ∀ z, rankMark u.ζ (2 * upperRankShift x.r x.A w.length) (u.o z) = u.p w.length true z :=
    fun z => by simp only [ShortRun.p, Function.comp_apply, choice_true_eq]
  have hsepAE : ∀ᵐ z ∂u.χ, ∀ i : Fin (u.len w),
      upperShift x.r x.A w.length ≤ fineDensity x.A x.v *
        ((u.p w.length false z : ℝ) - rankHistoryMark u.ζ u.o u.q (u.offsets w i) z) ∧
      ((u.p w.length true z : ℝ) - rankHistoryMark u.ζ u.o u.q (u.offsets w i) z) ≤
        upperTotalSpan x.r x.A u.j w.length := by
    filter_upwards [hStg.2.2] with z hz
    exact hz.2.2.2.1

  have hH : 0 < x.H := rankWidth_pos_gen hr0 (by linarith)
  have hW : 0 < x.W := by
    show 0 < UpperFlank.width x.r x.A
    unfold UpperFlank.width
    positivity
  have hSpos : 0 < u.S := by
    unfold ShortRun.S
    split_ifs
    · exact mul_pos hH hW
    · exact hH
    · exact hW
  have hΘpos : 0 < u.Θ := by
    unfold ShortRun.Θ
    split_ifs
    · exact hH
    · norm_num

  have hmeasL := hL.2.2.2.1
  let Gm : Z → JointTest (u.len w) x.D.N := fun z y => (hmeasL y).mk _ z
  have hGmeas : ∀ y, Measurable (fun z => Gm z y) :=
    fun y => (hmeasL y).stronglyMeasurable_mk.measurable
  have hGae : ∀ᵐ z ∂u.χ, Gm z = u.centered f w z := by
    have hy : ∀ᵐ z ∂u.χ, ∀ y, (hmeasL y).mk _ z = u.centered f w z y :=
      ae_all_iff.mpr (fun y => ((hmeasL y).ae_eq_mk).mono fun z hz => hz.symm)
    filter_upwards [hy] with z hz
    funext y
    exact hz y
  have hGtest : ∀ᵐ z ∂u.χ, shortTwigTest x.D
      (fun i => rankHistoryMark u.ζ u.o u.q (u.offsets w i) z)
      (Gm z) w.length a x.W u.S u.Θ := by
    filter_upwards [hL.2.2.2.2.1, hGae] with z h1 h2
    rw [h2]
    exact h1
  have hres := hO u.ζ u.χ hcap.sub u.o u.q u.j w.length (u.len w) hgr.rankMeas hgr.markMeas
    hu.scheduled hgr.markDom hcap.index hw hlen2 hcell
    (fun i => u.offsets w i) (fun i s hs => hStg.2.1 i s hs)
    (by
      filter_upwards [hmono, hsepAE] with z h1 h2
      refine ⟨h1, fun i => ?_⟩
      obtain ⟨hA2, hA3⟩ := h2 i
      simp only [Function.comp_apply, e0, e1]
      exact ⟨hA2, hA3⟩)
    u.S u.Θ hSpos hΘpos Gm hGmeas hGtest
  have hC0B : ∀ m : ℕ, C₀ ≤ (2:ℝ)^(k*(m+1)^2) * shortPolynomial u.j := by
    intro m
    have hpow : (2:ℝ)^k ≤ (2:ℝ)^(k*(m+1)^2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
    calc C₀ ≤ (k:ℝ) := hC0k
      _ ≤ (2:ℝ)^k := nat_le_two_pow k
      _ ≤ (2:ℝ)^(k*(m+1)^2) := hpow
      _ ≤ (2:ℝ)^(k*(m+1)^2) * shortPolynomial u.j :=
        le_mul_of_one_le_right (by positivity) hsp1
  unfold ShortRun.TwigCosts
  intro d l
  obtain ⟨hI1, hI2, hb1, hb2, hb3⟩ := hres (d.arm l).slot (d.arm l).i (d.arm l).j
    (d.arm l).distinct (d.arm l).side (d.arm l).swap (d.arm l).ex (d.arm l).ey
  refine ⟨?_, ?_⟩
  · unfold ShortRun.Cost
    refine cost_of_ae ?_ ⟨hI1, hb1.trans ?_⟩
    · filter_upwards [hGae] with z hz
      simp only [ShortRun.twigE, ShortRun.complete, ShortRun.hi, ShortRun.lo, ShortRun.p,
        ShortFrame.Q, choice_true_eq, choice_false_eq, Function.comp_apply, hz]
      rfl
    · show _ ≤ Sides.price w.length k * shortPolynomial u.j * x.A ^ 150 / x.M
      simp only [Sides.price]
      exact ray_le (A := x.A) (M := x.M) (p := shortPolynomial u.j) (k₀ := k₀) (k := k)
        (m := w.length) hk0 hA1 hM hsp0
  · unfold ShortRun.Cost
    refine cost_of_ae ?_ ⟨hI2, ?_⟩
    · filter_upwards [hGae] with z hz
      simp only [ShortRun.twigL, ShortRun.complete, ShortRun.hi, ShortRun.lo, ShortRun.p,
        ShortFrame.Q, ShortRun.δ, choice_true_eq, choice_false_eq,
        Function.comp_apply, hz]
      rfl
    · unfold ShortRun.sweepRate
      dsimp only
      split_ifs with hm0
      · exact sweep_zero hSpos hΘpos.le hr0.le hA0 (hC0B w.length) (hb2 hm0)
      · simp only [Sides.price] at hb3 ⊢
        exact (hb3 (Nat.one_le_iff_ne_zero.mpr hm0)).trans (sweep_le hk0 hA1 hsp0)

end SKSharp.Short.Proofs
