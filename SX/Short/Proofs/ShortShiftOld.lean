module
public import SX.Short.Statements.ShiftDirection

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper
open SKSharp.UpperFlank History
open SKSharp.Path
open scoped Classical InnerProductSpace

private def shortScopeFixed (s : SKSharp.ShortScope) : SKSharp.Twig.Fixed :=
  ⟨s.β,s.beta,s.K,s.B,s.top,s.C,s.Cw,s.Q,s.Cv,s.interior,s.c,s.cw,s.q,s.cv⟩

private def shortCaseBand {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (f : SKSharp.ShortFrame x) : SKSharp.Twig.Band (shortScopeFixed s) :=
  ⟨n,x.ρ,x.hρ,x.ht,x.O,x.time,x.ordinary,x.μ,x.penalty,x.controls,x.delta,
    (by simpa only [SKSharp.ShortCase.D,x.time.1,atProfile] using x.cap),
    x.poly,x.i,x.high,x.band,x.near,x.U,x.coarse,x.geometry,f.m,f.hm,f.size,f.ht,f.hc⟩

private def referenceArm {l : ℕ} (i : Fin l) : SKSharp.Twig.Arm l :=
  ⟨i,0,1,by omega,false,false,false,false⟩

private lemma old_choice_false (r A : ℝ) (i : ℕ) :
    upperChoiceShift r A i false = upperRankShift r A i := by
  simp [upperChoiceShift]

private lemma old_choice_true (r A : ℝ) (i : ℕ) :
    upperChoiceShift r A i true = 2*upperRankShift r A i := by
  simp [upperChoiceShift]

private lemma old_rank_le_of_shift {ζ : Measure Level} [IsFiniteMeasure ζ] {x a b : ℝ}
    (ha : x+a ≤ ζ.real univ) (hb : x+b ≤ ζ.real univ) (hab : a ≤ b) :
    rankMark ζ a x ≤ rankMark ζ b x := by
  exact quantile_monoOn (mem_Iic.mpr (by linarith [ha]))
    (mem_Iic.mpr (by linarith [hb])) (by linarith)

private lemma old_nat_le_two_pow (k : ℕ) : (k:ℝ) ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hn : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma old_history_length {r A : ℝ} :
    ∀ w : Word, (upperHistoryShifts r A w).length = w.length
  | [] => by simp [upperHistoryShifts]
  | b::w => by simp [upperHistoryShifts,old_history_length w]

private lemma old_history_pairwise {r A : ℝ} (hr : 0 < r) (hA : 0 < A) :
    ∀ w : Word, ((upperHistoryShifts r A w).reverse).Pairwise (· ≤ ·)
  | [] => by simp [upperHistoryShifts]
  | b::w => by
    have ih := old_history_pairwise hr hA w
    rw [upperHistoryShifts,List.reverse_cons,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro c hc d hd
    rw [List.mem_singleton] at hd
    subst hd
    have hb := upperHistoryShifts_before hr hA (List.mem_reverse.mp hc)
    have hp := upperRankShift_pos hr hA w.length
    have hshift : upperRankShift r A w.length/2 ≤ upperChoiceShift r A w.length b := by
      cases b <;> simp [upperChoiceShift] <;> linarith
    exact hb.2.trans hshift

private lemma old_seed_le_two {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) : u.seed ≤ 2 := by
  unfold ShortRun.seed
  split <;> omega

private lemma old_offsets_none_of_low {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word) {i j : Fin (u.len w)}
    (hij : i ≤ j) (hj : u.offsets w j = none) : u.offsets w i = none := by
  have hle : i.val ≤ j.val := hij
  have hjs : j.val < u.seed := by
    by_contra hc
    unfold ShortRun.offsets at hj
    simp only [not_lt.mpr (le_of_not_gt hc), ↓reduceIte] at hj
    have hjl : j.val < w.length+u.seed := by
      exact j.isLt
    have hlen := List.getElem?_eq_none_iff.mp hj
    rw [List.length_reverse, old_history_length] at hlen
    omega
  have his : i.val < u.seed := lt_of_le_of_lt hle hjs
  unfold ShortRun.offsets at hj ⊢
  simp only [hjs, his, ↓reduceIte] at hj ⊢
  by_cases hiL : (u.later && decide (i.val = 1)) = true
  · exfalso
    have hs2 := old_seed_le_two u
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hiL
    obtain ⟨hl, hi1⟩ := hiL
    have hj1 : j.val = 1 := by omega
    have hjc : (u.later && decide (j.val = 1)) = true := by simp [hl,hj1]
    simp [hjc] at hj
  · simp [hiL]

private lemma old_offsets_nonneg {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word)
    (hr : 0 < x.r) (hA : 0 < x.A) {i : Fin (u.len w)} {c : ℝ}
    (hc : u.offsets w i = some c) : 0 ≤ c := by
  unfold ShortRun.offsets at hc
  by_cases hi : i.val < u.seed
  · simp only [hi, ↓reduceIte] at hc
    split at hc
    · cases hc; exact le_rfl
    · cases hc
  · simp only [hi, ↓reduceIte] at hc
    exact (upperHistoryShifts_before hr hA
      (List.mem_reverse.mp (List.mem_of_getElem? hc))).1

private lemma old_offsets_mono {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word)
    (hr : 0 < x.r) (hA : 0 < x.A) {i j : Fin (u.len w)}
    (hij : i ≤ j) {c d : ℝ} (hc : u.offsets w i = some c)
    (hd : u.offsets w j = some d) : c ≤ d := by
  have hle : i.val ≤ j.val := hij
  by_cases hi : i.val < u.seed
  · unfold ShortRun.offsets at hc
    simp only [hi, ↓reduceIte] at hc
    split at hc
    · cases hc
      exact old_offsets_nonneg u w hr hA hd
    · cases hc
  · have hj : ¬ j.val < u.seed := by omega
    unfold ShortRun.offsets at hc hd
    simp only [hi, hj, ↓reduceIte] at hc hd
    have hlen : (upperHistoryShifts x.r x.A w).reverse.length = w.length := by
      rw [List.length_reverse, old_history_length]
    have hiLt : i.val < w.length+u.seed := by
      exact i.isLt
    have hjLt : j.val < w.length+u.seed := by
      exact j.isLt
    have hi' : i.val-u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      rw [hlen]
      omega
    have hj' : j.val-u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      rw [hlen]
      omega
    rcases Nat.lt_or_ge (i.val-u.seed) (j.val-u.seed) with hlt | hge
    · rw [List.getElem?_eq_getElem hi'] at hc
      rw [List.getElem?_eq_getElem hj'] at hd
      cases hc
      cases hd
      have hp := old_history_pairwise hr hA w
      exact List.pairwise_iff_getElem.mp hp _ _ hi' hj' hlt
    · have heq : i.val-u.seed = j.val-u.seed := by omega
      rw [heq] at hc
      rw [hc] at hd
      exact le_of_eq (Option.some.inj hd)

private lemma old_chain_mono {T : Type} {ζ : Measure Level} (hζ : IsFiniteMeasure ζ) {l : ℕ}
    (xf : T → ℝ) (qf : T → Level) (z : T) (a : Fin l → Option ℝ)
    (hx : xf z ≤ ζ.real univ) (hq : qf z ≤ rankMark ζ 0 (xf z))
    (hpos : ∀ i t, a i = some t → 0 ≤ t ∧ xf z+t ≤ ζ.real univ)
    (hnone : ∀ i j, i ≤ j → a j = none → a i = none)
    (hsort : ∀ i j, i ≤ j → ∀ c d, a i = some c → a j = some d → c ≤ d) :
    Monotone (fun i => rankHistoryMark ζ xf qf (a i) z) := by
  intro i j hij
  cases hi : a i with
  | none =>
    cases hj : a j with
    | none => simp [rankHistoryMark,hi,hj]
    | some d =>
      obtain ⟨_,hd⟩ := hpos j d hj
      simp only [rankHistoryMark,hi,hj,Function.comp_apply]
      exact hq.trans (@old_rank_le_of_shift ζ hζ (xf z) 0 d (by linarith) hd (by positivity))
  | some c =>
    cases hj : a j with
    | none =>
      have := hnone i j hij hj
      rw [hi] at this
      cases this
    | some d =>
      have hs := hsort i j hij c d hi hj
      obtain ⟨hc0,hc⟩ := hpos i c hi
      obtain ⟨hd0,hd⟩ := hpos j d hj
      simp only [rankHistoryMark,hi,hj,Function.comp_apply]
      exact @old_rank_le_of_shift ζ hζ (xf z) c d hc hd hs

private lemma old_listAbs_smul_sum_le {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {ι : Type} [Fintype ι] (F : ι → Z → ℝ) (c : ℝ)
    (hF : ∀ i, Integrable (F i) μ) :
    listAbs μ (fun z => c * ∑ i, F i z) ≤ |c| * ∑ i, listAbs μ (F i) := by
  have hs : Integrable (fun z => ∑ i, F i z) μ := integrable_finsetSum _ (fun i _ => hF i)
  have habs : Integrable (fun z => ∑ i, |F i z|) μ :=
    integrable_finsetSum _ (fun i _ => (hF i).abs)
  unfold UpperFlank.listAbs
  calc ∫ z, |c * ∑ i, F i z| ∂μ
      ≤ ∫ z, |c| * ∑ i, |F i z| ∂μ := by
        apply integral_mono (hs.const_mul c).abs (habs.const_mul |c|)
        intro z
        change |c * (∑ i, F i z)| ≤ |c| * ∑ i, |F i z|
        calc |c * (∑ i, F i z)| = |c| * |∑ i, F i z| := abs_mul _ _
        _ ≤ |c| * ∑ i, |F i z| :=
            mul_le_mul_of_nonneg_left
              (Finset.abs_sum_le_sum_abs (fun i => F i z) Finset.univ) (abs_nonneg _)
    _ = |c| * ∑ i, ∫ z, |F i z| ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => (hF i).abs)]

private lemma old_rate_slot_bound (a r k m l : ℕ) (hk : a + r + 2 ≤ k) (hl : l ≤ m + 2) :
    Twig.rate a m * Twig.rate r m * (l:ℝ) ≤ Twig.rate k m := by
  let e := (m+1)^2
  have he : (m+2:ℝ) ≤ 2*e := by
    dsimp [e]
    push_cast
    nlinarith [sq_nonneg (m:ℝ)]
  have hl' : (l:ℝ) ≤ (m+2:ℝ) := by exact_mod_cast hl
  have hpow : (m+2:ℝ) ≤ (2:ℝ)^(2*e) := by
    have hnat := old_nat_le_two_pow (m+2)
    have hexp : m+2 ≤ 2*e := by
      exact_mod_cast he
    have hnat' : (m:ℝ)+2 ≤ (2:ℝ)^(m+2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hnat
    exact hnat'.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hexpeq : a*e+r*e+2*e = (a+r+2)*e := by ring
  have hexple : (a+r+2)*e ≤ k*e := Nat.mul_le_mul_right e hk
  have hpowrate : (2:ℝ)^(a*e) * (2:ℝ)^(r*e) * (2:ℝ)^(2*e) ≤ (2:ℝ)^(k*e) := by
    calc _ = (2:ℝ)^(a*e+r*e+2*e) := by rw [← pow_add, ← pow_add]
      _ = (2:ℝ)^((a+r+2)*e) := by rw [hexpeq]
      _ ≤ (2:ℝ)^(k*e) := pow_le_pow_right₀ (by norm_num) hexple
  change (2:ℝ)^(a*(m+1)^2) * (2:ℝ)^(r*(m+1)^2) * (l:ℝ) ≤ (2:ℝ)^(k*(m+1)^2)
  calc _ ≤ (2:ℝ)^(a*e) * (2:ℝ)^(r*e) * (2:ℝ)^(2*e) := by
        rw [show e=(m+1)^2 from rfl]
        calc _ ≤ (2:ℝ)^(a*e) * (2:ℝ)^(r*e) * (m+2:ℝ) :=
              mul_le_mul_of_nonneg_left hl' (by positivity)
          _ ≤ (2:ℝ)^(a*e) * (2:ℝ)^(r*e) * (2:ℝ)^(2*e) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (2:ℝ)^(k*e) := hpowrate
    _ = (2:ℝ)^(k*(m+1)^2) := by rw [show e=(m+1)^2 from rfl]

section Nested

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Finite Y]
  [MeasurableSingletonClass Y] {μ : Measure Ω}

private lemma old_finite_bound {α : Type} [Finite α] (g : α → ℝ) :
    ∃ C : ℝ, ∀ a, |g a| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun a => |g a|).bddAbove
  exact ⟨C, fun a => hC ⟨a, rfl⟩⟩

private lemma old_nested_meas (K : Kernel Ω Y) [IsMarkovKernel K] (h : Ω → Y → ℝ)
    (hm : ∀ y, Measurable fun ω => h ω y) :
    Measurable fun ω => ∫ y, h ω y ∂(K ω) := by
  have := Fintype.ofFinite Y
  have hK : ∀ y : Y, Measurable fun ω => (K ω).real {y} := fun y =>
    (Kernel.measurable_coe K (measurableSet_singleton y)).ennreal_toReal
  have hE : (fun ω => ∫ y, h ω y ∂(K ω)) = fun ω => ∑ y : Y, (K ω).real {y} * h ω y := by
    funext ω
    rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  rw [hE]
  exact Finset.measurable_sum _ fun y _ => (hK y).mul (hm y)

private lemma old_nested_integrable (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    {h : Ω → Y → ℝ} (hm : ∀ y, Measurable fun ω => h ω y) {C : ℝ}
    (hC : ∀ ω y, |h ω y| ≤ C) :
    Integrable (fun ω => ∫ y, h ω y ∂(K ω)) μ := by
  refine Integrable.of_bound (old_nested_meas K h hm).aestronglyMeasurable C
    (Eventually.of_forall fun ω => ?_)
  have := norm_integral_le_of_norm_le_const (μ := K ω) (f := fun y => h ω y) (C := C)
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC ω y)
  simpa using this

private lemma old_nested_scale (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    (g wt : Y → ℝ) (c : ℝ) (hg : ∀ y, |g y| ≤ c * wt y)
    (σ : Ω → Y → ℝ) (hσ : ∀ y, Measurable fun ω => σ ω y) {B : ℝ}
    (hB : ∀ ω y, |σ ω y| ≤ B) :
    ∫ ω, ∫ y, |g y| * σ ω y ^ 2 ∂(K ω) ∂μ ≤
      c * ∫ ω, ∫ y, wt y * σ ω y ^ 2 ∂(K ω) ∂μ := by
  obtain ⟨Cg, hCg⟩ := old_finite_bound g
  obtain ⟨Cw, hCw⟩ := old_finite_bound (fun y => c * wt y)
  have hsq : ∀ ω y, σ ω y ^ 2 ≤ B ^ 2 := fun ω y => by
    have := hB ω y
    nlinarith [abs_nonneg (σ ω y), sq_abs (σ ω y)]
  have h1 : ∀ ω y, |(|g y| * σ ω y ^ 2)| ≤ |Cg| * B ^ 2 := by
    intro ω y
    rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (σ ω y))]
    exact mul_le_mul ((hCg y).trans (le_abs_self _)) (hsq ω y) (sq_nonneg _) (abs_nonneg _)
  have h2 : ∀ ω y, |c * wt y * σ ω y ^ 2| ≤ |Cw| * B ^ 2 := by
    intro ω y
    rw [abs_mul, abs_of_nonneg (sq_nonneg (σ ω y))]
    exact mul_le_mul ((hCw y).trans (le_abs_self _)) (hsq ω y) (sq_nonneg _) (abs_nonneg _)
  have hle : ∫ ω, ∫ y, |g y| * σ ω y ^ 2 ∂(K ω) ∂μ ≤
      ∫ ω, ∫ y, c * wt y * σ ω y ^ 2 ∂(K ω) ∂μ := by
    refine integral_mono (old_nested_integrable K (fun y => measurable_const.mul
      ((hσ y).pow_const 2)) h1) (old_nested_integrable K (fun y => measurable_const.mul
      ((hσ y).pow_const 2)) h2) (fun ω => ?_)
    exact integral_mono Integrable.of_finite Integrable.of_finite (fun y =>
      mul_le_mul_of_nonneg_right (hg y) (sq_nonneg _))
  have he : ∫ ω, ∫ y, c * wt y * σ ω y ^ 2 ∂(K ω) ∂μ =
      c * ∫ ω, ∫ y, wt y * σ ω y ^ 2 ∂(K ω) ∂μ := by
    simp_rw [mul_assoc, integral_const_mul]
  rw [he] at hle
  exact hle

end Nested

public theorem ShortShiftOld : SKSharp.ShortShiftOldStatement := by
  intro hR
  unfold SKSharp.ShortThen
  intro Z _ s a
  obtain ⟨kray,hRays⟩ := hR Z (shortScopeFixed s)
  unfold SKSharp.Twig.Often at hRays
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp hRays
  refine Filter.eventually_atTop.mpr ⟨a+kray+2, fun k hk => ?_⟩
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  intro x hkA u hu f w hw hLocal
  have hLoc := hLocal
  obtain ⟨hMarks,hStage,hHist,hMeas,hTest,hFourth⟩ := hLoc
  let b : Twig.Band (shortScopeFixed s) := shortCaseBand x f
  have hDirAll : ∀ (a₀ : ℕ) (v : Twig.Shift b Z a₀), Twig.Directions v kray := by
    intro a₀ v
    exact (hN₀ n hn b rfl) a₀ v
  have hA1 : (1:ℝ) ≤ x.A := x.one
  have hA0 : (0:ℝ) ≤ x.A := by linarith
  have hrpos : 0 < x.r := radius_pos (by rw [f.size]; omega : 0 < x.D.N)
  have hApos : 0 < x.A := lt_of_lt_of_le (by norm_num) hA1
  have hMpos : 0 < x.M := by
    show 0 < (x.D.N:ℝ) * (x.D.β^2*x.D.ρ)
    exact mul_pos (Nat.cast_pos.mpr x.D.positiveSize) (mul_pos (sq_pos_of_pos x.D.positiveBeta) f.ht.1)
  have hlen : u.len w ≤ w.length+2 := by
    unfold ShortRun.len ShortRun.seed
    split <;> omega
  have hlink : ∀ᵐ z ∂u.χ, u.q z ≤ rankMark u.ζ 0 (u.o z) ∧
      cellIndex x.W (u.q z) = cellIndex x.W (rankMark u.ζ 0 (u.o z)) := by
    filter_upwards [hu.spans,hu.growth.linked] with z hz hg
    exact ⟨hz.1,hg⟩
  have hact : ∀ᵐ z ∂u.χ, ∀ i : Fin (u.len w), ∀ t : ℝ,
      u.offsets w i = some t → u.o z+t ∈ Ioo 0 (u.ζ.real univ) := by
    have hacti : ∀ i : Fin (u.len w), ∀ᵐ z ∂u.χ, ∀ t : ℝ,
        u.offsets w i = some t → u.o z+t ∈ Ioo 0 (u.ζ.real univ) := by
      intro i
      rcases heq : u.offsets w i with _ | t
      · exact ae_of_all _ (fun z t' h => by cases h)
      · have hh := hMarks.1 i
        rw [heq] at hh
        filter_upwards [hh] with z hz
        intro t' ht
        cases ht
        exact hz
    exact ae_all_iff.mpr hacti
  have hgood : ∀ᵐ z ∂u.χ, u.o z ∈ Ioo 0 (u.ζ.real univ) := hu.growth.good
  have hmono : ∀ᵐ z ∂u.χ, Monotone (fun i : Fin (u.len w) => u.past w z i) := by
    filter_upwards [hact,hgood,hu.spans] with z hz1 hz2 hz3
    apply old_chain_mono hu.finite u.o u.q z (u.offsets w)
    · exact hz2.2.le
    · exact hz3.1
    · intro i t ht
      exact ⟨old_offsets_nonneg u w hrpos hApos ht,(hz1 i t ht).2.le⟩
    · exact fun i j hij hj => old_offsets_none_of_low u w hij hj
    · exact fun i j hij c d hc hd => old_offsets_mono u w hrpos hApos hij hc hd
  have e0 : ∀ z, rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z) =
      u.p w.length false z := by
    intro z
    simp only [ShortRun.p,Function.comp_apply,old_choice_false]
  have e1 : ∀ z, rankMark u.ζ (2*upperRankShift x.r x.A w.length) (u.o z) =
      u.p w.length true z := by
    intro z
    simp only [ShortRun.p,Function.comp_apply,old_choice_true]
  have hsep : ∀ᵐ z ∂u.χ, ∀ i : Fin (u.len w),
      upperShift x.r x.A w.length ≤ fineDensity x.A x.v *
        ((u.p w.length false z:ℝ)-u.past w z i) ∧
      (u.p w.length true z:ℝ)-u.past w z i ≤ upperTotalSpan x.r x.A u.j w.length := by
    filter_upwards [hStage.2.2] with z hz
    exact hz.2.2.2.1
  have hG := hMeas
  let Gm : Z → JointTest (u.len w) x.D.N := fun z y => (hG y).mk _ z
  have hGm : ∀ y, Measurable (fun z => Gm z y) := by
    intro y
    exact (hG y).stronglyMeasurable_mk.measurable
  have hGae : ∀ᵐ z ∂u.χ, Gm z = u.centered f w z := by
    have h : ∀ᵐ z ∂u.χ, ∀ y, (hG y).mk _ z = u.centered f w z y :=
      ae_all_iff.mpr fun y => ((hG y).ae_eq_mk).mono fun z hz => hz.symm
    filter_upwards [h] with z hz
    funext y
    exact hz y
  have hGtest : ∀ᵐ z ∂u.χ, shortTwigTest x.D
      (fun i => u.past w z i) (Gm z) w.length a x.W u.S u.Θ := by
    filter_upwards [hTest,hGae] with z ht he
    rw [he]
    exact ht
  have hH : 0 < x.H := by
    show 0 < rankWidth x.r x.A
    unfold rankWidth
    exact mul_pos hrpos (Real.rpow_pos_of_pos hApos _)
  have hSpos : 0 < u.S := by
    have hW : 0 < x.W := by
      show 0 < UpperFlank.width x.r x.A
      unfold UpperFlank.width
      positivity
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
  obtain ⟨cap,hcap⟩ := hu.caps
  let mkShift (i : Fin (u.len w)) : Twig.Shift b Z a :=
    { ζ := u.ζ
      finiteζ := hu.finite
      χ := u.χ
      finiteχ := hu.listFinite
      dom := by
        change u.ζ ≤ earlyLongOriginal x.O x.D s.top x.i s.K.far x.U
        exact hcap.sub
      x := u.o
      q := u.q
      j := u.j
      m := w.length
      l := u.len w
      mx := hu.growth.rankMeas
      mq := hu.growth.markMeas
      xdom := hu.scheduled
      qdom := hu.growth.markDom
      hj := by
        change (u.j:ℝ) ≤ (2*(s.Cv+1))*BudgetScale.ell x.D.N
        exact hcap.index
      hm := by change w.length ≤ x.d; exact hw
      hl := hlen
      link := hlink
      u := fun j => u.offsets w j
      hu := fun j c hc => hStage.2.1 j c hc
      span := by
        filter_upwards [hmono,hsep] with z hz₁ hz₂
        refine ⟨hz₁,?_⟩
        intro j
        change upperShift x.r x.A w.length ≤ fineDensity x.A x.v *
            ((rankMark u.ζ (upperRankShift x.r x.A w.length) (u.o z):ℝ)-u.past w z j) ∧
          (rankMark u.ζ (2*upperRankShift x.r x.A w.length) (u.o z):ℝ)-u.past w z j ≤
            upperTotalSpan x.r x.A u.j w.length
        rw [e0 z,e1 z]
        exact hz₂ j
      S := u.S
      Θ := u.Θ
      posS := hSpos
      posΘ := hΘpos
      G := Gm
      mG := hGm
      test := hGtest
      e := referenceArm i }
  have hDir : ∀ i : Fin (u.len w), Twig.Directions (mkShift i) kray := by
    intro i
    exact hDirAll a (mkShift i)
  choose F hFS using hDir
  have hFpay : ∀ i : Fin (u.len w),
      Twig.Pay u.χ (F i) (Twig.rate kray w.length * shortPolynomial u.j * x.A^100 / x.M) := by
    intro i
    exact (hFS i).1
  have hFgood : ∀ᵐ z ∂u.χ, ∀ i : Fin (u.len w),
      0 ≤ F i z ∧ ∀ K, Twig.PastLaw b.D (mkShift i).e ((mkShift i).τ z) K →
        ∀ j : Bool, Twig.payDir (mkShift i) z K
          (fun _ y => unitSpin b.D (y.2 j)) ≤ F i z := by
    exact ae_all_iff.mpr fun i => (hFS i).2
  have hc0 : (0:ℝ) ≤ Twig.rate a w.length := by unfold Twig.rate; positivity
  have hN2 : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hxm : ∀ q : Level, Measurable (Path.x x.D q) := fun q => Path.xMeas hN2 f.ht.1 q
  refine ⟨fun z => Twig.rate a w.length * ∑ i, F i z, ⟨?_, ?_⟩, ?_⟩
  · exact (integrable_finsetSum _ fun i _ => (hFpay i).1).const_mul _
  · have hpoly : 0 ≤ shortPolynomial u.j := by unfold shortPolynomial; positivity
    have hApow : x.A^100 ≤ x.A^150 := pow_le_pow_right₀ hA1 (by norm_num)
    have hrate := old_rate_slot_bound a kray k w.length (u.len w) hk hlen
    have hlast : shortPolynomial u.j * x.A^100 / x.M ≤ shortPolynomial u.j * x.A^150 / x.M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hApow hpoly) hMpos.le
    have hP0 : 0 ≤ shortPolynomial u.j * x.A^100 / x.M :=
      div_nonneg (mul_nonneg hpoly (pow_nonneg hA0 _)) hMpos.le
    calc listAbs u.χ (fun z => Twig.rate a w.length * ∑ i, F i z)
        ≤ |Twig.rate a w.length| * ∑ i, listAbs u.χ (F i) :=
          old_listAbs_smul_sum_le F _ (fun i => (hFpay i).1)
      _ ≤ Twig.rate a w.length * ∑ _i : Fin (u.len w),
            (Twig.rate kray w.length * shortPolynomial u.j * x.A^100 / x.M) := by
          rw [abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hFpay i).2) hc0
      _ = (Twig.rate a w.length * Twig.rate kray w.length * (u.len w : ℝ)) *
            (shortPolynomial u.j * x.A^100 / x.M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ Twig.rate k w.length * (shortPolynomial u.j * x.A^150 / x.M) :=
          mul_le_mul hrate hlast hP0 (by unfold Twig.rate; positivity)
      _ = u.rayPrice w k := by
          show _ = Sides.price w.length k * shortPolynomial u.j * x.A^150/x.M
          unfold Sides.price Twig.rate
          ring
  · filter_upwards [hFgood, hTest] with z hF ht
    refine ⟨mul_nonneg hc0 (Finset.sum_nonneg fun i _ => (hF i).1), ?_⟩
    intro e K hK j
    have : IsMarkovKernel K := hK.1
    have hK' : Twig.PastLaw b.D (mkShift e.slot).e ((mkShift e.slot).τ z) K := hK
    have hpay : Twig.integrated K (fun ω y => Twig.Word b (u.past w z) y *
        ⟪unitSpin x.D (y.2 j), Path.x x.D (u.p w.length true z) ω -
          Path.x x.D (u.p w.length false z) ω⟫_ℝ^2) ≤ F e.slot z := by
      have h := (hF e.slot).2 K hK' j
      unfold Twig.payDir at h
      rw [← e0 z, ← e1 z]
      exact h
    have hg : ∀ y : Twig.Record x.D (u.len w),
        |u.centered f w z (Twig.lifted y)| ≤
          Twig.rate a w.length * Twig.Word b (u.past w z) y := fun y => ht.2.1 (Twig.lifted y)
    have hσm : ∀ y : Twig.Record x.D (u.len w), Measurable fun ω =>
        ⟪unitSpin x.D (y.2 j), Path.x x.D (u.p w.length true z) ω -
          Path.x x.D (u.p w.length false z) ω⟫_ℝ := fun y =>
      (continuous_inner.measurable).comp (measurable_const.prodMk
        ((hxm _).sub (hxm _)))
    have hσB : ∀ (ω : Path.Point x.D) (y : Twig.Record x.D (u.len w)),
        |⟪unitSpin x.D (y.2 j), Path.x x.D (u.p w.length true z) ω -
          Path.x x.D (u.p w.length false z) ω⟫_ℝ| ≤ 1 * 2 := by
      intro ω y
      have h1 := Path.meanNorm x.D (u.p w.length true z) ω
      have h2 := Path.meanNorm x.D (u.p w.length false z) ω
      have h3 := Path.unitSpin_norm x.D (y.2 j)
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul h3.le ?_ (norm_nonneg _)
        (by norm_num))
      exact (norm_sub_le _ _).trans (by linarith)
    have hscale := old_nested_scale (μ := Path.law x.D) K
      (fun y => u.centered f w z (Twig.lifted y)) (fun y => Twig.Word b (u.past w z) y)
      (Twig.rate a w.length) hg _ hσm hσB
    calc _ ≤ Twig.rate a w.length * Twig.integrated K (fun ω y => Twig.Word b (u.past w z) y *
          ⟪unitSpin x.D (y.2 j), Path.x x.D (u.p w.length true z) ω -
            Path.x x.D (u.p w.length false z) ω⟫_ℝ^2) := hscale
      _ ≤ Twig.rate a w.length * F e.slot z := mul_le_mul_of_nonneg_left hpay hc0
      _ ≤ Twig.rate a w.length * ∑ i, F i z :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i _ => (hF i).1) (Finset.mem_univ _)) hc0

end SKSharp.Short.Proofs
