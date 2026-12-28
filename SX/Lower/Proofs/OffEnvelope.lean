module
public import SX.Lower.Statements.Off
import HeatFarSelection
import HeatTwoRetime
import ShortMixedResidualPayoff
import EnergyThermalSignedMoments
import PathAverage
import LowerTranslatedBudget

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Low LowerFork Thermal Heat Heat.CompactTree Heat.CompactShape Heat.MarkedNames
open Heat.Sites Heat.Spine Heat.Cubic Heat.Placement Cavity
open scoped Classical ENNReal BigOperators

noncomputable section

set_option maxHeartbeats 600000

private theorem row_depth (s : History.Word) : depth (row s) = s.length := by
  simp [depth, row]

private theorem row_length (s : History.Word) : (row s).length = s.length + 1 := by
  simp [row]

private theorem sample_radius {P : Parameters} (X : Sample P) : 0 < X.r :=
  radius_pos (by have := X.hn; omega)

private theorem price_mono_depth {d d' : ℕ} (h : d ≤ d') (c : ℕ) :
    Sides.price d c ≤ Sides.price d' c :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem two_small {d c n : ℕ} (h : n ≤ c * (d+1)^2) :
    Sides.Small d c ((2:ℝ)^n) := ⟨by positivity, pow_le_pow_right₀ (by norm_num) h⟩

private theorem length_small (d : ℕ) : Sides.Small d 1 ((2:ℝ)^(d+1)) :=
  two_small (by simpa using (Nat.le_self_pow (by decide : 2 ≠ 0) (d+1)))

private theorem length_succ_small (d : ℕ) : Sides.Small d 1 (((d+1:ℕ):ℝ)+1) :=
  (length_small d).lower (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := d+1)))

private theorem powerset_small (s : History.Word) (A : Finset (OffIndex s)) :
    Sides.Small s.length 1 (A.powerset.card:ℝ) := by
  refine (length_small s.length).lower (by positivity) ?_
  rw [Finset.card_powerset]
  push_cast
  apply pow_le_pow_right₀ (by norm_num)
  simpa [row_length] using Finset.card_le_univ A

private theorem small_power {d c : ℕ} {b : ℝ} (h : Sides.Small d c b) (p : ℕ) :
    Sides.Small d (c*p) (b^p) := by
  refine ⟨pow_nonneg h.1 p, (pow_le_pow_left₀ h.1 h.2 p).trans_eq ?_⟩
  unfold Sides.price
  rw [← pow_mul]
  congr 1
  ring

private theorem old_moment {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    (Ch : X.Charts) {t : History.Word} (ht : depth t ≤ X.d) {x : ℝ} (hx : x ∈ X.region)
    (a : Fin t.length) (p : ℕ) (hp : 2 ≤ p) :
    Path.replicaMoment X.D (X.past t x a) (X.widths t a) p ≤
      ((2:ℝ)^g * (p:ℝ)^7)^p :=
  G.localMoment (depth t) ht (X.offsets t a) _ ((Ch.stages t ht).1 a) x hx p hp

private theorem replica_has_small_pair (D : Trial) (q : Level) (w K : ℝ) (hK : 1 ≤ K)
    (h : Path.replicaMoment D q w 2 ≤ K^2) :
    ∃ a b : Configuration D.N, |(overlap D.N a b - expectedSelfOverlap D q)/w| ≤ 2*K := by
  classical
  by_contra! hlarge
  let μ := replicaLaw D q
  let _ : IsProbabilityMeasure μ := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  let f (v : Path.PairSpin D) := |(overlap D.N v.1 v.2 - expectedSelfOverlap D q)/w|^2
  have hf : Integrable (fun z : _ × Path.PairSpin D => f z.2) μ :=
    (Integrable.of_finite (f := f) (μ := μ.map Prod.snd)).comp_measurable measurable_snd
  have hh := integral_mono (integrable_const (μ := μ) ((2*K)^2)) hf fun z =>
    pow_le_pow_left₀ (by positivity) (hlarge z.2.1 z.2.2).le 2
  rw [integral_const, probReal_univ, one_smul] at hh
  change (2*K)^2 ≤ Path.replicaMoment D q w 2 at hh
  nlinarith

private theorem small_charges {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    (Ch : X.Charts) {t : History.Word} (ht : depth t ≤ X.d) {x : ℝ} (hx : x ∈ X.region) :
    ∃ w : JointName t.length → Configuration X.D.N,
      ∀ a, |X.charge t a x w| ≤ (2:ℝ)^(g+8) := by
  have h (a : Fin t.length) := replica_has_small_pair X.D (X.past t x a) (X.widths t a)
    ((2:ℝ)^g * 2^7) (by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num))
    (by simpa using old_moment G Ch ht hx a 2 (by decide))
  choose l r h using h
  refine ⟨fun a => a.1.elim (fun _ => true) (fun i => if a.2 then r i else l i), fun a => ?_⟩
  have he : (2:ℝ) * (2^g * 2^7) = 2^(g+8) := by rw [pow_add]; ring
  simpa [Sample.charge, ← he] using h a

private theorem centering_bound {P : Parameters} {X : Sample P} {g m d : ℕ} (G : X.Geo g)
    (Ch : X.Charts) (M : X.Moments m) (hd : d ≤ X.d) {x : ℝ} (hx : x ∈ X.region)
    (t : History.Word) (ht : t.length ≤ d) (e : Bool) :
    |X.average t e x (X.extend t e x (X.test t x))| ≤ Sides.price d (m+g+10) := by
  let K : ℝ := (2:ℝ)^(g+8)
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have htd : depth t ≤ d := by unfold depth; omega
  have hetd : depth (e::t) ≤ d := by simpa [depth] using ht
  obtain ⟨w,hw⟩ := small_charges G Ch (hetd.trans hd) hx
  have hcast (a : Fin t.length) :
      X.charge t a x (Sample.prev w) = X.charge (e::t) a.castSucc x w := by
    simp only [Sample.charge, Sample.prev, Sample.past, Sample.offsets, Sample.widths, Fin.snoc_castSucc]
    rfl
  have hlast : X.extend t e x (X.test t x) w =
      X.test t x (Sample.prev w) * X.charge (e::t) (Fin.last t.length) x w := by
    simp only [Sample.extend, Sample.charge, Sample.past, Sample.offsets, Sample.widths,
      Fin.snoc_last, Sample.mark]
  have test_bound (u : History.Word) (hu : depth u ≤ d) (z : JointName u.length → Configuration X.D.N)
      (hz : ∀ a, |X.charge u a x z| ≤ K) :
      |X.test u x z| ≤ Sides.price d m * (2*K)^u.length := by
    refine (M.envelope u (hu.trans hd) x hx z).trans ?_
    refine mul_le_mul (price_mono_depth hu m) ?_ (by positivity) (Sides.price_pos _ _).le
    calc
        (∏ a, (1+|X.charge u a x z|)) ≤ ∏ _a : Fin u.length, (2*K) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun a _ => by linarith [hz a])
        _ = (2*K)^u.length := by simp
  have htest := test_bound t htd (Sample.prev w) (fun a => by rw [hcast]; exact hw a.castSucc)
  have hfull := test_bound (e::t) hetd w hw
  have hcenter : X.average t e x (X.extend t e x (X.test t x)) =
      X.extend t e x (X.test t x) w - X.test (e::t) x w := by simp [Sample.test]
  have hext : |X.extend t e x (X.test t x) w| ≤ Sides.price d m * (2*K)^(t.length+1) := by
    rw [hlast, abs_mul, pow_succ, ← mul_assoc]
    have hh : |X.charge (e::t) (Fin.last t.length) x w| ≤ K := hw _
    exact mul_le_mul htest (hh.trans (by linarith)) (abs_nonneg _)
      (mul_nonneg (Sides.price_pos _ _).le (pow_nonneg (by linarith) _))
  have hkpow : Sides.Small d (g+9) ((2*K)^(d+1)) := by
    have hf : 2*K = (2:ℝ)^(g+9) := by unfold K; rw [show g+9 = g+8+1 by omega, pow_succ]; ring
    rw [hf, ← pow_mul]
    exact two_small (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) (d+1)))
  have hcap := (Sides.Small.two d).mul ((Sides.Small.paid d m).mul hkpow)
  rw [hcenter]
  refine (abs_sub _ _).trans ((add_le_add hext hfull).trans ?_)
  simp only [List.length_cons]
  calc
    Sides.price d m * (2*K)^(t.length+1) + Sides.price d m * (2*K)^(t.length+1)
        = 2 * (Sides.price d m * (2*K)^(t.length+1)) := by ring
    _ ≤ 2 * (Sides.price d m * (2*K)^(d+1)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right ht 1)) (Sides.price_pos _ _).le)
        (by norm_num)
    _ ≤ Sides.price d (m+g+10) := by
      simpa only [show 1+(m+(g+9)) = m+g+10 by omega] using hcap.2

private theorem polynomial_bound {P : Parameters} (X : Sample P) (x K : ℝ) (hK : 1 ≤ K)
    {d : ℕ} (hc : ∀ t : History.Word, t.length ≤ d → ∀ e,
      |X.average t e x (X.extend t e x (X.test t x))| ≤ K) :
    ∀ (t : History.Word), t.length ≤ d+1 → ∀ (v : Fin t.length → ℝ),
      |X.offPoly t x v| ≤ ((t.length:ℝ)+1)*K * ∏ a, max 1 |v a|
  | [], _, _ => by simpa [Sample.offPoly] using hK
  | e::t, ht, v => by
    let u := fun a : Fin t.length => v a.castSucc
    let A : ℝ := ∏ a, max 1 |u a|
    let L : ℝ := max 1 |v (Fin.last t.length)|
    have hA : 1 ≤ A := Finset.one_le_prod₀ fun _ _ => le_max_left _ _
    have hL : 1 ≤ L := le_max_left _ _
    have hAL : 1 ≤ A*L := one_le_mul_of_one_le_of_one_le hA hL
    have hi := polynomial_bound X x K hK hc t (by simp at ht; omega) u
    have hcent := hc t (by simp at ht; omega) e
    rw [Sample.offPoly]
    simp only [List.length_cons, Fin.prod_univ_castSucc, Nat.cast_succ]
    change |X.offPoly t x u * v (Fin.last t.length) - _| ≤
      ((t.length:ℝ)+1+1)*K * (A*L)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hh : |X.offPoly t x u| * |v (Fin.last t.length)| ≤ ((t.length:ℝ)+1)*K*A*L :=
      mul_le_mul hi (le_max_right _ _) (abs_nonneg _) (by positivity)
    have hKL : K ≤ K*(A*L) := le_mul_of_one_le_right (by positivity) hAL
    calc
      _ ≤ ((t.length:ℝ)+1)*K*A*L + K*(A*L) := add_le_add hh (hcent.trans hKL)
      _ = _ := by ring

private theorem product_power {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) :
    (∏ a, max 1 |v a|)^4 ≤ 1 + ∑ a, |v a|^(4*k) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a => |v a|)
    ⟨⟨0,hk⟩, Finset.mem_univ _⟩
  have hh : (∏ a, max 1 |v a|)^4 ≤ (max 1 |v a|)^(4*k) := by
    calc
      _ ≤ (∏ _ : Fin k, max 1 |v a|)^4 := by
        refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) ?_ _
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun b hb => max_le_max le_rfl (ha b hb))
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  refine hh.trans ?_
  rcases le_total |v a| 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  · rw [max_eq_right h]
    exact (Finset.single_le_sum (f := fun b => |v b|^(4*k))
      (fun _ _ => by positivity) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)

private def polynomialTerm {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)
    (A E : Finset (OffIndex s)) (w : JointName (row s).length → Configuration X.D.N)
    (p : OffIndex s → ℝ) : ℝ :=
  (X.offCoeff s x A w * ∏ a ∈ A \ E, X.charge (row s) a x w) * ∏ a ∈ E, p a

private theorem polynomial_term_bound {P : Parameters} {X : Sample P} {g m : ℕ} (G : X.Geo g)
    (Ch : X.Charts) (M : X.Moments m) (s : History.Word) (hs : s.length < X.d)
    (x : ℝ) (hx : x ∈ X.region) (A E : Finset (OffIndex s)) (hE : E ⊆ A)
    (w : JointName (row s).length → Configuration X.D.N) (p : OffIndex s → ℝ) :
    |polynomialTerm X s x A E w p| ≤ Sides.price s.length (m+g+12) *
      ∏ a, max 1 |if a ∈ E then p a else X.charge (row s) a x w| := by
  let K := Sides.price s.length (m+g+10)
  let v := fun a => X.charge (row s) a x w
  let f := fun a => max 1 |if a ∈ E then p a else v a|
  let D := (Finset.univ : Finset (OffIndex s)) \ A
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have h_nonneg (a) : 0 ≤ f a := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hcoeff : |X.offCoeff s x A w| ≤ (A.powerset.card:ℝ) *
      (((row s).length:ℝ)+1)*K * ∏ a ∈ D, f a := by
    unfold Sample.offCoeff
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpoint (B : Finset (OffIndex s)) :
        |(-1:ℝ)^(A.card-B.card) * X.offPoly (row s) x (fun a =>
            if a ∈ A then (if a ∈ B then 1 else 0) else v a)| ≤
        (((row s).length:ℝ)+1)*K * ∏ a ∈ D, f a := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hpol := polynomial_bound X x K hK (centering_bound G Ch M hs.le hx) (row s)
        (row_length s).le (fun a => if a ∈ A then (if a ∈ B then 1 else 0) else v a)
      refine hpol.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Finset.prod_sdiff (Finset.subset_univ A)]
      rw [Finset.prod_eq_one (s := A) fun a ha => by by_cases hb : a ∈ B <;> simp [ha, hb]]
      rw [mul_one]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro a ha
      have hn := (Finset.mem_sdiff.mp ha).2
      have hnE : a ∉ E := fun h => hn (hE h)
      simp [hn, hnE, f]
    calc
      _ ≤ ∑ _B ∈ A.powerset, (((row s).length:ℝ)+1)*K * ∏ a ∈ D, f a :=
        Finset.sum_le_sum fun b _ => hpoint b
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hk := powerset_small s A
  have hfac := (hk.mul (by rw [row_length]; exact length_succ_small s.length :
      Sides.Small s.length 1 (((row s).length:ℝ)+1))).mul (Sides.Small.paid s.length (m+g+10))
  have hc : (A.powerset.card:ℝ) * (((row s).length:ℝ)+1)*K ≤ Sides.price s.length (m+g+12) := by
    simpa only [show 1+1+(m+g+10) = m+g+12 by omega] using hfac.2
  have hD : |X.offCoeff s x A w| ≤ Sides.price s.length (m+g+12) * ∏ a ∈ D, f a :=
    hcoeff.trans (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun a _ => h_nonneg a))
  have hV : (∏ a ∈ A \ E, |v a|) ≤ ∏ a ∈ A \ E, f a :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => by
      simpa only [f, ite_eq_right (Finset.mem_sdiff.mp ha).2] using le_max_right (1:ℝ) |v a|
  have hP : (∏ a ∈ E, |p a|) ≤ ∏ a ∈ E, f a :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => by
      simpa only [f, ite_eq_left ha] using le_max_right (1:ℝ) |p a|
  unfold polynomialTerm
  simp only [abs_mul, Finset.abs_prod]
  calc
    _ ≤ (Sides.price s.length (m+g+12) * ∏ a ∈ D, f a) *
        (∏ a ∈ A \ E, f a) * ∏ a ∈ E, f a :=
      mul_le_mul (mul_le_mul hD hV (by positivity)
        (mul_nonneg (Sides.price_pos _ _).le (Finset.prod_nonneg fun a _ => h_nonneg a)))
        hP (by positivity) (mul_nonneg (mul_nonneg (Sides.price_pos _ _).le
          (Finset.prod_nonneg fun a _ => h_nonneg a)) (Finset.prod_nonneg fun a _ => h_nonneg a))
    _ = _ := by
      change _ = Sides.price s.length (m+g+12) * ∏ a, f a
      rw [mul_assoc, mul_assoc, Finset.prod_sdiff hE, Finset.prod_sdiff (Finset.subset_univ A)]

private theorem row_end {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ) :
    X.offEnd s true x = translatedMark (2*shift X.r s.length) x := by
  cases s <;> simp [Sample.offEnd, Sample.mark, Sample.offset, row]

private theorem old_in_window {P : Parameters} {X : Sample P} (Ch : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) (a : OffIndex s) :
    X.offOld s x a ∈ Icc (translatedMark 0 x) (X.offEnd s true x) := by
  have hd : depth (row s) ≤ X.d := (row_depth s).trans_le hs.le
  have h := (Ch.stages (row s) hd).1 a
  rw [row_depth] at h
  have hoff : X.offsets (row s) a ∈ Icc (0:ℝ) (2*shift X.r s.length) := by
    rcases h with ⟨h0, _⟩ | ⟨q, hq, hu, _⟩
    · rw [h0]
      exact ⟨le_rfl, by linarith [shift_nonneg (sample_radius X).le s.length]⟩
    · exact ⟨hu.1, hu.2.trans (by
        linarith [shift_mono_public (sample_radius X).le hq])⟩
  rw [row_end]
  exact ⟨Path.level_mono (by linarith [hoff.1]), Path.level_mono (by linarith [hoff.2])⟩

private theorem window_stage {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    (s : History.Word) (hs : s.length < X.d) {x : ℝ} (hx : x ∈ X.region) {z : Level}
    (hz : z ∈ Icc (translatedMark 0 x) (X.offEnd s true x)) :
    ∃ u, translatedMark u x = z ∧ Sides.Stage X.r s.length u (LowerFork.width X.r s.length) := by
  have hnon := shift_nonneg (sample_radius X).le s.length
  have hmax := shift_mono_public (sample_radius X).le hs.le
  have hdom (y : ℝ) (hy : y ∈ Icc x (x+2*shift X.r X.d)) : y ∈ Icc (0:ℝ) 1 := by
    have hp := (G.supp x hx y hy).1
    exact ⟨(P.J.start.trans hp.1).le, (hp.2.trans (P.J.interior.trans P.J.top.2)).le⟩
  have h0 : (translatedMark 0 x : ℝ) = x := by
    rw [translatedMark_val (by simpa using hdom x ⟨le_rfl, by linarith⟩), add_zero]
  have h1 : (X.offEnd s true x : ℝ) = x+2*shift X.r s.length := by
    rw [row_end, translatedMark_val (hdom _ ⟨by linarith, by linarith⟩)]
  have hleft : x ≤ (z:ℝ) := h0 ▸ hz.1
  have hright : (z:ℝ) ≤ x+2*shift X.r s.length := h1 ▸ hz.2
  refine ⟨(z:ℝ)-x, ?_, Or.inr ⟨s.length, le_rfl, ⟨by linarith, by linarith⟩, rfl⟩⟩
  unfold translatedMark
  rw [show x + ((z:ℝ)-x) = (z:ℝ) by ring, Path.level_self]

private theorem moment_growth (g d k : ℕ) (hk : k ≤ 4*(d+1)) :
    Sides.Small d (4*g+84) (((2:ℝ)^g * (k:ℝ)^7)^k) := by
  have hlen : d+1 ≤ 2^(d+1) := (Nat.lt_two_pow_self (n := d+1)).le
  have hk' : k ≤ 2^(3*(d+1)) := calc
    k ≤ 4*(d+1) := hk
    _ ≤ 4*2^(d+1) := Nat.mul_le_mul_left _ hlen
    _ = 2^(d+1+2) := by rw [Nat.mul_comm 4, show (4:ℕ) = 2^2 by decide, ← pow_add]
    _ ≤ 2^(3*(d+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbase : (2:ℝ)^g * (k:ℝ)^7 ≤ (2:ℝ)^(g+21*(d+1)) := by
    rw [pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ((2:ℝ)^(3*(d+1)))^7 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk') _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hexp : (g+21*(d+1))*k ≤ (4*g+84)*(d+1)^2 := by
    calc
      (g+21*(d+1))*k ≤ (g+21*(d+1))*(4*(d+1)) := Nat.mul_le_mul_left _ hk
      _ = (4*g)*(d+1) + 84*(d+1)^2 := by ring
      _ ≤ (4*g+84)*(d+1)^2 := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) _
  refine (two_small hexp).lower (by positivity) ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hbase _

private theorem local_window {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    (s : History.Word) (hs : s.length < X.d) {x : ℝ} (hx : x ∈ X.region) {z : Level}
    (hz : z ∈ Icc (translatedMark 0 x) (X.offEnd s true x)) (p : ℕ) (hp : p = 2 ∨ p = 4) :
    let w := LowerFork.width X.r s.length
    0 < w ∧ w ≤ X.r * Sides.price s.length 16 ∧
      Path.replicaMoment X.D z w p ≤ Sides.price s.length (4*g+84) := by
  obtain ⟨u, rfl, hu⟩ := window_stage G s hs hx hz
  have hstage : Sides.Stage X.r X.d u (LowerFork.width X.r s.length) := by
    rcases hu with h | ⟨q, hq, h, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, hq.trans hs.le, h, he⟩
  refine ⟨(sample_radius X).trans_le (hstage.admissible (sample_radius X) G.fits).1,
    hu.top (sample_radius X), ?_⟩
  refine (G.localMoment s.length hs.le u _ hu x hx p (by omega)).trans ?_
  exact (moment_growth g s.length p (by omega)).2

private def oldName {s : History.Word} (a : OffIndex s) (b : Bool) : OffName s :=
  .inl (some a,b)

private theorem old_name_distinct {s : History.Word} (a : OffIndex s) :
    oldName a false ≠ oldName a true := by simp [oldName]

private theorem old_fork {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) (a : OffIndex s) :
    B.oldTime a ∈ B.base.forkNodes :=
  (comb_forks _).mpr (Or.inl (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩))

private theorem assigned_old {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) (e : Bool) (x : ℝ) (hx : x ∈ X.region) (σ : Times)
    (hal : B.aligned x σ) (a : OffIndex s) :
    B.atEnd e x σ (B.oldTime a) = X.offOld s x a := by
  have hp : B.oldTime a ≠ B.p := fun he =>
    (List.nodup_cons.mp B.comb.unique).1 (List.mem_map.mpr
      ⟨_, List.mem_ofFn.mpr ⟨a,rfl⟩,he⟩)
  rw [OffPanel.atEnd, Function.update_of_ne hp, hal _ (Finset.mem_insert_of_mem (old_fork B a)),
    B.past x hx a]

private theorem scalar_trim_none {Y : Type} (keep : Y → Prop)
    (l r : Y) (p : Level) (bs : Observations Y) (hl : ¬keep l) (hr : ¬keep r)
    (hb : ∀ z ∈ bs, ¬keep z.2.1 ∧ ¬keep z.2.2) :
    (combTree l r p bs).trimKeep keep = none := by
  induction bs with
  | nil => simp [comb_empty, Scalar.scalarPairTree, CompactTree.trimKeep, CompactForest.trimKeep, twig, hl, hr]
  | cons z bs ih =>
    obtain ⟨q,a,b⟩ := z
    have hh := hb _ (List.mem_cons_self ..)
    simp [comb_cons, CompactTree.trimKeep, CompactForest.trimKeep, twig, hh.1, hh.2,
      ih (fun z hz => hb z (List.mem_cons_of_mem _ hz))]

private theorem scalar_trim_pair {Y : Type} (keep : Y → Prop)
    (l r a b : Y) (p t : Level) (bs : Observations Y) (hl : ¬keep l) (hr : ¬keep r)
    (ha : keep a) (hb : keep b) (ht : (t,a,b) ∈ bs)
    (hd : (bs.map Prod.fst).Nodup)
    (hf : ∀ z ∈ bs, z ≠ (t,a,b) → ¬keep z.2.1 ∧ ¬keep z.2.2) :
    (combTree l r p bs).trimKeep keep = some (Scalar.scalarPairTree a b t) := by
  induction bs with
  | nil => exact (List.not_mem_nil ht).elim
  | cons z bs ih =>
    obtain ⟨q,c,d⟩ := z
    have hnd := List.nodup_cons.mp hd
    have htail := fun z hz => hf z (List.mem_cons_of_mem _ hz)
    by_cases h : (q,c,d) = (t,a,b)
    · cases h
      have hn := scalar_trim_none keep l r p bs hl hr fun z hz =>
        htail z hz (fun e => hnd.1 (List.mem_map.mpr ⟨z, hz, congrArg Prod.fst e⟩))
      simp [comb_cons, CompactTree.trimKeep, CompactForest.trimKeep, twig, ha, hb, hn,
        Scalar.scalarPairTree]
    · have hn := hf _ (List.mem_cons_self ..) h
      have he := ih ((List.mem_cons.mp ht).resolve_left (Ne.symm h)) hnd.2 htail
      simp [comb_cons, CompactTree.trimKeep, CompactForest.trimKeep, twig, hn.1, hn.2, he]

private theorem atomless_sample {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g) :
    ∀ q, freeMeasure X.D {q} = 0 := by
  obtain ⟨_, _, hd⟩ := G.design
  exact WeakClock.signed_atomless P.hβ hd X.formula

private structure ResolvedPair {Y : Type} (T : CompactTree Y) (a b : Y) : Prop where
  distinct : a ≠ b
  first : a ∈ T.labels
  second : b ∈ T.labels
  separate : ¬T.shareLeaf a b

private theorem joint_route {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) {R : OffRoute s} (hR : R ∈ B.list) :
    R ∈ routes B.q B.names (historyTree (offL s) (offR s) B.p (jointPast B.oldTime)) ∧
      OffPair R.tree B.p {i,j} := by
  simpa only [OffPanel.list, List.mem_filter, decide_eq_true_eq, OffPanel.base,
    jointTree, offL, offR] using hR

private theorem route_label_set {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) {R : OffRoute s} (hR : R ∈ B.list) :
    R.tree.labels = (active ({i,j} : Cavity.Labels)).val :=
  B.comb.route_labels (joint_route B hR).1

private theorem route_mark {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) {R : OffRoute s} (hR : R ∈ B.list) {m : ℕ}
    (hm : m ∈ ({i,j} : Cavity.Labels)) :
    ResolvedPair R.tree (markLeft m) (markRight m) := by
  refine ⟨mark_distinct m, ?_, ?_, ((joint_route B hR).2 m hm).1⟩
  · rw [route_label_set B hR]
    exact (active_mark _ _ false).mpr hm
  · rw [route_label_set B hR]
    exact (active_mark _ _ true).mpr hm

private theorem physical_mark {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) {R : OffRoute s} (hR : R ∈ B.list) {m : ℕ}
    (hm : m ∈ ({i,j} : Cavity.Labels)) (τ : Times) :
    ResolvedPair (R.tree.retimeClocks τ) (markLeft m) (markRight m) := by
  have H := route_mark B hR hm
  exact ⟨H.distinct, by rw [CompactTree.retime_labels]; exact H.first,
    by rw [CompactTree.retime_labels]; exact H.second,
    fun h => H.separate ((retime_shareLeaf _ _ _ _).mp h)⟩

private theorem no_hits_of_far {P : Parameters} {X : Sample P} (Ch : X.Charts)
    {s : History.Word} (hs : s.length < X.d) {i j : ℕ} (B : OffPanel X s i j)
    {R : OffRoute s} (hR : R ∈ B.list) (e : Bool) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ)
    (hi : offSplit (R.tree.retimeClocks (B.atEnd e x σ)) i ∉ Icc (translatedMark 0 x) (X.offEnd s true x))
    (hj : offSplit (R.tree.retimeClocks (B.atEnd e x σ)) j ∉ Icc (translatedMark 0 x) (X.offEnd s true x)) :
    B.hits R = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  simp only [OffPanel.hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at ha
  have split (m : ℕ) (hm : m ∈ ({i,j} : Cavity.Labels)) (he : B.oldTime a = offSplit R.tree m) :
      offSplit (R.tree.retimeClocks (B.atEnd e x σ)) m ∈ Icc (translatedMark 0 x) (X.offEnd s true x) := by
    have H := route_mark B hR hm
    unfold offSplit
    rw [retime_split _ _ _ _ H.first H.second H.separate]
    change B.atEnd e x σ (offSplit R.tree m) ∈ _
    rw [← he, assigned_old B e x hx σ hal]
    exact old_in_window Ch s hs x a
  exact ha.elim (fun h => hi (split i (by simp) h)) (fun h => hj (split j (by simp) h))

private theorem physical_old {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    {s : History.Word} {i j : ℕ} (B : OffPanel X s i j) {R : OffRoute s} (hR : R ∈ B.list)
    (e : Bool) (x : ℝ) (hx : x ∈ X.region) (σ : Times) (hal : B.aligned x σ)
    (ho : B.ordered R e x σ) (a : OffIndex s) :
    let U := R.tree.retimeClocks (B.atEnd e x σ)
    ResolvedPair U (oldName a false) (oldName a true) ∧
      U.sharedLevel (oldName a false) (oldName a true) = X.offOld s x a := by
  intro U
  let l := oldName a false
  let r := oldName a true
  let keep (z : OffName s) := z = l ∨ z = r
  have hnew (z : OffName s × Level) (hz : z ∈ B.names) : ¬keep z.1 := by
    have hh : z.1 ∈ tags marks ({i,j} : Cavity.Labels) :=
      B.comb.tags_eq ▸ List.mem_map_of_mem hz
    obtain ⟨_, _, hh⟩ := List.mem_flatMap.mp hh
    simp only [marks, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with hh|hh <;> simp [keep, hh, mark, l, r, oldName]
  have hbase : B.base.trimKeep keep = some (Scalar.scalarPairTree l r (B.oldTime a)) := by
    refine scalar_trim_pair keep (.inl (offL s)) (.inl (offR s)) l r B.p (B.oldTime a)
      (jointPast B.oldTime) (by simp [keep, l, r, oldName, offL])
      (by simp [keep, l, r, oldName, offR]) (Or.inl rfl) (Or.inr rfl)
      (List.mem_ofFn.mpr ⟨a, rfl⟩) (List.nodup_cons.mp B.comb.unique).2 ?_
    intro z hz hn
    obtain ⟨a', rfl⟩ := List.mem_ofFn.mp hz
    have hne : a' ≠ a := fun h => hn (by subst a'; rfl)
    simp [keep, l, r, oldName, hne]
  have hsym := (route_prune hnew (joint_route B hR).1).trans hbase
  have htrim : U.trimKeep keep = some (Scalar.scalarPairTree l r (X.offOld s x a)) := by
    change (R.tree.retimeClocks (B.atEnd e x σ)).trimKeep keep = _
    rw [retime_trim, hsym, Option.map_some]
    change some (Scalar.scalarPairTree l r (B.atEnd e x σ (B.oldTime a))) = _
    rw [assigned_old B e x hx σ hal]
  have hlab : U.labels = (active ({i,j} : Cavity.Labels)).val :=
    (CompactTree.retime_labels ..).trans (route_label_set B hR)
  have hnd : U.labels.Nodup := hlab ▸ Finset.nodup _
  have hl : l ∈ U.labels := by rw [hlab]; exact active_original _ _
  have hr : r ∈ U.labels := by rw [hlab]; exact active_original _ _
  have hne : l ≠ r := old_name_distinct a
  have hh := X.Q.trimmed_pair_geometry X.D.profile.val X.D.profile.property (atomless_sample G)
    keep U _ ho.2 (show keep l from Or.inl rfl) (show keep r from Or.inr rfl)
    (@Multiset.count_eq_one_of_mem _ (fun a b => Classical.propDecidable (a = b)) _ _ hnd hl)
    (@Multiset.count_eq_one_of_mem _ (fun a b => Classical.propDecidable (a = b)) _ _ hnd hr) htrim
  refine ⟨⟨hne, hl, hr, fun h => ?_⟩, hh.2.trans ?_⟩
  · have hp := hh.1.mp h
    simp [Scalar.scalarPairTree, shareLeaf, shareLeafForest, twig, hne, Ne.symm hne] at hp
  · simp [Scalar.scalarPairTree, sharedLevel, sharedLevelForest, twig, CompactTree.labels, hne, Ne.symm hne]

private theorem mark_fluctuation {P : Parameters} (X : Sample P) {s : History.Word}
    (U : OffTree s) (m : ℕ) (hm : ResolvedPair U (markLeft m) (markRight m))
    (w : OffName s → Configuration X.D.N) :
    markedFluctuation X.D m U w =
      centeredDrawOverlap X.D (offSplit U m) (w (markLeft m), w (markRight m)) := by
  unfold markedFluctuation
  rw [ite_eq_right hm.separate]
  rfl

private theorem anchored_marginal {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    {O : Type} (S : Spine (Name O)) (A : Multiset (Name O)) (hS : S.ordered 0)
    (U : CompactTree (Name O)) (hU : U = S.plug (.leaf A)) (ho : U.orderedForks)
    (hn : U.labels.Nodup) {a b : Name O} (H : ResolvedPair U a b)
    (q : Level) (hq : U.sharedLevel a b = q) (w : ℝ) (p : ℕ) :
    (∫ z, |centeredDrawOverlap X.D q (anchoredSpins X.D S A z a, anchoredSpins X.D S A z b)/w|^p
      ∂anchoredLaw X.D X.ht.1 S) = Path.replicaMoment X.D q w p := by
  let F := localPower X.D q w p
  let M : Finset (Name O) := {a,b}
  have he := namedTrialEndpoint_pair_in X.D (n := X.n-1) (by have := X.hn; omega)
    (by rw [X.hN]; have := X.hn; omega) X.ht X.hc (atomless_sample G)
    U ho hn H.distinct H.first H.second H.separate F M (by simp [M]) (by simp [M])
  rw [hq] at he
  have hbridge :
      U.namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (fun v => F (v a, v b)) =
        namedTrialEndpoint X.D X.ht.1 M (fun z => F (readAssignment z a, readAssignment z b)) U := by
    unfold CompactTree.namedEval namedTrialEndpoint endpointValue
    dsimp only
    rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 U (Deletion.from_strict ho)), mapClocks_id]
    apply integral_congr_ae (.of_forall fun z => ?_)
    rw [read_mem _ (show a ∈ M by simp [M]), read_mem _ (show b ∈ M by simp [M])]
  have hread := namedEval_anchored X.D X.ht.1 S hS A (hU ▸ hn) (fun v => F (v a, v b))
  rw [← hU] at hread
  exact hread.symm.trans (hbridge.trans he)

private theorem conditional_jensen (D : Trial) (ht : 0 < D.ρ) (q : Level) (w : ℝ) (p : ℕ) (hp : 0 < p) :
    ∀ᵐ z ∂Path.law D, |centeredSelf D q z/w|^p ≤ Path.sidePair D q w p z := by
  filter_upwards [pathPairRead_centered D ht q] with z hz
  let K := (Path.draw D q z).prod (Path.draw D q z)
  let _ : IsProbabilityMeasure (Path.draw D q z) := (Path.drawMarkov D q).isProbabilityMeasure z
  let _ : IsProbabilityMeasure K := by unfold K; infer_instance
  let G (v : Path.PairSpin D) := centeredDrawOverlap D q v / w
  have hj := MomentBound.jensen (χ := K) (F := G) (p := p)
    (by rw [probReal_univ]) Integrable.of_finite Integrable.of_finite hp
  have hmean : (∫ y, G y ∂K) = centeredSelf D q z / w := by
    simp only [G, div_eq_mul_inv, integral_mul_const]
    exact congrArg (· * w⁻¹) hz
  have hpower := pathPairRead_power D q w p z
  rw [hmean] at hj
  exact hj.trans_eq hpower

private theorem centered_power_measurable (D : Trial) (q : Level) (w : ℝ) (p : ℕ) :
    Measurable (fun z : SKUpper.Sample D => |centeredSelf D q z/w|^p) :=
  ((((measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub
    (measurable_const (a := expectedSelfOverlap D q))).div_const w).abs.pow_const p)

private theorem predictor_path_integral (D : Trial) (ht : 0 < D.ρ) (q : Level) (w : ℝ) (p : ℕ) :
    (∫ z, |anchorPredictor D ht q z.1/w|^p ∂trialNativeLaw D ht) =
      ∫ z, |centeredSelf D q z/w|^p ∂physicalLaw D := by
  let f := fun z : AnisotropicDisorderBrownianSample D.N × Configuration D.N =>
    |anchorPredictor D ht q z.1/w|^p
  let g := fun z : SKUpper.Sample D => |centeredSelf D q z/w|^p
  have hg : Measurable g := centered_power_measurable D q w p
  change (∫ z, f z ∂trialNativeLaw D ht) = ∫ z, g z ∂physicalLaw D
  rw [← trialNativeLaw_compression D ht,
    integral_map measurable_standardSKMarkedCompression.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [nativeForkPredictor_ae D ht q] with z hz
  exact congrArg (fun u : ℝ => |u/w|^p) hz

private theorem centered_power_integrable (D : Trial) (q : Level) (w : ℝ) (p : ℕ) :
    Integrable (fun z : Path.Point D => |centeredSelf D q z/w|^p) (Path.law D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure (Path.law D) :=
    inferInstanceAs (IsProbabilityMeasure (physicalLaw D).completion)
  have hm : Measurable (fun z : Path.Point D => |centeredSelf D q z/w|^p) :=
    (centered_power_measurable D q w p).comp (Path.measurable_sample D)
  refine Integrable.of_bound hm.aestronglyMeasurable ((1/|w|)^p) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), abs_div]
  exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (abs_nonneg _))
    (div_le_div_of_nonneg_right (Path.centeredSelf_bound D q z) (abs_nonneg _)) _

private theorem side_power_integrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (w : ℝ) (p : ℕ) :
    Integrable (Path.sidePair D q w p) (Path.law D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure (Path.law D) :=
    inferInstanceAs (IsProbabilityMeasure (physicalLaw D).completion)
  have hm := Sides.side_known hN ht q w p
  refine Integrable.of_bound ((hm.mono (Path.pastLe hN ht q) le_rfl).aestronglyMeasurable)
    ((2/|w|)^p) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Path.sidePair_nonneg D q w p z)]
  exact Path.sidePair_bound D q w p z

private theorem predictor_path_power (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (w : ℝ) (p : ℕ) (hp : 0 < p) :
    (∫ z, |anchorPredictor D ht q z.1/w|^p ∂trialNativeLaw D ht) ≤
      Path.replicaMoment D q w p := by
  calc
    _ = ∫ z : SKUpper.Sample D, |centeredSelf D q z/w|^p ∂physicalLaw D :=
      predictor_path_integral D ht q w p
    _ = ∫ z : Path.Point D, |centeredSelf D q z/w|^p ∂Path.law D :=
      (Energy.integral_measure_completion (physicalLaw D) _ (centered_power_measurable D q w p)).symm
    _ ≤ ∫ z, Path.sidePair D q w p z ∂Path.law D :=
      integral_mono_ae (centered_power_integrable D q w p) (side_power_integrable D hN ht q w p)
        (conditional_jensen D ht q w p hp)
    _ = _ := Energy.sidePair_integral_eq_replicaMoment D hN ht q w p

private theorem predictor_marginal {O : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (q : Level) (w : ℝ) (p : ℕ) (hp : 0 < p) :
    (∫ z : AnchoredOutcome D S, |anchorPredictor D ht q z.1.1/w|^p ∂anchoredLaw D ht S) ≤
      Path.replicaMoment D q w p := by
  let ν := trialNativeLaw D ht
  let f := fun z : AnisotropicDisorderBrownianSample D.N × Configuration D.N =>
    |anchorPredictor D ht q z.1/w|^p
  have hf : Measurable f :=
    (((anchorPredictor_measurable D ht q).comp measurable_fst).div_const w).abs.pow_const _
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  have hmap : (anchoredLaw D ht S).map Prod.fst = ν := by
    change (ν ⊗ₘ (S.sideKernel (trialCompleted D ht) D.profile.val).comap Prod.fst measurable_fst).fst = ν
    exact Measure.fst_compProd _ _
  have hfmap : (∫ z, f z.1 ∂anchoredLaw D ht S) = ∫ z, f z ∂ν := by
    rw [← hmap, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  exact hfmap.trans_le (predictor_path_power D hN ht q w p hp)

private def predictors {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)
    (a : OffIndex s) (ω : AnisotropicDisorderBrownianSample X.D.N) :=
  anchorPredictor X.D X.ht.1 (X.offOld s x a) ω / X.widths (row s) a

private theorem predictors_measurable {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)
    (a : OffIndex s) : Measurable (predictors X s x a) :=
  (anchorPredictor_measurable _ _ _).div_const _

private theorem predictors_bound {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)
    (a : OffIndex s) (ω : AnisotropicDisorderBrownianSample X.D.N) :
    ‖predictors X s x a ω‖ ≤ 2 / |X.widths (row s) a| := by
  rw [predictors, norm_div, Real.norm_eq_abs (X.widths (row s) a)]
  exact div_le_div_of_nonneg_right (anchorPredictor_bound _ _ _ _) (abs_nonneg _)

private theorem predictor_product {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)
    (E : Finset (OffIndex s)) :
    Measurable (fun ω => ∏ a ∈ E, predictors X s x a ω) ∧
      ∀ ω, ‖∏ a ∈ E, predictors X s x a ω‖ ≤ ∏ a ∈ E, 2 / |X.widths (row s) a| := by
  refine ⟨Finset.measurable_prod _ (fun a _ => predictors_measurable X s x a), fun ω => ?_⟩
  simp only [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) (fun a _ => predictors_bound X s x a ω)

private theorem integrable_weighted {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (A : Multiset (Name O)) (F : (Name O → Configuration D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) (hW : Measurable W)
    {K : ℝ} (hK : ∀ ω, ‖W ω‖ ≤ K) :
    Integrable (fun z => F (anchoredSpins D S A z) * W z.1.1) (anchoredLaw D ht S) := by
  let _ := anchoredLaw_probability D ht S
  let f (p : Outcome (Configuration D.N) (S.sideSpinShape A)) := F (readName _ p)
  let L := ∑ p, ‖f p‖
  refine Integrable.of_bound
    ((anchoredSpins_function_measurable D S A F).mul (hW.comp measurable_fst.fst)).aestronglyMeasurable
    (L*K) (.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul
    (Finset.single_le_sum (f := fun p => ‖f p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (S.readSideSpin A z)))
    (hK _) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private def markCharge {P : Parameters} (X : Sample P) {s : History.Word}
    (U : OffTree s) (m : ℕ) (v : OffName s → Configuration X.D.N) :=
  centeredDrawOverlap X.D (offSplit U m) (v (markLeft m), v (markRight m))

private structure EnvelopeFrame {P : Parameters} (X : Sample P) (s : History.Word)
    (i j : ℕ) (x : ℝ) (U : OffTree s) where
  focus : LeafFocus (OffName s)
  focused : U.focus (.inl (offL s)) = some focus
  plugged : U = focus.stem.plug (.leaf focus.terminal)
  ordered : U.orderedForks
  names : U.labels = (active ({i,j} : Cavity.Labels)).val
  marked : ∀ m ∈ ({i,j} : Cavity.Labels), ResolvedPair U (markLeft m) (markRight m)
  retained : ∀ a : OffIndex s, ResolvedPair U (oldName a false) (oldName a true) ∧
    U.sharedLevel (oldName a false) (oldName a true) = X.offOld s x a

section Frame

variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {x : ℝ} {U : OffTree s}
variable (F : EnvelopeFrame X s i j x U)

include F in
private theorem EnvelopeFrame.nodup : U.labels.Nodup := F.names ▸ Finset.nodup _

include F in
private theorem EnvelopeFrame.forward : U.forward 0 := Sites.forward 0 U (Deletion.from_strict F.ordered)

private theorem EnvelopeFrame.stem_ordered : F.focus.stem.ordered 0 :=
  ((F.focus.stem.clockOrdered_plug 0 (.leaf F.focus.terminal)).mp (F.plugged ▸ F.forward)).1

private abbrev EnvelopeFrame.Outcome := AnchoredOutcome X.D F.focus.stem

private def EnvelopeFrame.measure : Measure F.Outcome := anchoredLaw X.D X.ht.1 F.focus.stem

private def EnvelopeFrame.spins : F.Outcome → OffName s → Configuration X.D.N :=
  anchoredSpins X.D F.focus.stem F.focus.terminal

private def EnvelopeFrame.charge (m : ℕ) (z : F.Outcome) :=
  markCharge X U m (F.spins z)

private def EnvelopeFrame.weight (A E : Finset (OffIndex s)) (z : F.Outcome) :=
  polynomialTerm X s x A E (old (F.spins z)) (fun a => predictors X s x a z.1.1)

private theorem EnvelopeFrame.integrable (W : (OffName s → Configuration X.D.N) → ℝ) :
    Integrable (fun z => W (F.spins z)) F.measure :=
  anchoredSpins_function_integrable X.D X.ht.1 F.focus.stem F.focus.terminal W

private theorem EnvelopeFrame.mark_power {g : ℕ} (G : X.Geo g) (m : ℕ) (hm : m ∈ ({i,j} : Labels))
    (w : ℝ) (p : ℕ) :
    (∫ z, |F.charge m z / w|^p ∂F.measure) = Path.replicaMoment X.D (offSplit U m) w p :=
  anchored_marginal G _ _ F.stem_ordered U F.plugged F.ordered F.nodup (F.marked m hm) _ rfl w p

private theorem EnvelopeFrame.old_power {g : ℕ} (G : X.Geo g) (a : OffIndex s) (p : ℕ) :
    (∫ z, |X.charge (row s) a x (old (F.spins z))|^p ∂F.measure) =
      Path.replicaMoment X.D (X.offOld s x a) (X.widths (row s) a) p :=
  anchored_marginal G _ _ F.stem_ordered U F.plugged F.ordered F.nodup (F.retained a).1 _
    (F.retained a).2 _ p

private theorem EnvelopeFrame.read (hij : i ≠ j) (A : Finset (OffIndex s)) :
    X.offMoment s x i j A U = ∑ E ∈ A.powerset, (-1:ℝ)^E.card *
      ∫ z, F.weight A E z * (F.charge i z * F.charge j z) ∂F.measure := by
  let M : Finset (OffName s) := active ({i,j} : Cavity.Labels)
  have ha : (Sum.inl (offL s) : OffName s) ∈ U.labels := by
    rw [F.names]
    exact active_original _ _
  have hcount (a : OffName s) (ha : a ∈ M) :
      @Multiset.count _ (fun z w => Classical.propDecidable (z = w)) a
        (F.focus.stem.plug (.leaf F.focus.terminal)).labels = 1 :=
    @Multiset.count_eq_one_of_mem _ (fun z w => Classical.propDecidable (z = w)) _ _
      (F.plugged ▸ F.nodup) ((F.plugged ▸ F.names).symm ▸ (show a ∈ M.val from ha))
  have hn : shapeLabels (F.focus.stem.sideSpinShape F.focus.terminal) = M.val :=
    (F.focus.stem.sideSpinShape_labels F.focus.terminal).trans (F.plugged ▸ F.names)
  unfold Sample.offMoment
  apply Finset.sum_congr rfl
  intro E _
  congr 1
  have hW := predictor_product X s x E
  change clippedAnchorNamed _ _ _ _ _ M _ (fun ω => ∏ a ∈ E, predictors X s x a ω) = _
  rw [clippedAnchorNamed_eq _ _ _ _ U F.forward _ _ _ F.nodup ha,
    CompactTree.anchoredNamed, F.focused, Option.elim_some,
    Spine.anchoredNamed_sideLaw _ _ _ _ _ _ _ _ hW.1 hW.2 hcount]
  apply integral_congr_ae (.of_forall fun z => ?_)
  have hr : readAssignment (readNames M _ (F.focus.stem.readSideSpin F.focus.terminal z)) =
      F.spins z := Rearranged.complete_read hn _
  dsimp only
  rw [hr, Finset.prod_insert (by simpa using hij), Finset.prod_singleton,
    mark_fluctuation X U i (F.marked i (by simp)), mark_fluctuation X U j (F.marked j (by simp))]
  unfold EnvelopeFrame.weight EnvelopeFrame.charge markCharge polynomialTerm
  ring

private theorem EnvelopeFrame.integrable_term (A E : Finset (OffIndex s)) (a b : ℕ) :
    Integrable (fun z => F.weight A E z * (F.charge a z * F.charge b z)) F.measure := by
  let W := fun ω => ∏ a ∈ E, predictors X s x a ω
  let G := fun v : OffName s → Configuration X.D.N =>
    (X.offCoeff s x A (old v) * ∏ a ∈ A \ E, X.charge (row s) a x (old v)) *
      (centeredDrawOverlap X.D (offSplit U a) (v (markLeft a), v (markRight a)) *
        centeredDrawOverlap X.D (offSplit U b) (v (markLeft b), v (markRight b)))
  have hW := predictor_product X s x E
  change Integrable _ (anchoredLaw X.D X.ht.1 F.focus.stem)
  convert integrable_weighted X.D X.ht.1 F.focus.stem F.focus.terminal G W hW.1 hW.2 using 1
  funext z
  simp only [EnvelopeFrame.weight, EnvelopeFrame.charge, markCharge, polynomialTerm, G, W, EnvelopeFrame.spins]
  ring

private theorem EnvelopeFrame.integrable_weight_four (A E : Finset (OffIndex s)) :
    Integrable (fun z => |F.weight A E z|^4) F.measure := by
  let W := fun ω => (∏ a ∈ E, predictors X s x a ω)^4
  let G := fun v : OffName s → Configuration X.D.N =>
    (X.offCoeff s x A (old v) * ∏ a ∈ A \ E, X.charge (row s) a x (old v))^4
  have hW := predictor_product X s x E
  have hb (ω) : ‖W ω‖ ≤ (∏ a ∈ E, 2 / |X.widths (row s) a|)^4 := by
    change ‖(∏ a ∈ E, predictors X s x a ω)^4‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hW.2 ω) _
  change Integrable _ (anchoredLaw X.D X.ht.1 F.focus.stem)
  convert integrable_weighted X.D X.ht.1 F.focus.stem F.focus.terminal G W (hW.1.pow_const _) hb using 1
  funext z
  simp only [EnvelopeFrame.weight, polynomialTerm, EnvelopeFrame.spins, G, W,
    show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, mul_pow]

end Frame

private theorem young_abs (a b : ℝ) : |a*b| ≤ a^2 + b^2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

private theorem local_product_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (w : ℝ) (hw : 0 < w) (f L R : Ω → ℝ)
    (hI : Integrable (fun z => f z * (L z*R z)) μ)
    (hf : Integrable (fun z => |f z|^4) μ)
    (hL : Integrable (fun z => |L z / w|^4) μ)
    (hR : Integrable (fun z => (R z)^2) μ) :
    |∫ z, f z * (L z*R z) ∂μ| ≤
      w^2 * ((∫ z, |f z|^4 ∂μ) + (∫ z, |L z/w|^4 ∂μ)) + ∫ z, (R z)^2 ∂μ := by
  refine abs_integral_le_integral_abs.trans ?_
  have hp (z : Ω) : |f z * (L z * R z)| ≤ w^2 * (|f z|^4 + |L z/w|^4) + (R z)^2 := by
    rw [← mul_assoc]
    have he : f z * L z = w * (f z * (L z/w)) := by field_simp
    refine (young_abs _ _).trans ?_
    rw [he, mul_pow, mul_pow]
    have h := young_abs (f z^2) ((L z/w)^2)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at h
    simp only [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg w)) le_rfl
  refine (integral_mono hI.abs (((hf.add hL).const_mul (w^2)).add hR) hp).trans_eq ?_
  change (∫ z, w^2 * (|f z|^4 + |L z/w|^4) + (R z)^2 ∂μ) = _
  have hi : Integrable (fun z => w^2 * (|f z|^4 + |L z/w|^4)) μ := (hf.add hL).const_mul _
  rw [integral_add hi hR, integral_const_mul, integral_add hf hL]

private theorem width_squared {d : ℕ} {r w : ℝ} (hw : 0 ≤ w)
    (h : w ≤ r * Sides.price d 16) : w^2 ≤ Sides.price d 32 * r^2 := by
  calc
    _ ≤ (r * Sides.price d 16)^2 := pow_le_pow_left₀ hw h 2
    _ = (Sides.price d 16)^2 * r^2 := by rw [mul_pow, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (small_power (Sides.Small.paid d 16) 2).2 (sq_nonneg _)

private theorem one_le_price (d c : ℕ) : 1 ≤ Sides.price d c :=
  one_le_pow₀ (by norm_num)

private def subsetExponent (g m : ℕ) := 4*(m+g+12) + 3*(4*g+84) + 68

section Local

variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {x : ℝ} {U : OffTree s}
variable (F : EnvelopeFrame X s i j x U)

private theorem EnvelopeFrame.second_cost {g : ℕ} (G : X.Geo g) (hs : s.length < X.d) (hx : x ∈ X.region)
    (m : ℕ) (hm : m ∈ ({i,j} : Labels)) (c : ℝ) (hc : OffCeiling X s x (offSplit U m) U.forkNodes c) :
    (∫ z, (F.charge m z)^2 ∂F.measure) ≤ Sides.price s.length (32+(4*g+84)) * c := by
  have he := F.mark_power G m hm 1 2
  simp only [div_one, sq_abs] at he
  rw [he]
  by_cases hnear : offSplit U m ∈ Icc (translatedMark 0 x) (X.offEnd s true x)
  · let w := LowerFork.width X.r s.length
    obtain ⟨hw, hwt, hmp⟩ := local_window G s hs hx hnear 2 (Or.inl rfl)
    have hw2 := width_squared hw.le hwt
    rw [Energy.replicaMoment_scale X.D _ hw 2]
    calc
      _ ≤ (Sides.price s.length 32 * X.r^2) * Sides.price s.length (4*g+84) :=
        mul_le_mul hw2 hmp (Energy.replicaMoment_nonneg' _ _ _ _) (by
          exact mul_nonneg (Sides.price_pos _ _).le (sq_nonneg _))
      _ = (Sides.price s.length 32 * Sides.price s.length (4*g+84)) * X.r^2 := by ring
      _ ≤ _ := mul_le_mul ((Sides.Small.paid _ 32).mul (Sides.Small.paid _ (4*g+84))).2 hc.1
        (sq_nonneg _) (Sides.price_pos _ _).le
  · exact ((hc.2 hnear).1).trans (le_mul_of_one_le_left
      ((sq_nonneg X.r).trans hc.1) (one_le_price _ _))

private def EnvelopeFrame.input (E : Finset (OffIndex s)) (a : OffIndex s) (z : F.Outcome) :=
  if a ∈ E then predictors X s x a z.1.1 else X.charge (row s) a x (old (F.spins z))

private theorem EnvelopeFrame.input_bound {g : ℕ} (G : X.Geo g) (Ch : X.Charts)
    (hs : s.length < X.d) (hx : x ∈ X.region) (E : Finset (OffIndex s)) (a : OffIndex s) :
    Integrable (fun z => |F.input E a z|^(offOrder s)) F.measure ∧
      (∫ z, |F.input E a z|^(offOrder s) ∂F.measure) ≤ Sides.price s.length (4*g+84) := by
  have ho : 2 ≤ offOrder s := by unfold offOrder; omega
  have hmoment := (old_moment G Ch ((row_depth s).trans_le hs.le) hx a _ ho).trans
    (moment_growth g s.length _ le_rfl).2
  by_cases ha : a ∈ E
  · simp only [EnvelopeFrame.input, ite_eq_left ha]
    let _ : IsProbabilityMeasure F.measure := anchoredLaw_probability X.D X.ht.1 F.focus.stem
    refine ⟨?_, (predictor_marginal X.D (by rw [X.hN]; exact X.hn) X.ht.1 F.focus.stem _
      _ _ (by omega)).trans hmoment⟩
    have hmeas := ((predictors_measurable X s x a).comp
      (measurable_fst.fst : Measurable (fun z : F.Outcome => z.1.1))).abs.pow_const (offOrder s)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((2/|X.widths (row s) a|)^(offOrder s)) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (predictors_bound X s x a z.1.1) _
  · simp only [EnvelopeFrame.input, ite_eq_right ha]
    exact ⟨F.integrable (fun v => |X.charge (row s) a x (old v)|^(offOrder s)),
      (F.old_power G a _).trans_le hmoment⟩

private theorem EnvelopeFrame.weight_fourth {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) (hx : x ∈ X.region) (A E : Finset (OffIndex s)) (hE : E ⊆ A) :
    (∫ z, |F.weight A E z|^4 ∂F.measure) ≤
      (Sides.price s.length (m+g+12))^4 * (1 + ((s.length+1:ℕ):ℝ)*Sides.price s.length (4*g+84)) := by
  let p := Sides.price s.length (m+g+12)
  let h (a : OffIndex s) (z : F.Outcome) := |F.input E a z|^(offOrder s)
  have hpt (z : F.Outcome) : |F.weight A E z|^4 ≤ p^4 * (1+∑ a, h a z) := by
    have h0 := polynomial_term_bound G Ch M s hs x hx A E hE (old (F.spins z))
      (fun a => predictors X s x a z.1.1)
    change |F.weight A E z| ≤ p * ∏ a, max 1 |F.input E a z| at h0
    have hv := product_power (by rw [row_length]; omega) (fun a => F.input E a z)
    have hv' : (∏ a, max 1 |F.input E a z|)^4 ≤ 1 + ∑ a, h a z := by
      simpa only [h, offOrder, row_length] using hv
    calc
      _ ≤ (p * ∏ a, max 1 |F.input E a z|)^4 := pow_le_pow_left₀ (abs_nonneg _) h0 _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hv' (by positivity)
  let _ : IsProbabilityMeasure F.measure := anchoredLaw_probability X.D X.ht.1 F.focus.stem
  have hi (a : OffIndex s) : Integrable (h a) F.measure := (F.input_bound G Ch hs hx E a).1
  have hsI : Integrable (fun z => ∑ a, h a z) F.measure := integrable_finsetSum _ fun a _ => hi a
  refine (integral_mono (F.integrable_weight_four A E)
    (((integrable_const 1).add hsI).const_mul (p^4)) hpt).trans ?_
  change (∫ z, p^4 * (1+∑ a, h a z) ∂F.measure) ≤ _
  rw [integral_const_mul, integral_add (integrable_const 1) hsI,
    integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun a _ => hi a)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _a : OffIndex s, Sides.price s.length (4*g+84) :=
      Finset.sum_le_sum fun a _ => (F.input_bound G Ch hs hx E a).2
    _ = _ := by simp [row_length, Finset.sum_const, nsmul_eq_mul]

private theorem EnvelopeFrame.local_subset {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) (hx : x ∈ X.region) (A E : Finset (OffIndex s)) (hE : E ⊆ A)
    (a b : ℕ) (ha : a ∈ ({i,j} : Labels)) (hb : b ∈ ({i,j} : Labels))
    (hnear : offSplit U a ∈ Icc (translatedMark 0 x) (X.offEnd s true x))
    (c d : ℝ) (hc : X.r^2 ≤ c) (hd : OffCeiling X s x (offSplit U b) U.forkNodes d) :
    |∫ z, F.weight A E z * (F.charge a z * F.charge b z) ∂F.measure| ≤
      Sides.price s.length (subsetExponent g m) * (c+d) := by
  let w := LowerFork.width X.r s.length
  let K := Sides.price s.length (m+g+12)
  let H := Sides.price s.length (4*g+84)
  let J := K^4*(1+((s.length+1:ℕ):ℝ)*H)+H
  let W := Sides.price s.length 32
  let B := Sides.price s.length (32+(4*g+84))
  obtain ⟨hw, hwt, hmp⟩ := local_window G s hs hx hnear 4 (Or.inr rfl)
  have hl := (F.mark_power G a ha w 4).trans_le hmp
  have hr := F.second_cost G hs hx b hb d hd
  have hf := F.weight_fourth G Ch M hs hx A E hE
  have hI := local_product_integral w hw (F.weight A E) (F.charge a) (F.charge b)
    (F.integrable_term A E a b) (F.integrable_weight_four A E)
    (F.integrable (fun v => |markCharge X U a v / w|^4))
    (F.integrable (fun v => (markCharge X U b v)^2))
  have hJ : Sides.Small s.length (3 + (m+g+12)*4 + 2*(4*g+84)) J := by
    have hH := Sides.Small.paid s.length (4*g+84)
    have hK := small_power (Sides.Small.paid s.length (m+g+12)) 4
    have hn : Sides.Small s.length 1 (((s.length+1:ℕ):ℝ)) :=
      (length_succ_small s.length).lower (by positivity) (by linarith)
    have h := (hK.mul ((Sides.Small.unit s.length).add (hn.mul hH))).add hH
    convert h using 1
    ring
  have hsmall : Sides.Small s.length (subsetExponent g m) (W*J+B) := by
    have h := (((Sides.Small.paid s.length 32).mul hJ).add (Sides.Small.paid s.length (32+(4*g+84))))
    convert h using 1
    unfold subsetExponent
    ring
  have hcd : 0 ≤ c+d := add_nonneg ((sq_nonneg X.r).trans hc) ((sq_nonneg X.r).trans hd.1)
  calc
    _ ≤ w^2*J + B*d := hI.trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hf hl) (sq_nonneg _)) hr)
    _ ≤ (W*J)*c+B*d := by
      have h := (width_squared hw.le hwt).trans
        (mul_le_mul_of_nonneg_left hc (Sides.price_pos _ _).le)
      exact add_le_add ((mul_le_mul_of_nonneg_right h hJ.1).trans_eq (by ring)) le_rfl
    _ ≤ (W*J+B)*(c+d) := by
      have hp := mul_nonneg (mul_nonneg (show 0 ≤ W from (Sides.price_pos _ _).le) hJ.1)
        ((sq_nonneg X.r).trans hd.1)
      have hq := mul_nonneg (show 0 ≤ B from (Sides.price_pos _ _).le) ((sq_nonneg X.r).trans hc)
      nlinarith only [hp, hq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.2 hcd

end Local

section Far

variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {x : ℝ} {U : OffTree s}
variable (F : EnvelopeFrame X s i j x U)

private theorem EnvelopeFrame.far_pair {g : ℕ} (G : X.Geo g) (Ch : X.Charts) (hs : s.length < X.d)
    (m : ℕ) (hm : m ∈ ({i,j} : Labels))
    (hfar : offSplit U m ∉ Icc (translatedMark 0 x) (X.offEnd s true x))
    (c : ℝ) (hc : OffCeiling X s x (offSplit U m) U.forkNodes c) (a : OffIndex s) :
    (∫ z, |X.charge (row s) a x (old (F.spins z))|^(offOrder s) * (F.charge m z)^2 ∂F.measure) ≤ c := by
  let l := oldName a false
  let r := oldName a true
  let t := X.offOld s x a
  let w := X.widths (row s) a
  have h := F.retained a
  have H := F.marked m hm
  have hp : PairNames U l r (markLeft m) (markRight m) :=
    ⟨⟨h.1.distinct, by simp [l, oldName, mark], by simp [l, oldName, mark],
      by simp [r, oldName, mark], by simp [r, oldName, mark], H.distinct⟩,
      F.nodup, h.1.first, h.1.second, H.first, H.second, h.1.separate, H.separate⟩
  have hne : t ≠ offSplit U m := fun hh => hfar (hh ▸ old_in_window Ch s hs x a)
  obtain ⟨v, hv, hprice⟩ := weightedPair_far X.D (n := X.n-1) (by have := X.hn; omega)
    (by rw [X.hN]; have := X.hn; omega) X.ht X.hc (atomless_sample G) hp F.ordered w (offOrder s) 2
    h.2 rfl hne
  let payoff (z : OffName s → Configuration X.D.N) :=
    localPower X.D t w (offOrder s) (z l,z r) * localPower X.D (offSplit U m) 1 2 (z (markLeft m),z (markRight m))
  have he := namedEval_anchored X.D X.ht.1 F.focus.stem F.stem_ordered F.focus.terminal
    (F.plugged ▸ F.nodup) payoff
  rw [← F.plugged] at he
  have hE : (∫ z, |X.charge (row s) a x (old (F.spins z))|^(offOrder s) * (F.charge m z)^2 ∂F.measure) =
      ∫ z, payoff (F.spins z) ∂F.measure := by
    apply integral_congr_ae (.of_forall fun z => ?_)
    simp only [payoff, localPower, EnvelopeFrame.charge, markCharge, centeredDrawOverlap, div_one, sq_abs]
    rfl
  rw [hE]
  change (∫ z, payoff (anchoredSpins X.D F.focus.stem F.focus.terminal z)
    ∂anchoredLaw X.D X.ht.1 F.focus.stem) ≤ c
  rw [← he]
  change weightedPair X.D X.ht.1 w (offOrder s) 2 l r (markLeft m) (markRight m) t U ≤ c
  exact hprice.trans_le ((hc.2 hfar).2 a v hv)

private theorem EnvelopeFrame.far_square {g : ℕ} (G : X.Geo g) (Ch : X.Charts) (hs : s.length < X.d)
    (m : ℕ) (hm : m ∈ ({i,j} : Labels))
    (hfar : offSplit U m ∉ Icc (translatedMark 0 x) (X.offEnd s true x))
    (c : ℝ) (hc : OffCeiling X s x (offSplit U m) U.forkNodes c) :
    (∫ z, (1+∑ a, |X.charge (row s) a x (old (F.spins z))|^(offOrder s)) *
      (F.charge m z)^2 ∂F.measure) ≤ (((s.length+1:ℕ):ℝ)+1)*c := by
  let f (a : OffIndex s) (z : F.Outcome) :=
    |X.charge (row s) a x (old (F.spins z))|^(offOrder s) * (F.charge m z)^2
  have hi (a : OffIndex s) : Integrable (f a) F.measure :=
    F.integrable (fun v => |X.charge (row s) a x (old v)|^(offOrder s) * (markCharge X U m v)^2)
  have hsum : Integrable (fun z => ∑ a, f a z) F.measure := integrable_finsetSum _ (fun a _ => hi a)
  have hunit : (∫ z, (F.charge m z)^2 ∂F.measure) ≤ c := by
    have he := F.mark_power G m hm 1 2
    rw [show (∫ z, (F.charge m z)^2 ∂F.measure) = _ from by simpa only [div_one, sq_abs] using he]
    exact (hc.2 hfar).1
  simp only [add_mul, one_mul, Finset.sum_mul]
  change (∫ z, (F.charge m z)^2 + ∑ a, f a z ∂F.measure) ≤ _
  have hmI : Integrable (fun z => (F.charge m z)^2) F.measure :=
    F.integrable (fun v => (markCharge X U m v)^2)
  rw [integral_add hmI hsum, integral_finsetSum _ (fun a _ => hi a)]
  calc
    _ ≤ c + ∑ _a : OffIndex s, c :=
      add_le_add hunit (Finset.sum_le_sum fun a _ => F.far_pair G Ch hs m hm hfar c hc a)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, row_length]; ring

include F in
private theorem EnvelopeFrame.far_value {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) (hx : x ∈ X.region) (hij : i ≠ j)
    (hi : offSplit U i ∉ Icc (translatedMark 0 x) (X.offEnd s true x))
    (hj : offSplit U j ∉ Icc (translatedMark 0 x) (X.offEnd s true x))
    (c d : ℝ) (hc : OffCeiling X s x (offSplit U i) U.forkNodes c)
    (hd : OffCeiling X s x (offSplit U j) U.forkNodes d) :
    |X.offMoment s x i j ∅ U| ≤ Sides.price s.length (m+g+13) * (c+d) := by
  let K := Sides.price s.length (m+g+12)
  let V (z : F.Outcome) := 1+∑ a, |X.charge (row s) a x (old (F.spins z))|^(offOrder s)
  have hweight (z : F.Outcome) : |F.weight ∅ ∅ z| ≤ K * V z := by
    let y := fun a : OffIndex s => X.charge (row s) a x (old (F.spins z))
    have hb := polynomial_term_bound G Ch M s hs x hx ∅ ∅ (Finset.empty_subset _)
      (old (F.spins z)) (fun a => predictors X s x a z.1.1)
    have he : |F.weight ∅ ∅ z| ≤ K * ∏ a, max 1 |y a| := by
      simpa only [EnvelopeFrame.weight, Finset.notMem_empty, ite_false] using hb
    have hP : 1 ≤ ∏ a, max 1 |y a| := Finset.one_le_prod₀ (fun _ _ => le_max_left _ _)
    have hp := product_power (by rw [row_length]; omega) y
    have hw : (∏ a, max 1 |y a|)^4 ≤ V z := by simpa only [V, y, row_length, offOrder] using hp
    exact he.trans (mul_le_mul_of_nonneg_left ((le_self_pow₀ hP (by decide : (4:ℕ) ≠ 0)).trans hw)
      (Sides.price_pos _ _).le)
  have hpoint (z : F.Outcome) :
      |F.weight ∅ ∅ z * (F.charge i z * F.charge j z)| ≤
        K * (V z * (F.charge i z)^2 + V z * (F.charge j z)^2) := by
    rw [abs_mul]
    have h := mul_le_mul (hweight z) (young_abs (F.charge i z) (F.charge j z)) (abs_nonneg _)
      ((abs_nonneg _).trans (hweight z))
    exact h.trans_eq (by ring)
  have hI (a : ℕ) : Integrable (fun z => V z * (F.charge a z)^2) F.measure :=
    F.integrable (fun v => (1+∑ a, |X.charge (row s) a x (old v)|^(offOrder s)) * (markCharge X U a v)^2)
  rw [F.read hij]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul]
  refine abs_integral_le_integral_abs.trans ((integral_mono (F.integrable_term ∅ ∅ i j).abs
    (((hI i).add (hI j)).const_mul K) hpoint).trans ?_)
  change (∫ z, K * (V z * (F.charge i z)^2 + V z * (F.charge j z)^2) ∂F.measure) ≤ _
  rw [integral_const_mul, integral_add (hI i) (hI j)]
  have h1 := F.far_square G Ch hs i (by simp) hi c hc
  have h2 := F.far_square G Ch hs j (by simp) hj d hd
  have hK : Sides.Small s.length (m+g+13) (K*(((s.length+1:ℕ):ℝ)+1)) := by
    simpa only [show (m+g+12)+1 = m+g+13 by omega] using
      (Sides.Small.paid s.length (m+g+12)).mul (length_succ_small s.length)
  calc
    _ ≤ K * ((((s.length+1:ℕ):ℝ)+1)*c + (((s.length+1:ℕ):ℝ)+1)*d) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Sides.price_pos _ _).le
    _ = (K*(((s.length+1:ℕ):ℝ)+1)) * (c+d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK.2
      (add_nonneg ((sq_nonneg X.r).trans hc.1) ((sq_nonneg X.r).trans hd.1))

end Far

private theorem sum_subsets {s : History.Word} (g m : ℕ) (A : Finset (OffIndex s))
    (f : Finset (OffIndex s) → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ E ⊆ A, |f E| ≤ Sides.price s.length (subsetExponent g m) * b) :
    |∑ E ∈ A.powerset, (-1:ℝ)^E.card * f E| ≤ Sides.price s.length (subsetExponent g m+1) * b := by
  have hN := powerset_small s A
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _E ∈ A.powerset, Sides.price s.length (subsetExponent g m) * b :=
      Finset.sum_le_sum fun E hE => by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h E (Finset.mem_powerset.mp hE)
    _ = (Sides.price s.length (subsetExponent g m) * (A.powerset.card:ℝ))*b := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Sides.Small.paid _ _).mul hN).2 hb

private theorem envelope_route {P : Parameters} {X : Sample P} {g m : ℕ} (G : X.Geo g)
    (Ch : X.Charts) (M : X.Moments m) (s : History.Word) (hs : s.length < X.d) {i j : ℕ}
    (hij : i ≠ j) (B : OffPanel X s i j) (R : OffRoute s) (hR : R ∈ B.list) (e : Bool)
    (x : ℝ) (hx : x ∈ X.region) (σ : Times) (hal : B.aligned x σ) (ho : B.ordered R e x σ) :
    let U := R.tree.retimeClocks (B.atEnd e x σ)
    ∀ c d, OffCeiling X s x (offSplit U i) U.forkNodes c →
      OffCeiling X s x (offSplit U j) U.forkNodes d →
      |B.value R e x σ| ≤ Sides.price s.length (subsetExponent g m+1) * (c+d) := by
  intro U c d hc hd
  have hL : U.labels = (active ({i,j} : Labels)).val :=
    (CompactTree.retime_labels ..).trans (route_label_set B hR)
  have hN : U.labels.Nodup := hL ▸ Finset.nodup _
  have ha : (Sum.inl (offL s) : OffName s) ∈ U.labels := by rw [hL]; exact active_original _ _
  obtain ⟨Q, hQ, he, _, _⟩ := U.focus_of_nodup _ hN ha
  let F : EnvelopeFrame X s i j x U :=
    ⟨Q, hQ, he, ho.2, hL, fun a ha => physical_mark B hR ha _,
      fun a => physical_old G B hR e x hx σ hal ho a⟩
  let A := B.hits R
  change |X.offMoment s x i j A U| ≤ _
  have hsum : 0 ≤ c+d := add_nonneg ((sq_nonneg X.r).trans hc.1) ((sq_nonneg X.r).trans hd.1)
  by_cases hi : offSplit U i ∈ Icc (translatedMark 0 x) (X.offEnd s true x)
  · rw [F.read hij]
    exact sum_subsets g m A _ _ hsum fun E hE =>
      F.local_subset G Ch M hs hx A E hE i j (by simp) (by simp) hi c d hc.1 hd
  by_cases hj : offSplit U j ∈ Icc (translatedMark 0 x) (X.offEnd s true x)
  · rw [F.read hij]
    refine sum_subsets g m A _ _ hsum fun E hE => ?_
    simp_rw [mul_comm (F.charge i _)]
    rw [add_comm c d]
    exact F.local_subset G Ch M hs hx A E hE j i (by simp) (by simp) hj d c hd.1 hc
  have hA : A = ∅ := no_hits_of_far Ch hs B hR e hx hal hi hj
  rw [hA]
  refine (F.far_value G Ch M hs hx hij hi hj c d hc hd).trans (mul_le_mul_of_nonneg_right ?_ hsum)
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _
    (by unfold subsetExponent; omega : m+g+13 ≤ subsetExponent g m+1))

end

public theorem OffEnvelope : SKSharp.Low.OffEnvelopeStatement := by
  intro _ P g m
  refine ⟨subsetExponent g m+1, Filter.Eventually.of_forall fun b =>
    Filter.Eventually.of_forall fun n => ?_⟩
  intro X _ _ G Ch M s hs i j hij B R hR e x hx σ hal ho
  exact envelope_route G Ch M s hs hij B R hR e x hx σ hal ho

end SKSharp.Lower.Proofs
