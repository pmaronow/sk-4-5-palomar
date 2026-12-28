module
public import SX.Lower.Statements.Growth
public import UShortProductMoments
public import ShortThermalNamedLaw

namespace SKSharp.Lower.Proofs

open MeasureTheory QuantitativePaper SKSharp SKSharp.Low

private theorem momentBound_of_finite {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) {p : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∫ σ, |f σ| ^ p ∂μ ≤ B ^ p) :
    MomentBound μ p f B := by
  have := Fintype.ofFinite Ω
  refine ⟨?_, hB, h⟩
  refine memLp_top_of_bound (Integrable.of_finite (μ := μ) (f := f)).aestronglyMeasurable
    (∑ σ, |f σ|) (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun τ => |f τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)

private theorem abs_prod_integral_le {Ω I : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset I) (Y : I → Ω → ℝ) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ S, ∫ σ, |Y i σ| ^ (2 * S.card) ∂μ ≤ B ^ (2 * S.card)) :
    ∫ σ, |∏ i ∈ S, Y i σ| ∂μ ≤ B ^ S.card := by
  have hM : ∀ i ∈ S, MomentBound μ (2 * S.card) (Y i) B :=
    fun i hi => momentBound_of_finite μ (Y i) hB.le (h i hi)
  have hsq := UpperFlank.product_moment_bound μ (s := S) (X := Y) 2 hM
  have hl2 : B ^ (2 * S.card) = (B ^ S.card) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hl2] at hsq
  set l : ℝ := B ^ S.card with hl
  have hlpos : 0 < l := pow_pos hB _
  have hpt : ∀ σ, |∏ i ∈ S, Y i σ| ≤ (|∏ i ∈ S, Y i σ| ^ 2 + l ^ 2) / (2 * l) := by
    intro σ
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|∏ i ∈ S, Y i σ| - l)]
  have := Fintype.ofFinite Ω
  have hint : Integrable (fun σ => (|∏ i ∈ S, Y i σ| ^ 2 + l ^ 2) / (2 * l)) μ :=
    Integrable.of_finite
  have hi1 : Integrable (fun σ => |∏ i ∈ S, Y i σ| ^ 2) μ := Integrable.of_finite
  calc ∫ σ, |∏ i ∈ S, Y i σ| ∂μ
      ≤ ∫ σ, (|∏ i ∈ S, Y i σ| ^ 2 + l ^ 2) / (2 * l) ∂μ :=
        integral_mono Integrable.of_finite hint (fun σ => hpt σ)
    _ = (∫ σ, |∏ i ∈ S, Y i σ| ^ 2 ∂μ + l ^ 2) / (2 * l) := by
        rw [integral_div, integral_add hi1 (integrable_const _), integral_const]
        simp
    _ ≤ (l ^ 2 + l ^ 2) / (2 * l) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
    _ = l := by field_simp; ring

private theorem int_sub_const {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℝ) (c : ℝ) : ∫ σ, (F σ - c) ∂μ = (∫ σ, F σ ∂μ) - c := by
  have h1 : Integrable F μ := Integrable.of_finite
  rw [integral_sub h1 (integrable_const c), integral_const]
  simp

private theorem abs_sum_integral_le {Ω I : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Finset I) (c : I → ℝ) (Q : I → Ω → ℝ) (B : I → ℝ)
    (hB : ∀ a ∈ A, ∫ σ, |Q a σ| ∂μ ≤ B a) :
    |∫ σ, ∑ a ∈ A, c a * Q a σ ∂μ| ≤ ∑ a ∈ A, |c a| * B a := by
  have := Fintype.ofFinite Ω
  calc |∫ σ, ∑ a ∈ A, c a * Q a σ ∂μ|
      ≤ ∫ σ, |∑ a ∈ A, c a * Q a σ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ σ, ∑ a ∈ A, |c a| * |Q a σ| ∂μ := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro σ
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ = ∑ a ∈ A, |c a| * ∫ σ, |Q a σ| ∂μ := by
        rw [integral_finsetSum A (fun a _ => Integrable.of_finite)]
        exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    _ ≤ ∑ a ∈ A, |c a| * B a :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hB a ha) (abs_nonneg _)

private theorem jointExpect_repr (D : SKUpper.Trial) (ht : 0 < D.ρ) {O : Type}
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (Φ : Ω → (O → Configuration D.N)),
      ∀ G : (O → Configuration D.N) → ℝ, jointExpect D ht T G = ∫ σ, G (Φ σ) ∂μ :=
  ⟨SKSharp.Heat.CompactShape.Outcome (Configuration D.N) (SKSharp.Heat.CompactShape.shapeOf T).1,
    inferInstance, inferInstance,
    SKSharp.Heat.CompactShape.outcomeSingleton (S := Configuration D.N)
      (SKSharp.Heat.CompactShape.shapeOf T).1,
    SKSharp.Heat.CompactShape.spinLaw (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s
      (SKSharp.Heat.CompactShape.shapeOf T).1 (SKSharp.Heat.CompactShape.shapeOf T).2,
    SKSharp.Heat.CompactShape.spinLaw_probability _ _ _ _ _,
    fun σ => SKSharp.Heat.Sites.old
      (SKSharp.Heat.CompactShape.readName (SKSharp.Heat.CompactShape.shapeOf T).1 σ),
    fun _ => rfl⟩

private theorem jointExpect_sub_const {O : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (G : (O → Configuration D.N) → ℝ) (c : ℝ) :
    jointExpect D ht T (fun z => G z - c) = jointExpect D ht T G - c := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr D ht T
  rw [hr, hr]
  exact int_sub_const μ (fun σ => G (Φ σ)) c

private theorem jointExpect_abs_sum_le {O I : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (A : Finset I) (c : I → ℝ) (Q : I → (O → Configuration D.N) → ℝ) (B : I → ℝ)
    (hB : ∀ a ∈ A, jointExpect D ht T (fun z => |Q a z|) ≤ B a) :
    |jointExpect D ht T (fun z => ∑ a ∈ A, c a * Q a z)| ≤ ∑ a ∈ A, |c a| * B a := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr D ht T
  rw [hr]
  refine abs_sum_integral_le μ A c (fun a σ => Q a (Φ σ)) B fun a ha => ?_
  have := hB a ha
  rw [hr] at this
  exact this

private theorem jointExpect_abs_prod_le {O I : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (S : Finset I) (Y : I → (O → Configuration D.N) → ℝ) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ S, jointExpect D ht T (fun z => |Y i z| ^ (2 * S.card)) ≤ B ^ (2 * S.card)) :
    jointExpect D ht T (fun z => |∏ i ∈ S, Y i z|) ≤ B ^ S.card := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr D ht T
  rw [hr]
  simp only [hr] at h
  exact abs_prod_integral_le μ S (fun i σ => Y i (Φ σ)) hB h

private theorem card_suffix (m : ℕ) (a : Fin m) :
    (Finset.univ.filter fun i : Fin m => a.val ≤ i.val).card = m - a.val := by
  have h : (Finset.univ.filter fun i : Fin m => a.val ≤ i.val) = Finset.Ici a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    exact Fin.le_def.symm
  rw [h, Fin.card_Ici]

private theorem prod_step {m : ℕ} (G : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    ∏ i : Fin (m + 1), (if a.val ≤ i.val then G i else 1) =
      (∏ i : Fin m, if a.val ≤ i.val then G (Fin.castSucc i) else 1) * G (Fin.last m) := by
  have ha : a.val ≤ m := Nat.lt_succ_iff.mp a.isLt
  rw [Fin.prod_univ_castSucc]
  simp [ha]

private theorem prod_last_eq_one {m : ℕ} (G : Fin m → ℝ) :
    ∏ i : Fin m, (if m ≤ i.val then G i else 1) = 1 :=
  Finset.prod_eq_one fun i _ => by
    have h : ¬ (m ≤ i.val) := not_le.mpr i.isLt
    simp [h]

private noncomputable def mB (g k : ℕ) : ℝ := (2:ℝ) ^ g * ((2 * k : ℕ) : ℝ) ^ 7

private theorem mB_pos (g k : ℕ) (hk : 1 ≤ k) : 0 < mB g k := by
  unfold mB
  have : (0:ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  positivity

private theorem one_le_mB (g n : ℕ) (hn : 1 ≤ n) : 1 ≤ mB g n := by
  unfold mB
  have h2 : (1:ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have h3 : (1:ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 7 := one_le_pow₀ h2
  have h4 : (1:ℝ) ≤ (2:ℝ) ^ g := one_le_pow₀ (by norm_num)
  nlinarith

section Algebra

variable {P : Parameters} (X : Sample P)

private theorem growthFactor_prev (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (i : Fin u.length) (z : JointName (e :: u).length → Configuration N) :
    X.growthFactor N u i x (Sample.prev z) = X.growthFactor N (e :: u) (Fin.castSucc i) x z := by
  simp only [Sample.growthFactor, Sample.prev, Sample.widths, Sample.past, Sample.offsets,
    Fin.snoc_castSucc]
  rfl

private theorem growthFactor_last (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (z : JointName (e :: u).length → Configuration N) :
    X.growthFactor N (e :: u) (Fin.last u.length) x z =
      (overlap N (z (some (Fin.last u.length), false)) (z (some (Fin.last u.length), true)) -
        SKUpper.expectedSelfOverlap X.D (X.mark u e x)) / X.width u := by
  simp only [Sample.growthFactor, Sample.past, Sample.widths, Sample.offsets, Sample.mark,
    Fin.snoc_last]

private theorem atSize_cons (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (z : JointName (e :: u).length → Configuration N) :
    X.atSize N (e :: u) x z = X.atSize N u x (Sample.prev z) *
        X.growthFactor N (e :: u) (Fin.last u.length) x z -
      X.average u e x (X.extend u e x (X.test u x)) := by
  rw [growthFactor_last]
  rfl

private theorem extend_rep (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (c : Fin (u.length + 1) → ℝ)
    (hu : ∀ z : JointName u.length → Configuration N, X.atSize N u x z =
      ∑ a, c a * ∏ i : Fin u.length, if a.val ≤ i.val then X.growthFactor N u i x z else 1)
    (z : JointName (e :: u).length → Configuration N) :
    X.atSize N u x (Sample.prev z) * X.growthFactor N (e :: u) (Fin.last u.length) x z =
      ∑ a : Fin (u.length + 1), c a * ∏ i : Fin (u.length + 1),
        if a.val ≤ i.val then X.growthFactor N (e :: u) i x z else 1 := by
  rw [hu (Sample.prev z), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [growthFactor_prev]
  rw [prod_step (fun i => X.growthFactor N (e :: u) i x z) a]
  ring

private theorem rep_cons (N : ℕ) (e : Bool) (u : History.Word) (x : ℝ)
    (c : Fin (u.length + 1) → ℝ) (avg : ℝ)
    (hu : ∀ z : JointName u.length → Configuration N, X.atSize N u x z =
      ∑ a, c a * ∏ i : Fin u.length, if a.val ≤ i.val then X.growthFactor N u i x z else 1)
    (havg : X.average u e x (X.extend u e x (X.test u x)) = avg)
    (z : JointName (e :: u).length → Configuration N) :
    X.atSize N (e :: u) x z = ∑ a : Fin (u.length + 1 + 1),
      (Fin.snoc (α := fun _ => ℝ) c (-avg) a) * ∏ i : Fin (u.length + 1),
        if a.val ≤ i.val then X.growthFactor N (e :: u) i x z else 1 := by
  rw [atSize_cons, ← havg, Fin.sum_univ_castSucc]
  have hlast : ∏ i : Fin (u.length + 1),
      (if (Fin.last (u.length + 1)).val ≤ i.val then X.growthFactor N (e :: u) i x z else 1) = 1 := by
    rw [Fin.val_last]
    exact prod_last_eq_one (fun i : Fin (u.length + 1) => X.growthFactor N (e :: u) i x z)
  rw [hlast, extend_rep X N e u x c hu z]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
  ring

end Algebra

private theorem mB_mono_card (g k c : ℕ) (hc : c ≤ k) :
    (2:ℝ) ^ g * ((2 * c : ℕ) : ℝ) ^ 7 ≤ mB g k := by
  unfold mB
  have h : ((2 * c : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * c ≤ 2 * k)
  have h0 : (0:ℝ) ≤ ((2 * c : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 7) (by positivity)

private theorem two_mB_le (g n : ℕ) (hn : 1 ≤ n) : 2 * mB g n ≤ (2:ℝ) ^ ((g + 15) * n) := by
  unfold mB
  have hn2 : (n:ℝ) ≤ (2:ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h1 : ((2 * n : ℕ) : ℝ) ≤ (2:ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    linarith
  have h2 : ((2 * n : ℕ) : ℝ) ^ 7 ≤ ((2:ℝ) ^ (n + 1)) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 7
  have hexp : g + 8 + 7 * n ≤ (g + 15) * n := by nlinarith
  calc 2 * ((2:ℝ) ^ g * ((2 * n : ℕ) : ℝ) ^ 7)
      = (2:ℝ) ^ (g + 1) * ((2 * n : ℕ) : ℝ) ^ 7 := by ring
    _ ≤ (2:ℝ) ^ (g + 1) * ((2:ℝ) ^ (n + 1)) ^ 7 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2:ℝ) ^ (g + 8 + 7 * n) := by
        rw [← pow_mul, ← pow_add]
        ring_nf
    _ ≤ (2:ℝ) ^ ((g + 15) * n) := pow_le_pow_right₀ (by norm_num) hexp

section Induction

variable {P : Parameters}

private theorem rep_induction (X : Sample P) (g : ℕ) (hC : X.Charts) (hF : X.GrowthFrames g)
    (k : ℕ) (hk : k ≤ X.d) (x : ℝ) (hx : x ∈ X.region) (u : History.Word) (hu : u.length ≤ k) :
    X.atSize X.D.N u x = X.test u x ∧
      ∃ c : Fin (u.length + 1) → ℝ,
        (∀ N z, X.atSize N u x z = ∑ a, c a * ∏ i : Fin u.length,
          if a.val ≤ i.val then X.growthFactor N u i x z else 1) ∧
        ∑ a, |c a| * mB g k ^ (u.length - a.val) ≤ (2 * mB g k) ^ u.length := by
  induction u with
  | nil =>
    refine ⟨rfl, fun _ => 1, fun N z => ?_, ?_⟩
    · simp [Sample.atSize]
    · simp
  | cons e u ih =>
    have hk1 : u.length + 1 ≤ k := by simpa using hu
    have hlenD : (e :: u).length ≤ X.d := le_trans hu hk
    have hdepth : SKSharp.Low.depth (e :: u) ≤ X.d := by
      unfold SKSharp.Low.depth
      simp only [List.length_cons]
      omega
    obtain ⟨ih1, c, ih2, ih3⟩ := ih (by omega)

    have hY : X.Y (e :: u) false x = 0 := by
      rw [Sample.Charts.constant hC (e :: u) hdepth false x hx]
      simp
    have havg : X.average u e x (X.extend u e x (X.test u x)) =
        jointExpect X.D X.ht.1 (jointTree (X.times (e :: u) false x))
          (X.extend u e x (X.test u x)) := by
      have h := hY
      simp only [Sample.Y] at h
      have htest : X.test (e :: u) x = fun w =>
          X.extend u e x (X.test u x) w - X.average u e x (X.extend u e x (X.test u x)) := rfl
      rw [htest, jointExpect_sub_const] at h
      linarith
    have hext : ∀ z, X.extend u e x (X.test u x) z =
        X.atSize X.D.N u x (Sample.prev z) * X.growthFactor X.D.N (e :: u) (Fin.last u.length) x z := by
      intro z
      rw [growthFactor_last, ih1]
      rfl
    have hF_eq : X.extend u e x (X.test u x) = fun z =>
        ∑ a : Fin (u.length + 1), c a * ∏ i : Fin (u.length + 1),
          if a.val ≤ i.val then X.growthFactor X.D.N (e :: u) i x z else 1 := by
      funext z
      rw [hext z]
      exact extend_rep X X.D.N e u x c (ih2 X.D.N) z

    have hbound_avg : |X.average u e x (X.extend u e x (X.test u x))| ≤
        ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length + 1 - a.val) := by
      rw [havg, hF_eq]
      refine jointExpect_abs_sum_le X.D X.ht.1 _ Finset.univ c
        (fun a z => ∏ i : Fin (u.length + 1),
          if a.val ≤ i.val then X.growthFactor X.D.N (e :: u) i x z else 1)
        (fun a => mB g k ^ (u.length + 1 - a.val)) ?_
      intro a _
      have hQ : (fun z => |∏ i : Fin (u.length + 1),
          if a.val ≤ i.val then X.growthFactor X.D.N (e :: u) i x z else 1|) =
          fun z => |∏ i ∈ Finset.univ.filter (fun i : Fin (u.length + 1) => a.val ≤ i.val),
            X.growthFactor X.D.N (e :: u) i x z| := by
        funext z
        rw [Finset.prod_filter]
      rw [hQ]
      have key := jointExpect_abs_prod_le X.D X.ht.1
        (jointTree (X.times (e :: u) false x))
        (Finset.univ.filter (fun i : Fin (u.length + 1) => a.val ≤ i.val))
        (fun i z => X.growthFactor X.D.N (e :: u) i x z) (mB_pos g k (by omega)) ?_
      · rw [card_suffix] at key
        exact key
      · intro i hi
        have hcard : (Finset.univ.filter (fun i : Fin (u.length + 1) => a.val ≤ i.val)).card ≤ k :=
          (Finset.card_filter_le _ _).trans (by simp; omega)
        have h := (hF (e :: u) hlenD false).2 x hx i
          (2 * (Finset.univ.filter (fun i : Fin (u.length + 1) => a.val ≤ i.val)).card)
          (by have := Finset.card_pos.mpr ⟨i, hi⟩; omega)
        refine h.trans ?_
        exact pow_le_pow_left₀ (by positivity) (mB_mono_card g k _ hcard) _
    refine ⟨?_, Fin.snoc (α := fun _ => ℝ) c (-(X.average u e x (X.extend u e x (X.test u x)))), ?_, ?_⟩
    · funext w
      rw [atSize_cons, ih1, growthFactor_last]
      rfl
    · intro N z
      exact rep_cons X N e u x c _ (ih2 N) rfl z
    · show ∑ a : Fin (u.length + 1 + 1),
          |Fin.snoc (α := fun _ => ℝ) c
            (-(X.average u e x (X.extend u e x (X.test u x)))) a| * mB g k ^ (u.length + 1 - a.val)
          ≤ (2 * mB g k) ^ (u.length + 1)
      have hsnoc : ∑ a : Fin (u.length + 1 + 1),
          |Fin.snoc (α := fun _ => ℝ) c
            (-(X.average u e x (X.extend u e x (X.test u x)))) a| * mB g k ^ (u.length + 1 - a.val) =
          ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length + 1 - a.val) +
            |X.average u e x (X.extend u e x (X.test u x))| := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
      have hS : ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length + 1 - a.val) =
          mB g k * ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length - a.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hexp : u.length + 1 - a.val = (u.length - a.val) + 1 := by
          have := a.isLt
          omega
        rw [hexp, pow_succ]
        ring
      rw [hsnoc, hS]
      have hpos : 0 ≤ mB g k := (mB_pos g k (by omega)).le
      have hmul := mul_le_mul_of_nonneg_left ih3 hpos
      have havg_le : |X.average u e x (X.extend u e x (X.test u x))| ≤
          mB g k * ∑ a : Fin (u.length + 1), |c a| * mB g k ^ (u.length - a.val) := hS ▸ hbound_avg
      have e2 : (2 * mB g k) ^ (u.length + 1) =
          2 * (mB g k * (2 * mB g k) ^ u.length) := by ring
      rw [e2]
      linarith

end Induction

public theorem GrowthPolynomial : SKSharp.Low.GrowthPolynomialStatement := by
  intro g
  refine ⟨g + 15, fun P X hC hF => ?_⟩
  intro s hs x hx
  obtain ⟨hat, c, hrep, hW⟩ := rep_induction X g hC hF s.length hs x hx s le_rfl
  refine ⟨hat, c, ?_, fun N z => hrep N z⟩
  have hsum : ∑ a, |c a| ≤ ∑ a, |c a| * mB g s.length ^ (s.length - a.val) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : 1 ≤ mB g s.length ^ (s.length - a.val) := by
      rcases Nat.eq_zero_or_pos s.length with h0 | hpos
      · have : s.length - a.val = 0 := by
          have := a.isLt
          omega
        rw [this, pow_zero]
      · exact one_le_pow₀ (one_le_mB g s.length hpos)
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  show ∑ a, |c a| ≤ (2:ℝ) ^ ((g + 15) * (SKSharp.Low.depth s + 1) ^ 2)
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · have hW0 : (2 * mB g s.length) ^ s.length ≤ 1 := by
      simp [h0]
    have hp1 : (1:ℝ) ≤ (2:ℝ) ^ ((g + 15) * (SKSharp.Low.depth s + 1) ^ 2) :=
      one_le_pow₀ (by norm_num)
    exact hsum.trans (hW.trans (hW0.trans hp1))
  · have hdep : SKSharp.Low.depth s + 1 = s.length := by
      unfold SKSharp.Low.depth
      omega
    rw [hdep]
    have h2 := two_mB_le g s.length hpos
    have hmB := mB_pos g s.length hpos
    calc ∑ a, |c a| ≤ ∑ a, |c a| * mB g s.length ^ (s.length - a.val) := hsum
      _ ≤ (2 * mB g s.length) ^ s.length := hW
      _ ≤ ((2:ℝ) ^ ((g + 15) * s.length)) ^ s.length :=
          pow_le_pow_left₀ (by linarith) h2 _
      _ = (2:ℝ) ^ ((g + 15) * s.length ^ 2) := by
          rw [← pow_mul]
          congr 1
          ring

end SKSharp.Lower.Proofs
