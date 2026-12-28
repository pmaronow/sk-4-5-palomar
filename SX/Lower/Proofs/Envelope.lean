module
public import SX.Lower.Statements.Start
public import EnergyThermalHistoryProduct

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp.Low SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.CompactShape
noncomputable section

set_option maxHeartbeats 900000

private def envelopeFactor {P : Parameters} (X : Sample P) (N : ℕ)
    (s : History.Word) (i : Fin s.length) (x : ℝ)
    (z : JointName s.length → Configuration N) : ℝ :=
  (overlap N (z (some i, false)) (z (some i, true)) -
    expectedSelfOverlap X.D (X.past s x i)) / X.widths s i

private theorem envelopeFactor_prev {P : Parameters} (X : Sample P) (N : ℕ)
    (e : Bool) (u : History.Word) (x : ℝ) (i : Fin u.length)
    (z : JointName (e :: u).length → Configuration N) :
    envelopeFactor X N u i x (Sample.prev z) =
      envelopeFactor X N (e :: u) (Fin.castSucc i) x z := by
  simp only [envelopeFactor, Sample.prev, Sample.widths, Sample.past, Sample.offsets,
    Fin.snoc_castSucc]
  rfl

private theorem envelopeFactor_last {P : Parameters} (X : Sample P) (N : ℕ)
    (e : Bool) (u : History.Word) (x : ℝ)
    (z : JointName (e :: u).length → Configuration N) :
    envelopeFactor X N (e :: u) (Fin.last u.length) x z =
      (overlap N (z (some (Fin.last u.length), false))
        (z (some (Fin.last u.length), true)) -
        expectedSelfOverlap X.D (X.mark u e x)) / X.width u := by
  simp only [envelopeFactor, Sample.past, Sample.widths, Sample.offsets, Sample.mark,
    Fin.snoc_last, Sample.width]

private theorem envelopeAtSize_cons {P : Parameters} (X : Sample P) (N : ℕ)
    (e : Bool) (u : History.Word) (x : ℝ)
    (z : JointName (e :: u).length → Configuration N) :
    X.atSize N (e :: u) x z =
      X.atSize N u x (Sample.prev z) *
        envelopeFactor X N (e :: u) (Fin.last u.length) x z -
        X.average u e x (X.extend u e x (X.test u x)) := by
  rw [Sample.atSize, envelopeFactor_last]

private theorem envelopeAtSize_eq_test {P : Parameters} (X : Sample P)
    (s : History.Word) (x : ℝ) : X.atSize X.D.N s x = X.test s x := by
  induction s with
  | nil => rfl
  | cons e u ih =>
    funext z
    simp only [Sample.atSize, Sample.test, Sample.extend, ih]

private theorem envelopeProd_step {m : ℕ} (G : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    (∏ i : Fin (m + 1), if a.val ≤ i.val then G i else 1) =
      (∏ i : Fin m, if a.val ≤ i.val then G (Fin.castSucc i) else 1) * G (Fin.last m) := by
  have ha : a.val ≤ m := Nat.lt_succ_iff.mp a.isLt
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_last]
  simp [ha]

private theorem envelopeProd_last_eq_one {m : ℕ} (G : Fin m → ℝ) :
    (∏ i : Fin m, if m ≤ i.val then G i else 1) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  have h : ¬ m ≤ i.val := by omega
  simp [h]

private theorem envelopeExtend_rep {P : Parameters} (X : Sample P) (N : ℕ)
    (e : Bool) (u : History.Word) (x : ℝ) (c : Fin (u.length + 1) → ℝ)
    (hu : ∀ z : JointName u.length → Configuration N,
      X.atSize N u x z =
        ∑ a, c a * ∏ i : Fin u.length,
          if a.val ≤ i.val then envelopeFactor X N u i x z else 1)
    (z : JointName (e :: u).length → Configuration N) :
    X.atSize N u x (Sample.prev z) *
        envelopeFactor X N (e :: u) (Fin.last u.length) x z =
      ∑ a : Fin (u.length + 1), c a *
        ∏ i : Fin (u.length + 1),
          if a.val ≤ i.val then envelopeFactor X N (e :: u) i x z else 1 := by
  rw [hu (Sample.prev z), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [envelopeFactor_prev]
  rw [envelopeProd_step (fun i => envelopeFactor X N (e :: u) i x z) a]
  ring

private theorem envelopeRep_cons {P : Parameters} (X : Sample P) (N : ℕ)
    (e : Bool) (u : History.Word) (x : ℝ) (c : Fin (u.length + 1) → ℝ) (av : ℝ)
    (hu : ∀ z : JointName u.length → Configuration N,
      X.atSize N u x z =
        ∑ a, c a * ∏ i : Fin u.length,
          if a.val ≤ i.val then envelopeFactor X N u i x z else 1)
    (hav : X.average u e x (X.extend u e x (X.test u x)) = av)
    (z : JointName (e :: u).length → Configuration N) :
    X.atSize N (e :: u) x z =
      ∑ a : Fin (u.length + 1 + 1),
        (Fin.snoc (α := fun _ => ℝ) c (-av) a) *
          ∏ i : Fin (u.length + 1),
            if a.val ≤ i.val then envelopeFactor X N (e :: u) i x z else 1 := by
  rw [envelopeAtSize_cons, ← hav, Fin.sum_univ_castSucc]
  have hlast : ∏ i : Fin (u.length + 1),
      (if (Fin.last (u.length + 1)).val ≤ i.val then
        envelopeFactor X N (e :: u) i x z else 1) = 1 := by
    rw [Fin.val_last]
    exact envelopeProd_last_eq_one _
  rw [hlast, envelopeExtend_rep X N e u x c hu z]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
  ring

private theorem envelopeJointExpect_repr (D : Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω)
      (_ : MeasurableSingletonClass Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Φ : Ω → (O → Configuration D.N)),
      ∀ G : (O → Configuration D.N) → ℝ,
        jointExpect D ht T G = ∫ σ, G (Φ σ) ∂μ := by
  exact ⟨Outcome (Configuration D.N) (shapeOf T).1, inferInstance, inferInstance,
    outcomeSingleton (S := Configuration D.N) (shapeOf T).1,
    SKSharp.Heat.CompactShape.spinLaw (SKSharp.Thermal.trialCompleted D ht)
      D.profile.val D.s (shapeOf T).1 (shapeOf T).2,
    SKSharp.Heat.CompactShape.spinLaw_probability _ _ _ _ _,
    fun σ => SKSharp.Heat.Sites.old
      (SKSharp.Heat.CompactShape.readName (shapeOf T).1 σ), fun _ => rfl⟩

private theorem envelopeJointExpect_sub_const (D : Trial) (ht : 0 < D.ρ)
    {O : Type} (T : CompactTree (Name O))
    (F : (O → Configuration D.N) → ℝ) (c : ℝ) :
    jointExpect D ht T (fun z => F z - c) = jointExpect D ht T F - c := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hrepr⟩ := envelopeJointExpect_repr D ht T
  rw [hrepr (fun z => F z - c), hrepr F]
  have hI : Integrable (fun σ => F (Φ σ)) μ := Integrable.of_finite
  rw [integral_sub hI (integrable_const c), integral_const]
  simp

private theorem envelopeJointExpect_sq_nonneg (D : Trial) (ht : 0 < D.ρ)
    {O : Type} (T : CompactTree (Name O)) (F : (O → Configuration D.N) → ℝ) :
    0 ≤ jointExpect D ht T (fun z => F z ^ 2) := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hrepr⟩ := envelopeJointExpect_repr D ht T
  rw [hrepr]
  exact integral_nonneg fun σ => sq_nonneg (F (Φ σ))

private theorem envelopeJointExpect_abs_mul_le (D : Trial) (ht : 0 < D.ρ)
    {O : Type} (T : CompactTree (Name O))
    (F G : (O → Configuration D.N) → ℝ) :
    |jointExpect D ht T (fun z => F z * G z)| ≤
      Real.sqrt (jointExpect D ht T (fun z => F z ^ 2)) *
        Real.sqrt (jointExpect D ht T (fun z => G z ^ 2)) := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hrepr⟩ := envelopeJointExpect_repr D ht T
  have hCS := SKSharp.Energy.integral_abs_le_sqrt_mul
    (A := fun σ => (F (Φ σ)) ^ 2) (B := fun σ => (G (Φ σ)) ^ 2)
    (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ))
    (.of_forall fun σ => sq_nonneg (F (Φ σ)))
    (.of_forall fun σ => sq_nonneg (G (Φ σ)))
    (.of_forall fun σ => by
      rw [abs_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs])
  have hF : (∫ σ, (F (Φ σ)) ^ 2 ∂μ) =
      jointExpect D ht T (fun z => F z ^ 2) :=
    (hrepr (fun z => F z ^ 2)).symm
  have hG : (∫ σ, (G (Φ σ)) ^ 2 ∂μ) =
      jointExpect D ht T (fun z => G z ^ 2) :=
    (hrepr (fun z => G z ^ 2)).symm
  calc |jointExpect D ht T (fun z => F z * G z)|
      = |∫ σ, F (Φ σ) * G (Φ σ) ∂μ| := by rw [hrepr]
    _ ≤ ∫ σ, |F (Φ σ) * G (Φ σ)| ∂μ := abs_integral_le_integral_abs
    _ ≤ Real.sqrt (∫ σ, (F (Φ σ)) ^ 2 ∂μ) *
        Real.sqrt (∫ σ, (G (Φ σ)) ^ 2 ∂μ) := hCS
    _ = Real.sqrt (jointExpect D ht T (fun z => F z ^ 2)) *
        Real.sqrt (jointExpect D ht T (fun z => G z ^ 2)) := by rw [hF, hG]

private lemma envelope_price_mono_depth (d e C : ℕ) (h : d ≤ e) :
    Sides.price d C ≤ Sides.price e C := by
  unfold Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

private lemma envelope_price_mono_coeff (d C E : ℕ) (h : C ≤ E) :
    Sides.price d C ≤ Sides.price d E := by
  unfold Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_right ((d + 1) ^ 2) h

private lemma envelope_price_absorb (d C : ℕ) :
    (2 : ℝ) ^ C ≤ Sides.price d C := by
  unfold Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.le_mul_of_pos_right C (Nat.succ_pos _)

private theorem envelopeAverage_bound {P : Parameters} (X : Sample P)
    (Cg Ch : ℕ) (hgeo : X.Geo Cg) (hcharts : X.Charts)
    (hRestrict : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
      let T := jointTree (X.times s e x)
      (∀ i (k : ℕ), jointExpect X.D X.ht.1 T (fun w => |X.charge s i x w|^k) =
        Path.replicaMoment X.D (X.past s x i) (X.widths s i) k) ∧
      ∀ a t : History.Word, ∀ h : s = a ++ t, ∀ k : ℕ,
        jointExpect X.D X.ht.1 T (fun w =>
          |X.test t x (fun o => w (o.1.map
            (Fin.castLE (by rw [h, List.length_append]; omega : t.length ≤ s.length)), o.2))|^k) =
          jointExpect X.D X.ht.1 (jointTree (X.times t false x))
            (fun w => |X.test t x w|^k))
    (hHolder : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
      ∀ k : ℕ, 1 ≤ k → k ≤ 64 →
        jointExpect X.D X.ht.1 (jointTree (X.times s e x))
          (fun w => |X.test s x w|^k) ≤ Sides.price (depth s) Ch)
    (e : Bool) (u : History.Word) (hu : u.length ≤ X.d) (x : ℝ) (hx : x ∈ X.region) :
    |X.average u e x (X.extend u e x (X.test u x))| ≤
      Sides.price u.length (Ch + 2 * Cg + 14) := by
  let s := e :: u
  have hs : depth s ≤ X.d := by simpa [s, depth] using hu
  have hdu : depth u ≤ X.d := by unfold depth; omega
  let T := jointTree (X.times s false x)
  have htestRestr : jointExpect X.D X.ht.1 T
      (fun w => (X.test u x (Sample.prev w)) ^ 2) =
      jointExpect X.D X.ht.1 (jointTree (X.times u false x))
        (fun w => |X.test u x w| ^ 2) := by
    have hcat : s = [e] ++ u := by simp [s]
    have h := (hRestrict s hs false x hx).2 [e] u hcat 2
    have hmap : ∀ w : JointName s.length → Configuration X.D.N,
        (fun o : JointName u.length =>
          w (o.1.map (Fin.castLE
            (by rw [hcat, List.length_append]; omega : u.length ≤ s.length)), o.2)) =
        Sample.prev w := by
      intro w
      funext o
      rcases o with ⟨i, b⟩
      cases i with
      | none => rfl
      | some i =>
        apply congrArg (fun j => w (some j, b))
        apply Fin.ext
        rfl
    have h' : jointExpect X.D X.ht.1 T
        (fun w => (X.test u x (Sample.prev w)) ^ 2) =
        jointExpect X.D X.ht.1 (jointTree (X.times u false x))
          (fun w => |X.test u x w| ^ 2) := by
      have hp : (fun w : JointName s.length → Configuration X.D.N =>
          X.test u x (Sample.prev w) ^ 2) = fun w =>
          X.test u x (fun o => w (o.1.map (Fin.castLE
            (by rw [hcat, List.length_append]; omega : u.length ≤ s.length)), o.2)) ^ 2 := by
        funext w
        rw [hmap]
      rw [hp]
      simpa [s, abs_sq] using h
    exact h'
  have hTestMoment : jointExpect X.D X.ht.1 T
      (fun w => (X.test u x (Sample.prev w)) ^ 2) ≤ Sides.price (depth u) Ch := by
    calc jointExpect X.D X.ht.1 T
          (fun w => (X.test u x (Sample.prev w)) ^ 2)
        = jointExpect X.D X.ht.1 (jointTree (X.times u false x))
            (fun w => |X.test u x w| ^ 2) := htestRestr
      _ ≤ Sides.price (depth u) Ch := hHolder u hdu false x hx 2 (by norm_num) (by norm_num)
  have hstage : Sides.Stage X.r u.length (X.offset u e) (X.width u) := by
    simpa [s, depth, Sample.offsets, Sample.widths, Sample.offset, Sample.width]
      using (hcharts.stages s hs).1 (Fin.last u.length)
  have hPairMomentPath := hgeo.localMoment u.length hu (X.offset u e) (X.width u)
    hstage x hx 2 (by norm_num)
  have hPairMoment : jointExpect X.D X.ht.1 T
      (fun w => envelopeFactor X X.D.N s (Fin.last u.length) x w ^ 2) ≤
      (2 : ℝ) ^ (2 * Cg + 14) := by
    have hcharge := (hRestrict s hs false x hx).1 (Fin.last u.length) 2
    have heq : jointExpect X.D X.ht.1 T
        (fun w => envelopeFactor X X.D.N s (Fin.last u.length) x w ^ 2) =
        Path.replicaMoment X.D (SKSharp.LowerFork.translatedMark (X.offset u e) x)
          (X.width u) 2 := by
      simpa [s, envelopeFactor, Sample.charge, Sample.past, Sample.offsets,
        Sample.widths, Sample.offset, Sample.width, abs_sq] using hcharge
    have hpow : ((2 : ℝ) ^ Cg * (2 : ℝ) ^ 7) ^ 2 =
        (2 : ℝ) ^ (2 * Cg + 14) := by
      calc ((2 : ℝ) ^ Cg * (2 : ℝ) ^ 7) ^ 2
          = ((2 : ℝ) ^ (Cg + 7)) ^ 2 := by rw [← pow_add]
        _ = (2 : ℝ) ^ ((Cg + 7) * 2) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (2 * Cg + 14) := by congr 1; omega
    rw [heq]
    exact hPairMomentPath.trans_eq hpow
  have htestle : Sides.price (depth u) Ch ≤ Sides.price u.length (Ch + 2 * Cg + 14) := by
    exact (envelope_price_mono_depth (depth u) u.length Ch (by unfold depth; omega)).trans
      (envelope_price_mono_coeff u.length Ch (Ch + 2 * Cg + 14) (by omega))
  have hpairle : (2 : ℝ) ^ (2 * Cg + 14) ≤ Sides.price u.length (Ch + 2 * Cg + 14) := by
    exact (envelope_price_absorb u.length (2 * Cg + 14)).trans
      (envelope_price_mono_coeff u.length (2 * Cg + 14) (Ch + 2 * Cg + 14) (by omega))
  have hA0 := envelopeJointExpect_sq_nonneg X.D X.ht.1 T
    (fun w => X.test u x (Sample.prev w))
  have hB0 := envelopeJointExpect_sq_nonneg X.D X.ht.1 T
    (fun w => envelopeFactor X X.D.N s (Fin.last u.length) x w)
  have havgEq : X.average u e x (X.extend u e x (X.test u x)) =
      jointExpect X.D X.ht.1 T (X.extend u e x (X.test u x)) := by
    have hzero : jointExpect X.D X.ht.1 T (X.test s x) = 0 := by
      have hy := hcharts.constant s hs false x hx
      simpa [Sample.Y, s] using hy
    have htest : X.test s x = fun w =>
        X.extend u e x (X.test u x) w - X.average u e x (X.extend u e x (X.test u x)) := rfl
    rw [htest, envelopeJointExpect_sub_const] at hzero
    linarith
  have hext : X.extend u e x (X.test u x) = fun w =>
      X.test u x (Sample.prev w) *
        envelopeFactor X X.D.N s (Fin.last u.length) x w := by
    funext w
    simp only [Sample.extend, s]
    rw [envelopeFactor_last]
  have hCS := envelopeJointExpect_abs_mul_le X.D X.ht.1 T
    (fun w => X.test u x (Sample.prev w))
    (fun w => envelopeFactor X X.D.N s (Fin.last u.length) x w)
  have hCS' : |X.average u e x (X.extend u e x (X.test u x))| ≤
      Real.sqrt (jointExpect X.D X.ht.1 T
          (fun w => (X.test u x (Sample.prev w)) ^ 2)) *
        Real.sqrt (jointExpect X.D X.ht.1 T
          (fun w => (envelopeFactor X X.D.N s (Fin.last u.length) x w) ^ 2)) := by
    rw [havgEq, hext]
    exact hCS
  have hrootA : Real.sqrt (jointExpect X.D X.ht.1 T
      (fun w => (X.test u x (Sample.prev w)) ^ 2)) ≤
      Real.sqrt (Sides.price u.length (Ch + 2 * Cg + 14)) :=
    Real.sqrt_le_sqrt (hTestMoment.trans htestle)
  have hrootB : Real.sqrt (jointExpect X.D X.ht.1 T
      (fun w => (envelopeFactor X X.D.N s (Fin.last u.length) x w) ^ 2)) ≤
      Real.sqrt (Sides.price u.length (Ch + 2 * Cg + 14)) :=
    Real.sqrt_le_sqrt (hPairMoment.trans hpairle)
  have hprice0 : 0 ≤ Sides.price u.length (Ch + 2 * Cg + 14) :=
    (Sides.price_pos _ _).le
  calc |X.average u e x (X.extend u e x (X.test u x))|
      ≤ Real.sqrt (jointExpect X.D X.ht.1 T
          (fun w => (X.test u x (Sample.prev w)) ^ 2)) *
        Real.sqrt (jointExpect X.D X.ht.1 T
          (fun w => (envelopeFactor X X.D.N s (Fin.last u.length) x w) ^ 2)) := hCS'
    _ ≤ Real.sqrt (Sides.price u.length (Ch + 2 * Cg + 14)) *
        Real.sqrt (Sides.price u.length (Ch + 2 * Cg + 14)) :=
        mul_le_mul hrootA hrootB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Sides.price u.length (Ch + 2 * Cg + 14) := by
        exact Real.mul_self_sqrt hprice0

private theorem envelopeRep_induction {P : Parameters} (X : Sample P)
    (Cg Ch : ℕ) (hgeo : X.Geo Cg) (hcharts : X.Charts)
    (hRestrict : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
      let T := jointTree (X.times s e x)
      (∀ i (k : ℕ), jointExpect X.D X.ht.1 T (fun w => |X.charge s i x w|^k) =
        Path.replicaMoment X.D (X.past s x i) (X.widths s i) k) ∧
      ∀ a t : History.Word, ∀ h : s = a ++ t, ∀ k : ℕ,
        jointExpect X.D X.ht.1 T (fun w =>
          |X.test t x (fun o => w (o.1.map
            (Fin.castLE (by rw [h, List.length_append]; omega : t.length ≤ s.length)), o.2))|^k) =
          jointExpect X.D X.ht.1 (jointTree (X.times t false x))
            (fun w => |X.test t x w|^k))
    (hHolder : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
      ∀ k : ℕ, 1 ≤ k → k ≤ 64 →
        jointExpect X.D X.ht.1 (jointTree (X.times s e x))
          (fun w => |X.test s x w|^k) ≤ Sides.price (depth s) Ch)
    (s : History.Word) (hs : depth s ≤ X.d) (x : ℝ) (hx : x ∈ X.region) :
    ∃ c : Fin (s.length + 1) → ℝ,
      (∀ N z, X.atSize N s x z =
        ∑ a, c a * ∏ i : Fin s.length,
          if a.val ≤ i.val then envelopeFactor X N s i x z else 1) ∧
      ∀ a, |c a| ≤ Sides.price (depth s) (Ch + 2 * Cg + 14) := by
  induction s with
  | nil =>
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro N z
      simp [Sample.atSize]
    · intro a
      have hle : (1 : ℝ) ≤ (2 : ℝ) ^ (Ch + 2 * Cg + 14) :=
        one_le_pow₀ (by norm_num)
      simpa [depth, Sides.price] using hle
  | cons e u ih =>
    have hu : depth u ≤ X.d := by
      have hs' : u.length ≤ X.d := by simpa [depth] using hs
      unfold depth
      omega
    obtain ⟨c, hc, hcb⟩ := ih hu
    have havgBound := envelopeAverage_bound X Cg Ch hgeo hcharts hRestrict hHolder
      e u (by simpa [depth] using hs) x hx
    refine ⟨Fin.snoc (α := fun _ => ℝ) c
      (-X.average u e x (X.extend u e x (X.test u x))), ?_, ?_⟩
    · intro N z
      exact envelopeRep_cons X N e u x c
        (X.average u e x (X.extend u e x (X.test u x))) (hc N) rfl z
    · intro a
      by_cases ha : a.val = u.length + 1
      · have hlast : a = Fin.last (u.length + 1) := by
          apply Fin.ext
          exact ha
        subst a
        have hdepth : depth (e :: u) = u.length := by simp [depth]
        simpa [Fin.snoc_last, abs_neg, hdepth] using havgBound
      · have hlt : a.val < u.length + 2 := by simp
        have hval : a.val ≤ u.length := by omega
        have hbval : a.val < u.length + 1 := by omega
        let b : Fin (u.length + 1) := ⟨a.val, hbval⟩
        have heq : a = Fin.castSucc b := by
          apply Fin.ext
          rfl
        rw [heq, Fin.snoc_castSucc]
        have hdepth : depth (e :: u) = u.length := by simp [depth]
        rw [hdepth]
        exact (hcb b).trans (envelope_price_mono_depth (depth u) u.length
          (Ch + 2 * Cg + 14) (by unfold depth; omega))

private theorem envelopePointwise {P : Parameters} (X : Sample P) (Cg Ch K : ℕ)
    (hgeo : X.Geo Cg) (hcharts : X.Charts)
    (hRestrict : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
      let T := jointTree (X.times s e x)
      (∀ i (k : ℕ), jointExpect X.D X.ht.1 T (fun w => |X.charge s i x w|^k) =
        Path.replicaMoment X.D (X.past s x i) (X.widths s i) k) ∧
      ∀ a t : History.Word, ∀ h : s = a ++ t, ∀ k : ℕ,
        jointExpect X.D X.ht.1 T (fun w =>
          |X.test t x (fun o => w (o.1.map
            (Fin.castLE (by rw [h, List.length_append]; omega : t.length ≤ s.length)), o.2))|^k) =
          jointExpect X.D X.ht.1 (jointTree (X.times t false x))
            (fun w => |X.test t x w|^k))
    (hHolder : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
      ∀ k : ℕ, 1 ≤ k → k ≤ 64 →
        jointExpect X.D X.ht.1 (jointTree (X.times s e x))
          (fun w => |X.test s x w|^k) ≤ Sides.price (depth s) Ch)
    (hK : 2 + (Ch + 2 * Cg + 14) ≤ K)
    (s : History.Word) (hs : depth s ≤ X.d) (x : ℝ) (hx : x ∈ X.region)
    (w : JointName s.length → Configuration X.D.N) :
    |X.test s x w| ≤ Sides.price (depth s) K *
      ∏ i, (1 + |X.charge s i x w|) := by
  let C := Ch + 2 * Cg + 14
  obtain ⟨c, hrep, hcb⟩ := envelopeRep_induction X Cg Ch hgeo hcharts
    hRestrict hHolder s hs x hx
  have htest : X.test s x w =
      ∑ a : Fin (s.length + 1), c a *
        ∏ i : Fin s.length,
          if a.val ≤ i.val then envelopeFactor X X.D.N s i x w else 1 := by
    calc
      X.test s x w = X.atSize X.D.N s x w :=
        congrFun (envelopeAtSize_eq_test X s x).symm w
      _ = _ := hrep X.D.N w
  have hhist := SKSharp.Energy.historyCoeff_abs_le
    (s := Finset.univ) (l := Finset.univ) (d := 1)
    (x := fun i : Fin s.length => X.charge s i x w)
    (a := c) (A := fun _ : Fin (s.length + 1) => Sides.price (depth s) C)
    (f := fun a i => if a.val ≤ i.val then envelopeFactor X X.D.N s i x w else 1)
    (fun a _ => hcb a)
    (fun a _ i _ => by
      by_cases h : a.val ≤ i.val
      · simp [h, envelopeFactor, Sample.charge, pow_one]
      · simp [h, pow_one]
      )
  have hcount : s.length + 1 ≤ 2 * (depth s + 1) := by
    unfold depth
    omega
  have hcountSmall : Sides.Small (depth s) 2 ((s.length + 1 : ℕ) : ℝ) :=
    Sides.Small.of_nat hcount
  have hpriceSmall : Sides.Small (depth s) C (Sides.price (depth s) C) :=
    Sides.Small.paid (depth s) C
  have hcost : ((s.length + 1 : ℕ) : ℝ) * Sides.price (depth s) C ≤
      Sides.price (depth s) (2 + C) := (hcountSmall.mul hpriceSmall).2
  have hprod0 : 0 ≤ ∏ i : Fin s.length, (1 + |X.charge s i x w|) :=
    Finset.prod_nonneg fun i _ => by positivity
  have hcoeffsum : (∑ a : Fin (s.length + 1), Sides.price (depth s) C) =
      ((s.length + 1 : ℕ) : ℝ) * Sides.price (depth s) C := by
    simp
  have hhist' : |∑ a : Fin (s.length + 1), c a *
        ∏ i : Fin s.length,
          if a.val ≤ i.val then envelopeFactor X X.D.N s i x w else 1| ≤
      (((s.length + 1 : ℕ) : ℝ) * Sides.price (depth s) C) *
        ∏ i : Fin s.length, (1 + |X.charge s i x w|) := by
    simpa [pow_one] using hhist
  calc |X.test s x w|
      = |∑ a : Fin (s.length + 1), c a *
          ∏ i : Fin s.length,
            if a.val ≤ i.val then envelopeFactor X X.D.N s i x w else 1| := by rw [htest]
    _ ≤ (((s.length + 1 : ℕ) : ℝ) * Sides.price (depth s) C) *
          ∏ i : Fin s.length, (1 + |X.charge s i x w|) := hhist'
    _ ≤ Sides.price (depth s) (2 + C) *
          ∏ i : Fin s.length, (1 + |X.charge s i x w|) :=
        mul_le_mul_of_nonneg_right hcost hprod0
    _ ≤ Sides.price (depth s) K *
          ∏ i : Fin s.length, (1 + |X.charge s i x w|) := by
        apply mul_le_mul_of_nonneg_right _ hprod0
        exact envelope_price_mono_coeff (depth s) (2 + C) K hK

public theorem Envelope : SKSharp.Low.EnvelopeStatement := by
  unfold SKSharp.Low.EnvelopeStatement
  intro hShared hGeo hCharts hRestrict hHolder P
  obtain ⟨Cg, hGeoAlong⟩ := hGeo P
  obtain ⟨Ch, hHolderLarge⟩ := (hHolder hShared hGeo hCharts hRestrict) P
  let C := 2 + (Ch + 2 * Cg + 14)
  refine ⟨C, ?_⟩
  intro K hK
  have hHolderAlong := hHolderLarge Ch le_rfl
  have hChartsAlong := hCharts P
  have hRestrictAlong := (hRestrict hShared hGeo hCharts) P
  unfold SKSharp.Low.Along at hGeoAlong hHolderAlong hChartsAlong hRestrictAlong ⊢
  filter_upwards [hGeoAlong, hChartsAlong, hRestrictAlong, hHolderAlong]
    with b hbGeo hbCharts hbRestrict hbHolder
  filter_upwards [hbGeo, hbCharts, hbRestrict, hbHolder]
    with n hnGeo hnCharts hnRestrict hnHolder
  intro X hbX hnX
  have hgeoX : X.Geo Cg := hnGeo X hbX hnX
  have hchartsX : X.Charts := hnCharts X hbX hnX
  have hrestrictX := hnRestrict X hbX hnX
  have hholderX := hnHolder X hbX hnX
  refine fun s hs x hx w => ?_
  apply envelopePointwise X Cg Ch K hgeoX hchartsX hrestrictX hholderX
    (by dsimp [C] at hK ⊢; exact hK) s hs x hx w

end

end SKSharp.Lower.Proofs
