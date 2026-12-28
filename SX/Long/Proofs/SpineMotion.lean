module
public import SX.Long.Statements.SpineRoutes

open Filter MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal Topology

namespace SKSharp.Long.Proofs

open SKSharp.Long.Spine
open Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.CompactShape
open Thermal UpperFlank Scalar Cavity

private theorem spine_jointDomain_le_continuation (D : Trial) (x : JointTimes 1)
    (hx : x ∈ jointDomain D 1 (· ≤ ·)) :
    x ∈ jointContinuation D 0 (· ≤ ·) := by
  have hh := by simpa [jointDomain] using hx
  have hqp := hh.1
  have hqS : x.1 0 ∈ Ioo (0:Level) 1 ∩ freeSupport D := hh.2.1
  have hpS : x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D := hh.2.2
  change (List.ofFn x.1).Pairwise (· ≤ ·) ∧
    (∀ r ∈ List.ofFn x.1, r ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      x.1 (Fin.last 0) ≤ x.2 ∧ x.2 < 1
  refine ⟨by simp, ?_, ?_, hpS.1.2⟩
  · intro r hr
    have hrq : r = x.1 0 := by simpa using hr
    simpa [hrq] using hqS
  · exact hqp

private theorem spine_jointDomain_lt_continuation (D : Trial) (x : JointTimes 1)
    (hx : x ∈ jointDomain D 1 (· < ·)) :
    x ∈ jointContinuation D 0 (· < ·) := by
  have hh := by simpa [jointDomain] using hx
  have hlt := hh.1
  have hqS : x.1 0 ∈ Ioo (0:Level) 1 ∩ freeSupport D := hh.2.1
  have hpS : x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D := hh.2.2
  change (List.ofFn x.1).Pairwise (· < ·) ∧
    (∀ r ∈ List.ofFn x.1, r ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      x.1 (Fin.last 0) ≤ x.2 ∧ x.2 < 1
  refine ⟨by simp, ?_, ?_, hpS.1.2⟩
  · intro r hr
    have hrq : r = x.1 0 := by simpa using hr
    simpa [hrq] using hqS
  · exact hlt.le

private theorem spine_diagonal_jointDomain (D : Trial) (q : Level)
    (hqS : q ∈ Ioo (0:Level) 1 ∩ freeSupport D) :
    (fun _ : Fin 1 => q, q) ∈ jointDomain D 1 (· ≤ ·) := by
  change (List.ofFn (fun _ : Fin 1 => q) ++ [q]).Pairwise (· ≤ ·) ∧
    (∀ r ∈ List.ofFn (fun _ : Fin 1 => q) ++ [q],
      r ∈ Ioo (0:Level) 1 ∩ freeSupport D)
  constructor
  · simp
  · intro r hr
    have hrq : r = q := by simpa using hr
    simpa [hrq] using hqS

private theorem spine_term_eq_moveBottom
    (ex : ExpandStatement) (d : Long.Row)
    (A : JointTimes 1 × JointTest 1 d.D.N → ℝ)
    (hAcont : ContinuousOn A (jointContinuation d.D 0 (· ≤ ·) ×ˢ univ))
    (hAstrict : ∀ (y : JointTimes 1), y ∈ jointContinuation d.D 0 (· < ·) →
      y.1 (Fin.last 0) < y.2 → ∀ G : JointTest 1 d.D.N,
      IgnoresMovingPair (D := d.D) G (none,false) (none,true) →
      ∀ i l : ℕ, i ≠ l →
        A (y,G) = jointOff d.D d.ht.1 d.Q G (none,false) (none,true)
          (jointPast y.1) i y.2)
    (x : JointTimes 1) (G : JointTest 1 d.D.N)
    (hx : x ∈ jointDomain d.D 1 (· ≤ ·))
    (hG : IgnoresMovingPair (D := d.D) G (none,false) (none,true)) :
    d.T (x,G) 1 = A (x,G) := by
  let V := jointDomain d.D 1 (· ≤ ·)
  let U := jointDomain d.D 1 (· < ·)
  let f : JointTimes 1 → ℝ := fun y => d.T (y,G) 1
  let g : JointTimes 1 → ℝ := fun y => A (y,G)
  have hsub : U ⊆ V := fun y hy => ⟨hy.1.imp (fun h => le_of_lt h), hy.2⟩
  have hf : ContinuousOn f V := by
    dsimp [f]
    exact (continuous_apply 1).comp_continuousOn
      (d.cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hy => ⟨hy, mem_univ _⟩))
  have hg : ContinuousOn g V := by
    dsimp [g]
    exact hAcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy => ⟨spine_jointDomain_le_continuation d.D y hy, mem_univ _⟩)
  have heq : EqOn f g U := by
    intro y hy
    have hy' : y ∈ jointDomain d.D 1 (· < ·) := hy
    have hyC := spine_jointDomain_lt_continuation d.D y hy'
    have hlt : y.1 (Fin.last 0) < y.2 := by
      have hy' : y ∈ jointDomain d.D 1 (· < ·) := hy
      have hh := by simpa [jointDomain] using hy'
      exact hh.1
    have hrow := d.strict y hy' G
    have hA := hAstrict y hyC hlt G hG 0 1 (by norm_num)
    dsimp [f, g]
    change d.T (y,G) 1 = A (y,G)
    rw [hrow]
    change d.Q.alpha / 2 *
        poolAverage SKSharp.Long.pool 1
          (fun S => linearResponseOff d.D d.ht.1 d.Q G (none,false) (none,true)
            (jointTree y) (combMark S) y.2) = A (y,G)
    have havg : poolAverage SKSharp.Long.pool 1
        (fun S => d.Q.alpha / 2 *
          linearResponseOff d.D d.ht.1 d.Q G (none,false) (none,true)
            (jointTree y) (combMark S) y.2) =
        poolAverage SKSharp.Long.pool 1 (fun _ => A (y,G)) := by
      apply Heat.Sites.combPool_congr SKSharp.Long.pool 1
      intro S hS
      have hs := hAstrict y hyC hlt G hG (combMark S) (combMark S + 1) (by omega)
      change A (y,G) = d.Q.alpha / 2 *
        linearResponseOff d.D d.ht.1 d.Q G (none,false) (none,true)
          (jointTree y) (combMark S) y.2 at hs
      exact hs.symm
    calc
      _ = poolAverage SKSharp.Long.pool 1
          (fun S => d.Q.alpha / 2 *
            linearResponseOff d.D d.ht.1 d.Q G (none,false) (none,true)
              (jointTree y) (combMark S) y.2) := by
            unfold poolAverage
            rw [← Finset.mul_sum, mul_left_comm]
      _ = poolAverage SKSharp.Long.pool 1 (fun _ => A (y,G)) := havg
      _ = A (y,G) := poolAverage_const SKSharp.Long.pool
        (by norm_num [SKSharp.Long.pool]) _
  have hdense : V ⊆ closure U :=
    (ex.2.2.2.2 d.D d.m d.hm d.size d.ht d.hc d.geo.mass
      1 3 SKSharp.Long.pool (by norm_num) (by norm_num [SKSharp.Long.pool])).1
  exact heq.of_subset_closure hf hg hsub hdense hx

private theorem spine_cont_mem (D : Trial) (q t : Level)
    (hq : q ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hqt : q ≤ t) (ht : t < 1) :
    ((fun _ : Fin 1 => q), t) ∈ jointContinuation D 0 (· ≤ ·) := by
  change (List.ofFn (fun _ : Fin 1 => q)).Pairwise (· ≤ ·) ∧
    (∀ r ∈ List.ofFn (fun _ : Fin 1 => q), r ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      q ≤ t ∧ t < 1
  refine ⟨by simp, ?_, hqt, ht⟩
  intro r hr
  have hrq : r = q := by simpa using hr
  rw [hrq]
  exact hq

private theorem spine_cont_mem_lt (D : Trial) (q t : Level)
    (hq : q ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hqt : q ≤ t) (ht : t < 1) :
    ((fun _ : Fin 1 => q), t) ∈ jointContinuation D 0 (· < ·) := by
  change (List.ofFn (fun _ : Fin 1 => q)).Pairwise (· < ·) ∧
    (∀ r ∈ List.ofFn (fun _ : Fin 1 => q), r ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      q ≤ t ∧ t < 1
  refine ⟨by simp, ?_, hqt, ht⟩
  intro r hr
  have hrq : r = q := by simpa using hr
  rw [hrq]
  exact hq

private theorem spine_kernel_val (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((kernelLevel r : Level) : ℝ) = r :=
  congrArg (fun t : Level => (t:ℝ)) (projIcc_of_mem zero_le_one hr)

public theorem SpineMotion : SKSharp.Long.Spine.MotionStatement := by
  intro _hnorm hexp hmove d _hdata hcarrier z hgood
  rcases hmove with ⟨_, _, _, hweak⟩
  have hmass : VarianceClockMassTransport d.D := d.geo.mass
  obtain ⟨A, Z, hAcont, hZcont, hStrict, hInt⟩ :=
    hweak d.D d.m d.hm d.size d.ht d.hc hmass 0
  have hAstrict : ∀ (y : JointTimes 1), y ∈ jointContinuation d.D 0 (· < ·) →
      y.1 (Fin.last 0) < y.2 → ∀ G : JointTest 1 d.D.N,
      IgnoresMovingPair (D := d.D) G (none,false) (none,true) →
      ∀ i l : ℕ, i ≠ l →
        A (y,G) = jointOff d.D d.ht.1 d.Q G (none,false) (none,true)
          (jointPast y.1) i y.2 := fun y hy hlt G hG i l hil =>
            (hStrict y hy hlt G hG i l hil).1
  have hmono : StrictMono (varianceMap d.D) := d.hc.2.2.2.2.1
  obtain ⟨G, hGdef⟩ : ∃ G, G = (args d.D d.H z).2 := ⟨_, rfl⟩
  have hdom : ((fun _ : Fin 1 => z.2), z.1) ∈ jointDomain d.D 1 (· ≤ ·) := hgood.1
  have hqS : z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    obtain ⟨-, h⟩ := hdom
    exact h z.2 (by simp)
  have hpS : z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    obtain ⟨-, h⟩ := hdom
    exact h z.1 (by simp)
  have hdom0 : ((fun _ : Fin 1 => z.2), z.2) ∈ jointDomain d.D 1 (· ≤ ·) :=
    spine_diagonal_jointDomain d.D z.2 hqS
  have hG : IgnoresMovingPair (D := d.D) G (none,false) (none,true) := by
    intro u v huv
    rw [hGdef]
    show centeredPairClipAt d.D d.H z.2 (u (some 0, false)) (u (some 0, true)) =
      centeredPairClipAt d.D d.H z.2 (v (some 0, false)) (v (some 0, true))
    rw [huv (some 0, false) (by simp) (by simp),
      huv (some 0, true) (by simp) (by simp)]
  have htermOff : d.term 1 z = A (((fun _ : Fin 1 => z.2), z.1), G) := by
    rw [hGdef]
    exact spine_term_eq_moveBottom hexp d A hAcont hAstrict _ _ hdom (by rw [hGdef] at hG; exact hG)
  have htermDiag : d.term 1 (diag z) = A (((fun _ : Fin 1 => z.2), z.2), G) := by
    rw [hGdef]
    exact spine_term_eq_moveBottom hexp d A hAcont hAstrict _ _ hdom0 (by rw [hGdef] at hG; exact hG)
  have hlin : d.linear z = A (((fun _ : Fin 1 => z.2), z.2), G) -
      A (((fun _ : Fin 1 => z.2), z.1), G) := by
    change d.term 1 (diag z) - d.term 1 z = _
    rw [htermDiag, htermOff]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (varianceMap d.D z.2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (varianceMap d.D z.1 : ℝ) := ⟨_, rfl⟩
  have hwid : SKSharp.Long.Spine.width d z = b - a := by rw [ha, hb]; rfl
  have ha0 : 0 ≤ a := by rw [ha]; exact (varianceMap d.D z.2).property.1
  have hb1 : b ≤ 1 := by rw [hb]; exact (varianceMap d.D z.1).property.2
  have hab : a ≤ b := by
    rw [ha, hb]; exact_mod_cast hmono.monotone hgood.2.1
  let ψ : Level → Level := (trialClockEquiv d.D d.hc).symm
  have hψ : ∀ t : Level, varianceMap d.D (ψ t) = t := fun t =>
    Heat.Sites.varianceMap_trialClockEquiv_symm d.D d.hc t
  let τ : ℝ → Level := fun h => ψ (kernelLevel ((b-a)*h+a))
  let F : ℝ → ℝ := fun y => Z (((fun _ : Fin 1 => z.2), ψ (kernelLevel y)), G)
  let C : ℝ → ℝ := fun h => F ((b-a)*h+a)
  have hclock : ∀ h, clockAt d false h z = τ h := by
    intro h
    have e : (1-h)*(varianceMap d.D z.2 : ℝ)+h*(varianceMap d.D z.1 : ℝ) = (b-a)*h+a := by
      rw [← ha, ← hb]; ring
    simp only [clockAt, Bool.false_eq_true, ↓reduceIte]
    rw [e]
  have hrange : ∀ h ∈ Icc (0:ℝ) 1, (b-a)*h+a ∈ Icc a b := by
    intro h hh
    constructor <;> nlinarith [hh.1, hh.2]
  have hτv : ∀ h ∈ Icc (0:ℝ) 1, (varianceMap d.D (τ h) : ℝ) = (b-a)*h+a := by
    intro h hh
    have hr := hrange h hh
    show ((varianceMap d.D (ψ (kernelLevel ((b-a)*h+a))) : Level) : ℝ) = _
    rw [hψ]
    exact spine_kernel_val _ ⟨ha0.trans hr.1, hr.2.trans hb1⟩
  have hτlo : ∀ h ∈ Icc (0:ℝ) 1, z.2 ≤ τ h := by
    intro h hh
    rw [← hmono.le_iff_le, ← Subtype.coe_le_coe, hτv h hh, ← ha]
    exact (hrange h hh).1
  have hτhi : ∀ h ∈ Icc (0:ℝ) 1, τ h ≤ z.1 := by
    intro h hh
    rw [← hmono.le_iff_le, ← Subtype.coe_le_coe, hτv h hh, ← hb]
    exact (hrange h hh).2
  have hτ1 : ∀ h ∈ Icc (0:ℝ) 1, τ h < 1 := fun h hh =>
    (hτhi h hh).trans_lt hpS.1.2

  have hCcont : ContinuousOn C (Icc (0:ℝ) 1) := by
    have hmap : Continuous (fun h : ℝ => (((fun _ : Fin 1 => z.2), τ h), G)) := by
      fun_prop
    have hinto : MapsTo (fun h : ℝ => (((fun _ : Fin 1 => z.2), τ h), G)) (Icc (0:ℝ) 1)
        (jointContinuation d.D 0 (· ≤ ·) ×ˢ univ) := fun h hh =>
      ⟨spine_cont_mem d.D z.2 (τ h) hqS (hτlo h hh) (hτ1 h hh), mem_univ _⟩
    exact hZcont.comp hmap.continuousOn hinto

  have hEq : ∀ h ∈ Ioc (0:ℝ) 1, a < b → total d false h .actual z = C h := by
    intro h hh hlt
    have hhI : h ∈ Icc (0:ℝ) 1 := ⟨hh.1.le, hh.2⟩
    have hstrict : z.2 < τ h := by
      rw [← hmono.lt_iff_lt, ← Subtype.coe_lt_coe, hτv h hhI, ← ha]
      nlinarith [hh.1]
    have hc := hcarrier false h hhI z hqS (by rw [hclock]; exact hstrict)
      (by rw [hclock]; exact hτ1 h hhI)
    rw [← hc, hclock]
    have hZ := (hStrict ((fun _ : Fin 1 => z.2), τ h)
      (spine_cont_mem_lt d.D z.2 (τ h) hqS (hτlo h hhI) (hτ1 h hhI)) hstrict G hG 0 1
      (by norm_num)).2
    show canonical d false z (τ h) = Z (((fun _ : Fin 1 => z.2), τ h), G)
    rw [hZ, hGdef]
    rfl

  have hW := (hInt ((fun _ : Fin 1 => z.2), z.1)
    (spine_cont_mem d.D z.2 z.1 hqS hgood.2.1 hpS.1.2) G hG).2
  have hEnd : (∫ y in a..b, F y) = A (((fun _ : Fin 1 => z.2), z.1), G) -
      A (((fun _ : Fin 1 => z.2), z.2), G) := by
    rw [ha, hb]
    exact hW
  have hchange : (b-a) * (∫ h in (0:ℝ)..1, C h) = ∫ y in a..b, F y := by
    have hh := intervalIntegral.smul_integral_comp_mul_add (f := F) (a := (0:ℝ)) (b := 1)
      (b-a) a
    have e1 : (b-a)*0+a = a := by ring
    have e2 : (b-a)*1+a = b := by ring
    rw [e1, e2, smul_eq_mul] at hh
    exact hh
  rcases eq_or_lt_of_le hab with hab' | hab'
  ·
    have hconst : ∀ h, total d false h .actual z = total d false 0 .actual z := by
      intro h
      have hτ : τ h = τ 0 := by
        show ψ (kernelLevel ((b-a)*h+a)) = ψ (kernelLevel ((b-a)*0+a))
        rw [hab', sub_self, zero_mul, zero_mul]
      have hclk : clockAt d false h z = clockAt d false 0 z := by rw [hclock, hclock, hτ]
      have hA : ∀ r u y, assign d false h r u z y = assign d false 0 r u z y := by
        intro r u y
        unfold assign
        rw [hclk]
      simp only [total, piece, slice, integrand, hA]
    have hfun : (fun h => total d false h .actual z) =
        fun _ : ℝ => total d false 0 .actual z := funext hconst
    refine ⟨?_, ?_⟩
    · rw [hfun]
      have : IsFiniteMeasure unitLaw := by
        unfold unitLaw; infer_instance
      exact integrable_const _
    · rw [hab', intervalIntegral.integral_same] at hEnd
      rw [hwid, hlin, hab', sub_self, neg_zero, zero_mul]
      linarith
  · have hCI : IntegrableOn C (Ioc (0:ℝ) 1) :=
      (ContinuousOn.integrableOn_Icc hCcont).mono_set Ioc_subset_Icc_self
    have hTI : IntegrableOn (fun h => total d false h .actual z) (Ioc (0:ℝ) 1) :=
      hCI.congr_fun (fun h hh => (hEq h hh hab').symm) measurableSet_Ioc
    refine ⟨?_, ?_⟩
    · show IntegrableOn (fun h => total d false h .actual z) (Icc (0:ℝ) 1)
      exact (integrableOn_Icc_iff_integrableOn_Ioc (f := fun h => total d false h .actual z)
        enorm_ne_top).2 hTI
    · have htot : (∫ h, total d false h .actual z ∂unitLaw) = ∫ h in (0:ℝ)..1, C h := by
        show (∫ h in Icc (0:ℝ) 1, total d false h .actual z) = _
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_congr_fun measurableSet_Ioc (fun h hh => hEq h hh hab')
      rw [hwid, hlin, htot]
      linarith [hchange, hEnd]

end SKSharp.Long.Proofs
