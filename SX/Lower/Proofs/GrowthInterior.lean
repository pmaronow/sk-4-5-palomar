module
public import SX.Lower.Statements.Growth
import SitesOriginal
import SitesCenter
import SitesMarginal
import SitesNative
import SitesRun
import SitesPrices
import ScorePath
import HeatPairTrialMarginal
import KSitesLinearPhysical
import KSitesLinearTests
import KSitesScalarMask
import KClockGateTests
import ShortMixedInjectionCompare
import PlacementComb
import SidesGrowth

namespace SKSharp.Lower.Proofs

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

open Heat Heat.Sites Heat.MarkedNames Heat.Placement CompactShape Thermal Cavity
open Heat.CompactRow Heat.Spine
open SKSharp.Low

set_option maxHeartbeats 1000000

private noncomputable instance instDecNameInterior {O : Type} : DecidableEq (Name O) := Classical.decEq _

private theorem centered_abs_le {O : Type} (D : Trial) (i : ℕ) (q : Level)
    (w : Name O → Configuration D.N) (g : ℝ) :
    |(Sites.atPair i w - expectedSelfOverlap D q) * g| ≤ 2 * |g| := by
  have h1 := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize (w (mark i false)) (w (mark i true)))
  have h2 := SKSharp.Path.mean01 D q
  have hb : |Sites.atPair i w - expectedSelfOverlap D q| ≤ 2 := by
    rw [abs_le]
    unfold Sites.atPair
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg g)

private theorem response_abs_le {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (U : CompactTree (Name O)) :
    |Sites.response D ht G i U| ≤
      2 * U.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => |G (old w)|) := by
  unfold Sites.response CompactTree.namedEval
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf U).1
  let _ := spinLaw_probability (trialCompleted D ht) D.profile.val D.s (shapeOf U).1 (shapeOf U).2
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z => ?_
  exact centered_abs_le D i _ _ _

private theorem transport_abs {O : Type} [Fintype O] [Nonempty O] (D : Trial) (n : ℕ)
    (hn : 0 < n) (hN : D.N = n+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ q, freeMeasure D {q} = 0) (G : (O → Configuration D.N) → ℝ)
    {T U : CompactTree (Name O)} (ho : T.orderedForks) (hu : U.orderedForks)
    (hT : T.labels = (emptyNames O).val)
    (hU : ∀ x ∈ emptyNames O, U.labels.count x = 1)
    (he : U.trimKeep (fun x => x ∈ emptyNames O) = T.trimKeep (fun x => x ∈ emptyNames O)) :
    U.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|) =
      T.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|) := by
  let Gc : (O → Configuration (n+1)) → ℝ :=
    fun z => |G (fun o => castConfiguration hN.symm (z o))|
  have hG : Casts D hN Gc (fun w => |G w|) := by
    intro w
    simp only [Gc, Function.comp_apply, castConfiguration_symm]
  have hTe := original_named D hn ht clock hN Gc (fun w => |G w|) hG T ho
  have hUe := original_named D hn ht clock hN Gc (fun w => |G w|) hG U hu
  have hTc : ∀ x ∈ emptyNames O, T.labels.count x = 1 := old_once hT
  have key : original (ofTrial D hn ht clock) D.profile.val Gc U =
      original (ofTrial D hn ht clock) D.profile.val Gc T :=
    common_marginal (ofTrial D hn ht clock) D.profile.val D.profile.property hν
      (emptyNames O) ⟨_, active_original ∅ (Classical.arbitrary O)⟩
      (fun z => Gc (fun o => z (oldName o))) hu ho hU hTc he
  calc U.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|)
      = original (ofTrial D hn ht clock) D.profile.val Gc U := hUe.symm
    _ = original (ofTrial D hn ht clock) D.profile.val Gc T := key
    _ = T.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|) := hTe

private theorem growth_run_envelope_bound (d : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    compactRunEnvelope (1 + 1 + 1) C 4 (3 * (d + 1) + 3) ≤
      3^4 * ((3 * (d + 1) + 9 : ℕ) : ℝ)^8 * C := by
  have heq : compactRunEnvelope (1 + 1 + 1) C 4 (3 * (d + 1) + 3) =
      3 * ((3 * (d + 1) + 3 : ℕ) : ℝ)^2 * (3 * ((3 * (d + 1) + 3 + 2 : ℕ) : ℝ)^2 *
        (3 * ((3 * (d + 1) + 3 + 2 + 2 : ℕ) : ℝ)^2 *
          (3 * ((3 * (d + 1) + 3 + 2 + 2 + 2 : ℕ) : ℝ)^2 * C))) := by
    simp only [compactRunEnvelope]
    norm_num
  rw [heq]
  set r : ℝ := ((3 * (d + 1) + 9 : ℕ) : ℝ) with hr
  have h0 : ((3 * (d + 1) + 3 : ℕ) : ℝ) ≤ r := by rw [hr]; try exact_mod_cast (by omega)
  have h1 : ((3 * (d + 1) + 3 + 2 : ℕ) : ℝ) ≤ r := by rw [hr]; try exact_mod_cast (by omega)
  have h2 : ((3 * (d + 1) + 3 + 2 + 2 : ℕ) : ℝ) ≤ r := by rw [hr]; try exact_mod_cast (by omega)
  have h3 : ((3 * (d + 1) + 3 + 2 + 2 + 2 : ℕ) : ℝ) ≤ r := by rw [hr]
  calc _ ≤ 3 * r^2 * (3 * r^2 * (3 * r^2 * (3 * r^2 * C))) := by gcongr
    _ = 3^4 * r^8 * C := by ring

private theorem growth_joint_second_bound {P : Parameters} {h : ℕ}
    (norm : PhysicalNormalizationStatement)
    (X : Sample P) (hCont : X.GrowthContinuation h) (s : History.Word)
    (hs : s.length ≤ X.d) (e : Bool) (x : ℝ) (hx : x ∈ X.region)
    (v : Level) (hv : v ∈ Ioc (X.mark s e x) (X.mark (e :: s) false x)) :
    |X.interiorSlope s e x v| ≤
        (P.β^4 / 4) * (3^4 * ((3 * (s.length + 1) + 9 : ℕ) : ℝ)^8 *
          (12 * Sides.price s.length h)) := by
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; have := X.hn; omega
  have hnorm := norm X.D (X.n - 1) hn hN X.ht X.hc X.mass
  have hν : ∀ q, freeMeasure X.D {q} = 0 := hnorm.2.2.1
  let O := JointName (e :: s).length
  have : Nonempty O :=⟨(none, false)⟩
  let T : CompactTree (Name O) := jointTree (X.past (e :: s) x, v)
  have hCont' := hCont s hs e x hx v hv
  dsimp only at hCont'
  obtain ⟨hT, hTl, hOld⟩ := hCont'
  have hTl' : T.labels = (emptyNames O).val := hTl
  have hT' : T.orderedForks := hT
  let H' : (O → Configuration X.D.N) → ℝ := X.test (e :: s) x
  have hOld' : T.namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
      (fun w => |H' (old w)|) ≤ Sides.price s.length h := hOld
  have hsize : T.size = 3 * (s.length + 1) + 3 := by
    change (combTree (.inl (none, false)) (.inl (none, true)) v
      (jointPast (X.past (e :: s) x))).size = _
    rw [comb_size]
    try simp [jointPast]

  let w : CompactWeights := CompactWeights.ofFree X.D.s (freeMeasure X.D)
  have hs0 : 0 ≤ X.D.s := by
    rw [X.hs]
    have hβ : 0 < P.β := lt_trans (by norm_num) P.hβ
    have hb : 0 < X.b := lt_of_lt_of_le (by norm_num) X.hb
    have : 0 ≤ radius X.n ^ 4 := by positivity
    positivity
  have hmass : X.D.s + (freeMeasure X.D).real univ = 1 := Sites.freeMass X.D
  have hfin : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure X.D))
  have hw : w.Bounded 1 1 := by
    have h₀ := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
    rw [Real.norm_of_nonneg hs0, hmass] at h₀
    exact ⟨h₀.b_nonneg, zero_le_one, h₀.left, h₀.right, h₀.free.trans (by linarith)⟩
  have hxs : ∀ y ∈ marks (O := O) 0 ++ marks 1, ¬ (fun z => z ∈ emptyNames O) y := by
    intro y hy
    simp only [List.mem_append, marks, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | rfl) | (rfl | rfl) <;> simp [emptyNames]
  let F : CompactTree (Name O) → ℝ := fun U =>
    clockGateProduct (hardClockGate v)
        [(mark 0 false, mark 0 true, false), (mark 1 false, mark 1 true, true)] U *
      (Sites.observedCharge X.D X.ht.1 H' 0 U *
        scalarFactor X.Q X.D.profile.val (Sites.pair (none, false) (none, true)) {0, 1} U)
  have hP0 : 0 ≤ Sides.price s.length h := (Sides.price_pos _ _).le
  have hRun := Sites.run_price (keep := fun z => z ∈ emptyNames O) (b := 1) (m := 1)
      (C := 12 * Sides.price s.length h) w hw (by positivity)
      (xs := marks (O := O) 0 ++ marks 1) hxs 0 T hT' F (by
        intro U hU htrim hlabels
        have hUl : U.labels = (active (O := O) {0, 1}).val := by
          rw [hlabels]
          exact active_append_marks 0 1 (by decide) T hTl'
        have hcU : ∀ y ∈ emptyNames O, U.labels.count y = 1 := old_once hUl
        have htr := transport_abs X.D (X.n - 1) hn hN X.ht X.hc hν H' hT' hU hTl' hcU htrim
        have hcharge : |Sites.observedCharge X.D X.ht.1 H' 0 U| ≤
            2 * Sides.price s.length h := by
          unfold Sites.observedCharge
          split_ifs
          · rw [abs_zero]; positivity
          · refine (response_abs_le X.D X.ht.1 H' 0 U).trans ?_
            rw [htr]
            exact mul_le_mul_of_nonneg_left hOld' (by norm_num)
        have hforward := Sites.forward 0 U (Deletion.from_strict hU)
        have hab : ((none, false) : O) ≠ (none, true) := by
          intro hh
          simp at hh
        have hfactor : ‖scalarFactor X.Q X.D.profile.val
            (Sites.pair (none, false) (none, true)) {0, 1} U‖ ≤ 6 := by
          rw [scalarFactor_two_selected X.Q X.D.profile.val (none, false) (none, true)
            hab 0 1 (by decide) U hforward hUl]
          exact SKSharp.Scalar.scalarThreeConnected_bound _ _ _ _ _ _
        have hgate : ‖clockGateProduct (hardClockGate v)
            [(mark 0 false, mark 0 true, false), (mark 1 false, mark 1 true, true)] U‖ ≤ 1 :=
          norm_clockGateProduct_le_one (hardClockGate_range v) _ U
        show ‖clockGateProduct (hardClockGate v)
            [(mark 0 false, mark 0 true, false), (mark 1 false, mark 1 true, true)] U *
          (Sites.observedCharge X.D X.ht.1 H' 0 U *
            scalarFactor X.Q X.D.profile.val (Sites.pair (none, false) (none, true)) {0, 1} U)‖
            ≤ 12 * Sides.price s.length h
        rw [norm_mul, norm_mul, Real.norm_eq_abs (Sites.observedCharge _ _ _ _ _)]
        calc _ ≤ 1 * ((2 * Sides.price s.length h) * 6) :=
              mul_le_mul hgate (mul_le_mul hcharge hfactor (norm_nonneg _) (by positivity))
                (by positivity) zero_le_one
          _ = 12 * Sides.price s.length h := by ring)
  have hlen : (marks (O := O) 0 ++ marks 1).length = 4 := rfl
  rw [hlen, hsize] at hRun
  have hEnv := growth_run_envelope_bound s.length (12 * Sides.price s.length h) (by positivity)
  have hrun : |T.run w 0 (marks (O := O) 0 ++ marks 1) F| ≤
      3^4 * ((3 * (s.length + 1) + 9 : ℕ) : ℝ)^8 * (12 * Sides.price s.length h) := by
    rw [← Real.norm_eq_abs]; exact hRun.trans hEnv
  have hαpos : 0 < X.Q.alpha := X.Q.alpha_pos
  have hrpos : 0 < X.Q.scalarRate := X.Q.scalarRate_pos
  have hOuter : X.Q.alpha / 2 * (X.Q.scalarRate / 2) ≤ P.β^4 / 4 := by
    have ha := Heat.Sites.alpha_le X.Q
    have hr := Heat.Sites.scalarRate_le X.Q
    have hbeta : X.Q.beta = P.β := X.hβ
    rw [hbeta] at ha hr
    have := mul_le_mul ha hr hrpos.le (sq_nonneg _)
    nlinarith
  have hEq : X.interiorSlope s e x v =
      X.Q.alpha / 2 * (X.Q.scalarRate / 2 * T.run w 0 (marks (O := O) 0 ++ marks 1) F) := rfl
  rw [hEq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < X.Q.alpha / 2),
    abs_of_pos (by positivity : 0 < X.Q.scalarRate / 2), ← mul_assoc]
  exact mul_le_mul hOuter hrun (abs_nonneg _) (by positivity)

public theorem GrowthInterior : SKSharp.Low.GrowthInteriorStatement := by
  intro norm P h
  let C := ⌈P.β^4 / 4 * 3^4 * 12⌉₊ + (96 + h)
  refine ⟨C, ?_⟩
  intro X hCont s hs e x hx v hv
  have hPoint := growth_joint_second_bound norm X hCont s hs e x hx v hv
  set d := s.length
  have hbase : Sides.Small d 12 (((12 * (d + 1) : ℕ) : ℝ)) :=
    Sides.Small.of_nat (d := d) (A := 12) (n := 12 * (d + 1)) le_rfl
  have h2 := hbase.mul hbase
  have h4 := h2.mul h2
  have h8 := h4.mul h4
  have hcoef : Sides.Small d ⌈P.β^4 / 4 * 3^4 * 12⌉₊ (P.β^4 / 4 * 3^4 * 12) :=
    Sides.Small.fixed d (by positivity)
  have hprice : Sides.Small d h (Sides.price d h) := Sides.Small.paid d h
  have htotal := hcoef.mul (h8.mul hprice)
  have hCeq : ⌈P.β^4 / 4 * 3^4 * 12⌉₊ + (12 + 12 + (12 + 12) + (12 + 12 + (12 + 12)) + h) = C := by
    simp only [C]
  rw [hCeq] at htotal
  have hlin : ((3 * (d + 1) + 9 : ℕ) : ℝ) ≤ ((12 * (d + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  have hpow : ((3 * (d + 1) + 9 : ℕ) : ℝ)^8 ≤ ((12 * (d + 1) : ℕ) : ℝ)^8 :=
    pow_le_pow_left₀ (by positivity) hlin 8
  have hP0 : 0 ≤ Sides.price d h := (Sides.price_pos _ _).le
  have hβ0 : 0 ≤ P.β^4 / 4 := by positivity
  refine hPoint.trans (le_trans ?_ htotal.2)
  calc P.β ^ 4 / 4 * (3 ^ 4 * ((3 * (d + 1) + 9 : ℕ) : ℝ) ^ 8 * (12 * Sides.price d h))
      = (P.β^4 / 4 * 3^4 * 12) * (((3 * (d + 1) + 9 : ℕ) : ℝ)^8 * Sides.price d h) := by ring
    _ ≤ (P.β^4 / 4 * 3^4 * 12) * (((12 * (d + 1) : ℕ) : ℝ)^8 * Sides.price d h) := by
        gcongr
    _ = _ := by ring

end SKSharp.Lower.Proofs
