module
public import HeatGaussianEdge
public import HeatTree

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon

variable {S I : Type*} [Fintype S] [Fintype I]

theorem continuousOn_moving_average {U : Set ℝ}
    (L : ℝ → FiniteStateGaussianInput I →L[ℝ]FiniteStateField S)
    (hLc : ContinuousOn L U) (A : ℝ) (hLb : ∀ t ∈ U, ‖L t‖ ≤ A)
    (F : ℝ × FiniteStateField S → ℝ) (hFc : ContinuousOn F (U ×ˢ univ))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hFb : ∀ t ∈ U, ∀ H, |F (t,H)| ≤ B*Real.exp (R*‖H‖)) :
    ContinuousOn (fun p : ℝ × FiniteStateField S => average (L p.1) (fun H => F (p.1,H)) p.2)
      (U ×ˢ univ) := by
  intro p hp
  let μ := stdGaussian (FiniteStateGaussianInput I)
  let V := U ×ˢ (univ : Set (FiniteStateField S))
  change ContinuousWithinAt (fun q : ℝ × FiniteStateField S => ∫ z, F (q.1,q.2+L q.1 z) ∂μ) V p
  apply continuousWithinAt_of_dominated (μ := μ)
    (F := fun (q : ℝ × FiniteStateField S) z => F (q.1,q.2+L q.1 z))
    (bound := fun z => (B*Real.exp (R*(‖p.2‖+1)))*Real.exp ((R*A)*‖z‖))
  · filter_upwards [self_mem_nhdsWithin (s := V) (a := p)] with q hq
    exact ((continuous_member hFc hq.1).comp (by fun_prop)).aestronglyMeasurable
  · have hlocal : ∀ᶠ q : ℝ × FiniteStateField S in 𝓝[V] p, ‖q.2‖ < ‖p.2‖+1 :=
      continuous_snd.norm.continuousWithinAt.tendsto (eventually_lt_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin (s := V) (a := p),hlocal] with q hq hql
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    apply (shifted_exp_bound hB hR (hFb q.1 hq.1) q.2 (hLb q.1 hq.1) z).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hql.le hR)) hB)
      (Real.exp_nonneg _)
  · exact (integrable_exp_mul_norm_gaussian μ (R*A)).const_mul _
  · refine .of_forall fun z => ?_
    have hL₁ : ContinuousWithinAt (fun q : ℝ × FiniteStateField S => L q.1) V p :=
      (hLc p.1 hp.1).comp continuous_fst.continuousWithinAt (fun _ hq => hq.1)
    have hf : ContinuousWithinAt (fun q : ℝ × FiniteStateField S => (q.1,q.2+L q.1 z)) V p :=
      continuous_fst.continuousWithinAt.prodMk (continuous_snd.continuousWithinAt.add
        (hL₁.clm_apply continuousWithinAt_const))
    exact ContinuousWithinAt.comp (f := fun q : ℝ × FiniteStateField S => (q.1,q.2+L q.1 z))
      (hFc (p.1,p.2+L p.1 z) ⟨hp.1,mem_univ _⟩) hf (fun _ hq => ⟨hq.1,mem_univ _⟩)

structure Schedule (S I : Type*) [Fintype S] [Fintype I] where
  domain : Set ℝ
  edge : ℕ → ℝ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S
  edge_continuous : ∀ n, ContinuousOn (edge n) domain
  edge_bound : ∀ n, ∃ A ≥ 0, ∀ q ∈ domain, ‖edge n q‖ ≤ A

namespace Schedule

variable {X : Type} [Nonempty S] (s : Schedule S I) (d : Cascade S I X)

def cascade (t : ℝ) : Cascade S I X := {d with edge := fun n => s.edge n t}

abbrev potential (n : ℕ) (p : ℝ × FiniteStateField S) : ℝ := (s.cascade d p.1).potential n p.2

theorem potential_zero_bound (n : ℕ) :
    ∃ B ≥ 0, ∀ t ∈ s.domain, |s.potential d n (t,0)| ≤ B := by
  induction n with
  | zero => exact ⟨|d.potential 0 0|,abs_nonneg _,fun _ _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨B,hB,hBj⟩ := ih
    obtain ⟨A,hA,hAj⟩ := s.edge_bound n
    let v := d.mass n
    have hv : 0 < v := d.mass_pos n
    let μ := stdGaussian (FiniteStateGaussianInput I)
    let P := ∫ z, Real.exp (v*A*‖z‖) ∂μ
    let N := ∫ z, Real.exp (-(v*A)*‖z‖) ∂μ
    have hPi := integrable_exp_mul_norm_gaussian μ (v*A)
    have hNi := integrable_exp_mul_norm_gaussian μ (-(v*A))
    have hp : 0 < P := integral_exp_pos hPi
    have hn : 0 < N := integral_exp_pos hNi
    let M := (|Real.log P|+|Real.log N|)/v
    have hm : 0 ≤ M := by dsimp only [M]; positivity
    refine ⟨B+M,add_nonneg hB hm,fun t ht => ?_⟩
    let e := s.cascade d t
    let L := s.edge n t
    have hdom (z : FiniteStateGaussianInput I) : ‖L z‖ ≤ A*‖z‖ :=
      (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right (hAj t ht) (norm_nonneg _))
    have hlip (z : FiniteStateGaussianInput I) : |e.potential n (L z)-e.potential n 0| ≤ A*‖z‖ := by
      have hh := (e.potential_lipschitz n).norm_sub_le (L z) 0
      simp only [sub_zero, NNReal.coe_one, one_mul, Real.norm_eq_abs] at hh
      exact hh.trans (hdom z)
    have hex := integrable_exp_finiteStateGaussian_lipschitz
      (e.potential n) (e.potential_lipschitz n) L 0 v
    have hnorm : average L (fun y => Real.exp (v*e.potential n y)) 0 =
        Real.exp (v*e.potential (n+1) 0) := e.edge_normalizer n 0
    have hhi : Real.exp (v*e.potential (n+1) 0) ≤ Real.exp (v*B)*P := by
      rw [← hnorm]
      change (∫ z, Real.exp (v*e.potential n (0+L z)) ∂μ) ≤ _
      rw [← integral_const_mul]
      refine integral_mono hex (hPi.const_mul _) fun z => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [zero_add]
      have hu := le_abs_self (e.potential n (L z)-e.potential n 0)
      have hb := (le_abs_self (e.potential n 0)).trans (hBj t ht)
      have hh : e.potential n (L z) ≤ B+A*‖z‖ := by linarith only [hlip z,hu,hb]
      nlinarith only [mul_le_mul_of_nonneg_left hh hv.le]
    have hlo : Real.exp (-v*B)*N ≤ Real.exp (v*e.potential (n+1) 0) := by
      rw [← hnorm]
      change _ ≤ ∫ z, Real.exp (v*e.potential n (0+L z)) ∂μ
      rw [← integral_const_mul]
      refine integral_mono (hNi.const_mul _) hex fun z => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [zero_add]
      have hu := neg_le_abs (e.potential n (L z)-e.potential n 0)
      have hb := (neg_le_abs (e.potential n 0)).trans (hBj t ht)
      have hh : -B-A*‖z‖ ≤ e.potential n (L z) := by linarith only [hlip z,hu,hb]
      nlinarith only [mul_le_mul_of_nonneg_left hh hv.le]
    have hmP : Real.log P ≤ v*M := by
      dsimp only [M]
      rw [mul_div_cancel₀ _ hv.ne']
      linarith only [le_abs_self (Real.log P),abs_nonneg (Real.log N)]
    have hmN : -v*M ≤ Real.log N := by
      dsimp only [M]
      have h : v*((|Real.log P|+|Real.log N|)/v) = |Real.log P|+|Real.log N| :=
        mul_div_cancel₀ _ hv.ne'
      rw [neg_mul,h]
      linarith only [neg_le_abs (Real.log N),abs_nonneg (Real.log P)]
    have hexp_hi := hhi
    have hexp_lo := hlo
    rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp] at hexp_hi
    rw [← Real.exp_log hn, ← Real.exp_add, Real.exp_le_exp] at hexp_lo
    change |e.potential (n+1) 0| ≤ B+M
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_of_pos_left hv).mp
      nlinarith only [hexp_lo,hmN]
    · apply (mul_le_mul_iff_of_pos_left hv).mp
      nlinarith only [hexp_hi,hmP]

theorem potential_bound (n : ℕ) :
    ∃ B ≥ 0, ∀ t ∈ s.domain, ∀ H, |s.potential d n (t,H)| ≤ B+‖H‖ := by
  obtain ⟨B,hB,h⟩ := s.potential_zero_bound d n
  refine ⟨B,hB,fun t ht H => ?_⟩
  have hl := ((s.cascade d t).potential_lipschitz n).norm_sub_le H 0
  simp only [sub_zero, Real.norm_eq_abs, NNReal.coe_one, one_mul] at hl
  have hh := abs_add_le (s.potential d n (t,H)-s.potential d n (t,0)) (s.potential d n (t,0))
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add hl (h t ht)).trans_eq (add_comm _ _))

theorem potential_continuous (n : ℕ) : ContinuousOn (s.potential d n) (s.domain ×ˢ univ) := by
  induction n with
  | zero => exact ((d.potential_contDiff_one 0).continuous.comp continuous_snd).continuousOn
  | succ n ih =>
    obtain ⟨A,_,hA⟩ := s.edge_bound n
    obtain ⟨B,_,hB⟩ := s.potential_bound d n
    let v := d.mass n
    have hv : 0 < v := d.mass_pos n
    have hE : ContinuousOn (fun p => Real.exp (v*s.potential d (n+1) p)) (s.domain ×ˢ univ) := by
      have hh := continuousOn_moving_average (s.edge n) (s.edge_continuous n) A hA
        (fun p => Real.exp (v*s.potential d n p)) (Real.continuous_exp.comp_continuousOn (ih.const_mul v))
        (Real.exp (v*B)) v (Real.exp_nonneg _) hv.le
        (fun t ht H => by
          rw [abs_of_nonneg (Real.exp_nonneg _),← Real.exp_add,Real.exp_le_exp]
          have hu := (le_abs_self (s.potential d n (t,H))).trans (hB t ht H)
          nlinarith only [mul_le_mul_of_nonneg_left hu hv.le])
      exact hh.congr fun p _ => ((s.cascade d p.1).edge_normalizer n p.2).symm
    have hlog := hE.log (fun _ _ => (Real.exp_pos _).ne')
    have hh := hlog.div_const v
    simpa only [Real.log_exp,mul_div_cancel_left₀ _ hv.ne'] using hh

omit [Nonempty S] in
theorem bound_fixed (t : ℝ) (n : ℕ) (T : Signed.Tree X n) :
    (s.cascade d t).bound n T = d.bound n T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (T.map ((s.cascade d t).bound n)).prod = (T.map (d.bound n)).prod
    rw [show (s.cascade d t).bound n = d.bound n from funext ih]

abbrev value (n : ℕ) (u : ℝ) (T : Signed.Tree X n) (p : ℝ × FiniteStateField S) : ℝ :=
  (s.cascade d p.1).value n u T p.2

theorem value_growth (n : ℕ) (u : ℝ) (T : Signed.Tree X n) (hu : n = 0 → u = 1) :
    ∃ B ≥ 0, ∀ t ∈ s.domain, ∀ H, |s.value d n u T (t,H)| ≤ B*Real.exp (|u| * ‖H‖) := by
  obtain ⟨B,hB,h⟩ := s.potential_bound d n
  refine ⟨d.bound n T * Real.exp (|u| * B),mul_nonneg (d.bound_nonneg n T) (Real.exp_nonneg _),
    fun t ht H => ?_⟩
  have hc := ((s.cascade d t).value_control n u T hu).2 H
  rw [s.bound_fixed d] at hc
  refine hc.trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (d.bound_nonneg n T)
  apply Real.exp_le_exp.mpr
  rw [← mul_add]
  refine (le_abs_self (u*s.potential d n (t,H))).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h t ht H) (abs_nonneg _)

theorem value_continuous (n : ℕ) (u : ℝ) (T : Signed.Tree X n) (hu : n = 0 → u = 1) :
    ContinuousOn (s.value d n u T) (s.domain ×ˢ univ) := by
  induction n generalizing u with
  | zero => exact (((d.value_control 0 u T hu).1).comp continuous_snd).continuousOn
  | succ n ih =>
    let v := d.mass n
    have hv : n = 0 → v = 1 := fun h => by subst n; exact d.mass_one
    obtain ⟨A,_,hA⟩ := s.edge_bound n
    have hEdge (child : Signed.Tree X n) :
        ContinuousOn (fun p : ℝ × FiniteStateField S =>
          average (s.edge n p.1) (fun H => s.value d n v child (p.1,H)) p.2) (s.domain ×ˢ univ) := by
      obtain ⟨B,hB,h⟩ := s.value_growth d n v child hv
      exact continuousOn_moving_average (s.edge n) (s.edge_continuous n) A hA
        (s.value d n v child) (ih v child hv) B |v| hB (abs_nonneg _) h
    let E (p : ℝ × FiniteStateField S) (child : Signed.Tree X n) :=
      average (s.edge n p.1) (fun H => s.value d n v child (p.1,H)) p.2
    change ContinuousOn (fun p => Signed.node (s.potential d (n+1) p) (E p) v u T)
      (s.domain ×ˢ univ)
    clear hu ih hv
    induction T using Multiset.induction_on generalizing u with
    | empty =>
      simp only [Signed.node_empty]
      exact Real.continuous_exp.comp_continuousOn ((s.potential_continuous d _).const_mul u)
    | cons child T ih =>
      simp only [Signed.node_cons]
      exact (hEdge child).mul (ih (u-v))

theorem sum_control (n : ℕ) (u : ℝ) (hu : n = 0 → u = 1)
    {L : Signed.SumFn (Signed.Tree X n)} (hL : Signed.FiniteSum L) :
    ContinuousOn (fun p => L (fun T => s.value d n u T p)) (s.domain ×ˢ univ) ∧
      ∃ B ≥ 0, ∀ t ∈ s.domain, ∀ H, |L (fun T => s.value d n u T (t,H))| ≤ B*Real.exp (|u| * ‖H‖) := by
  induction hL with
  | point T => exact ⟨s.value_continuous d n u T hu,s.value_growth d n u T hu⟩
  | scale r _ ih =>
    obtain ⟨hc,B,hB,h⟩ := ih
    refine ⟨hc.const_mul r,|r| * B,mul_nonneg (abs_nonneg _) hB,fun t ht H => ?_⟩
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t ht H) (abs_nonneg _)
  | plus _ _ ih jk =>
    obtain ⟨hc,B,hB,h⟩ := ih
    obtain ⟨hd,C,hC,k⟩ := jk
    exact ⟨hc.add hd,B+C,add_nonneg hB hC,fun t ht H =>
      (abs_add_le _ _).trans ((add_le_add (h t ht H) (k t ht H)).trans_eq (add_mul _ _ _).symm)⟩

end Schedule
end
end SKSharp.Heat
