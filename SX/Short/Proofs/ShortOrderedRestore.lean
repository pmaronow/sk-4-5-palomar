module
public import SX.Short.Statements.OrderedHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

private theorem clip_cont_aux (H : ℝ) : Continuous (SKUpper.clip H) := by
  unfold SKUpper.clip
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem expSelf_meas_aux (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)).measurable

private theorem centered_meas_aux (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (σ τ : Configuration D.N) :
    Measurable (fun q : Level => UpperFlank.centeredPairClipAt D H q σ τ) := by
  unfold UpperFlank.centeredPairClipAt
  exact ((clip_cont_aux H).measurable.comp
    (measurable_const.sub (expSelf_meas_aux D))).sub
    (UpperFlank.clipMeanAt_measurable D hρ H)

private theorem clip_coord_meas_aux (D : Trial) (hρ : 0 < D.ρ) (H : ℝ)
    (w : SKSharp.JointName 1 → Configuration D.N) :
    Measurable (fun z : Level × Level => SKSharp.shortTieClip D H z.2 w / H) := by
  unfold SKSharp.shortTieClip
  exact ((centered_meas_aux D hρ H _ _).comp measurable_snd).div_const H

private theorem G_meas_aux (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) :
    Measurable (fun z : Level × Level =>
      fun w : SKSharp.JointName 1 → Configuration D.N => SKSharp.shortTieClip D H z.2 w / H) :=
  Measurable.of_eval (fun w => clip_coord_meas_aux D hρ H w)

private theorem end_meas_aux (b : Bool) :
    Measurable (fun z : Level × Level => SKSharp.shortOrderedEnd b z) := by
  cases b
  · exact measurable_snd
  · exact measurable_fst

private theorem vec1_meas_aux :
    Measurable (fun z : Level × Level => (![z.2] : Fin 1 → Level)) := by
  refine Measurable.of_eval (fun i => ?_)
  fin_cases i
  exact measurable_snd

private theorem phi_meas_aux (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (b : Bool) :
    Measurable (fun z : Level × Level =>
      (((![z.2] : Fin 1 → Level), SKSharp.shortOrderedEnd b z),
        fun w : SKSharp.JointName 1 → Configuration D.N => SKSharp.shortTieClip D H z.2 w / H)) :=
  (vec1_meas_aux.prodMk (end_meas_aux b)).prodMk (G_meas_aux D hρ H)

private theorem measurableSet_joint_pred_aux {j : ℕ} (U : Set Level) (hU : MeasurableSet U) :
    MeasurableSet {x : SKSharp.JointTimes j |
      (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧ ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ U} := by
  have hcoord : ∀ i : Fin j, MeasurableSet {x : SKSharp.JointTimes j | x.1 i ∈ U} := fun i =>
    hU.preimage ((measurable_pi_apply i).comp measurable_fst)
  have hlast : MeasurableSet {x : SKSharp.JointTimes j | x.2 ∈ U} := hU.preimage measurable_snd
  have hpair : ∀ i k : Fin j, MeasurableSet {x : SKSharp.JointTimes j | i < k → x.1 i ≤ x.1 k} := by
    intro i k
    by_cases h : i < k
    · simp only [h, true_implies]
      exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_fst)
    · simp only [h, false_implies]
      exact MeasurableSet.univ
  have hfrom : ∀ i : Fin j, MeasurableSet {x : SKSharp.JointTimes j | x.1 i ≤ x.2} := fun i =>
    measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  have hA : ∀ x : SKSharp.JointTimes j,
      (∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ U) ↔ ((∀ i : Fin j, x.1 i ∈ U) ∧ x.2 ∈ U) := by
    intro x
    simp only [List.forall_mem_append, List.forall_mem_ofFn_iff, List.mem_singleton, forall_eq]
  have hB : ∀ x : SKSharp.JointTimes j,
      (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ↔
        ((∀ i k : Fin j, i < k → x.1 i ≤ x.1 k) ∧ ∀ i : Fin j, x.1 i ≤ x.2) := by
    intro x
    simp only [List.pairwise_append, List.pairwise_ofFn, List.pairwise_singleton,
      List.forall_mem_ofFn_iff, List.mem_singleton, forall_eq, true_and]
  have e : {x : SKSharp.JointTimes j |
      (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧ ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ U}
      = ((⋂ i : Fin j, ⋂ k : Fin j, {x : SKSharp.JointTimes j | i < k → x.1 i ≤ x.1 k})
        ∩ (⋂ i : Fin j, {x : SKSharp.JointTimes j | x.1 i ≤ x.2}))
        ∩ ((⋂ i : Fin j, {x : SKSharp.JointTimes j | x.1 i ∈ U}) ∩
          {x : SKSharp.JointTimes j | x.2 ∈ U}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hA x, hB x]
  rw [e]
  exact (((MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => hpair i k).inter
    (MeasurableSet.iInter fun i => hfrom i)).inter
    ((MeasurableSet.iInter hcoord).inter hlast))

private theorem measurableSet_domain_one_aux (D : Trial) :
    MeasurableSet (jointDomain D 1 (· ≤ ·) ×ˢ (univ : Set (SKSharp.JointTest 1 D.N))) := by
  have hdom : MeasurableSet (jointDomain D 1 (· ≤ ·)) := by
    dsimp only [jointDomain]
    refine measurableSet_joint_pred_aux _ ?_
    apply MeasurableSet.inter
    · exact isOpen_Ioo.measurableSet
    · exact (MeasureTheory.Measure.isClosed_support).measurableSet
  exact hdom.prod MeasurableSet.univ

private theorem time_mem_aux (D : Trial) (b : Bool) (z : Level × Level)
    (h2 : z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hE : SKSharp.shortOrderedEnd b z ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hle : z.2 ≤ SKSharp.shortOrderedEnd b z) :
    ((![z.2] : Fin 1 → Level), SKSharp.shortOrderedEnd b z) ∈ jointDomain D 1 (· ≤ ·) := by
  show (List.ofFn (![z.2] : Fin 1 → Level) ++ [SKSharp.shortOrderedEnd b z]).Pairwise (· ≤ ·) ∧
    ∀ p ∈ List.ofFn (![z.2] : Fin 1 → Level) ++ [SKSharp.shortOrderedEnd b z],
      p ∈ Ioo (0:Level) 1 ∩ freeSupport D
  constructor
  · simp [List.ofFn_succ, hle]
  · intro p hp
    simp only [List.ofFn_succ, List.ofFn_zero, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h2
    · exact hE

private theorem rA_le_aux (r A : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h : A ≤ r ^ (-(7/20:ℝ))) : r * A ≤ 1 := by
  have h1 : r * A ≤ r * r ^ (-(7/20:ℝ)) := mul_le_mul_of_nonneg_left h hr0.le
  have h2 : r * r ^ (-(7/20:ℝ)) = r ^ (1 + -(7/20:ℝ)) := by
    rw [Real.rpow_add hr0, Real.rpow_one]
  have h3 : r ^ (1 + -(7/20:ℝ)) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  linarith

private theorem clock_nonneg_aux (N : ℕ) (β ρ : ℝ) (hρ : 0 < ρ) : 0 ≤ clockMass N β ρ := by
  unfold clockMass fieldSpeed
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ.le)

private theorem iv_nonneg_aux (D : Trial) (η : Measure Level) : 0 ≤ integratedVariance D η := by
  unfold integratedVariance
  exact integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _

private theorem restore_numeric (K L A r v H M IV b0 : ℝ) (hK : 2 ≤ K) (hL : 1 ≤ L)
    (hA : 1 ≤ A) (hr0 : 0 < r) (hr1 : r ≤ 1) (hrA : r * A ≤ 1) (hv : v ≤ 1)
    (hH : H = r * A ^ (1/250:ℝ)) (hM : 0 ≤ M) (hIV : 0 ≤ IV) (hb0 : 0 ≤ b0) :
    2 * v * (H * (K * r ^ (1/50:ℝ) / M + K * r ^ 4)) ≤
      (K * L) ^ 40 * (r ^ 4 * A ^ (-(3/100:ℝ)) + b0 * H * IV + H / M) := by
  subst hH
  have hA0 : 0 < A := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hKL : 1 ≤ K * L := by nlinarith
  have hT0 : 0 ≤ (K * L) ^ 40 := pow_nonneg (by linarith) _
  have hp0 : 0 ≤ r ^ (1/50:ℝ) := Real.rpow_nonneg hr0.le _
  have hp1 : r ^ (1/50:ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  have hs0 : 0 ≤ A ^ (1/250:ℝ) := Real.rpow_nonneg hA0.le _
  have ht0 : 0 < A ^ (3/100:ℝ) := Real.rpow_pos_of_pos hA0 _
  have hq : A ^ (-(3/100:ℝ)) * A ^ (3/100:ℝ) = 1 := by
    rw [Real.rpow_neg hA0.le, inv_mul_cancel₀ ht0.ne']
  have hq0 : 0 ≤ A ^ (-(3/100:ℝ)) := Real.rpow_nonneg hA0.le _
  have hst : A ^ (1/250:ℝ) * A ^ (3/100:ℝ) ≤ A := by
    rw [← Real.rpow_add hA0]
    calc A ^ ((1/250:ℝ) + 3/100) ≤ A ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A := Real.rpow_one A
  have hT : 2 * K ≤ (K * L) ^ 40 := by
    have h1 : K ≤ K * L := le_mul_of_one_le_right hK0 hL
    have h2 : K * K ≤ (K * L) * (K * L) := mul_le_mul h1 h1 hK0 (by linarith)
    have h3 : (K * L) ^ 2 ≤ (K * L) ^ 40 := by
      calc (K * L) ^ 2 ≤ (K * L) ^ 2 * (K * L) ^ 38 :=
            le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hKL)
        _ = (K * L) ^ 40 := by ring
    nlinarith
  have hvKp : 2 * v * K * r ^ (1/50:ℝ) ≤ (K * L) ^ 40 := by
    have hKp0 : 0 ≤ K * r ^ (1/50:ℝ) := mul_nonneg hK0 hp0
    have e1 : v * (K * r ^ (1/50:ℝ)) ≤ K * r ^ (1/50:ℝ) := mul_le_of_le_one_left hKp0 hv
    have e2 : K * r ^ (1/50:ℝ) ≤ K := mul_le_of_le_one_right hK0 hp1
    nlinarith
  have hrsKt0 : 0 ≤ r * A ^ (1/250:ℝ) * K * A ^ (3/100:ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hr0.le hs0) hK0) ht0.le
  have hV2 : 2 * v * (r * A ^ (1/250:ℝ) * K * A ^ (3/100:ℝ)) ≤ (K * L) ^ 40 := by
    have e1 : 2 * v * (r * A ^ (1/250:ℝ) * K * A ^ (3/100:ℝ))
        ≤ 2 * (r * A ^ (1/250:ℝ) * K * A ^ (3/100:ℝ)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hv) hrsKt0]
    have e2 : 2 * (r * A ^ (1/250:ℝ) * K * A ^ (3/100:ℝ))
        = 2 * K * r * (A ^ (1/250:ℝ) * A ^ (3/100:ℝ)) := by ring
    have e3 : 2 * K * r * (A ^ (1/250:ℝ) * A ^ (3/100:ℝ)) ≤ 2 * K * r * A :=
      mul_le_mul_of_nonneg_left hst (mul_nonneg (mul_nonneg (by norm_num) hK0) hr0.le)
    have e4 : 2 * K * r * A ≤ 2 * K := by
      have h := mul_le_mul_of_nonneg_left hrA (by linarith : (0:ℝ) ≤ 2 * K)
      nlinarith [h]
    linarith
  have hmain : 2 * v * (r * A ^ (1/250:ℝ) * K) ≤ A ^ (-(3/100:ℝ)) * (K * L) ^ 40 := by
    have h1 : 2 * v * (r * A ^ (1/250:ℝ) * K)
        = A ^ (-(3/100:ℝ)) * (2 * v * (r * A ^ (1/250:ℝ) * K * A ^ (3/100:ℝ))) := by
      linear_combination (-(2 * v * (r * A ^ (1/250:ℝ) * K))) * hq
    rw [h1]
    exact mul_le_mul_of_nonneg_left hV2 hq0
  have hLH : 0 ≤ r * A ^ (1/250:ℝ) := mul_nonneg hr0.le hs0
  have hHM : 0 ≤ r * A ^ (1/250:ℝ) / M := div_nonneg hLH hM
  have hL1 : (r * A ^ (1/250:ℝ) / M) * (2 * v * K * r ^ (1/50:ℝ))
      ≤ (r * A ^ (1/250:ℝ) / M) * (K * L) ^ 40 :=
    mul_le_mul_of_nonneg_left hvKp hHM
  have hL2 : r ^ 4 * (2 * v * (r * A ^ (1/250:ℝ) * K))
      ≤ r ^ 4 * (A ^ (-(3/100:ℝ)) * (K * L) ^ 40) :=
    mul_le_mul_of_nonneg_left hmain (by positivity)
  have hL3 : 0 ≤ (K * L) ^ 40 * (b0 * (r * A ^ (1/250:ℝ)) * IV) :=
    mul_nonneg hT0 (mul_nonneg (mul_nonneg hb0 hLH) hIV)
  have eqL : 2 * v * (r * A ^ (1/250:ℝ) * (K * r ^ (1/50:ℝ) / M + K * r ^ 4))
      = (r * A ^ (1/250:ℝ) / M) * (2 * v * K * r ^ (1/50:ℝ))
        + r ^ 4 * (2 * v * (r * A ^ (1/250:ℝ) * K)) := by ring
  have eqR : (K * L) ^ 40 * (r ^ 4 * A ^ (-(3/100:ℝ)) + b0 * (r * A ^ (1/250:ℝ)) * IV
        + r * A ^ (1/250:ℝ) / M)
      = r ^ 4 * (A ^ (-(3/100:ℝ)) * (K * L) ^ 40)
        + (K * L) ^ 40 * (b0 * (r * A ^ (1/250:ℝ)) * IV)
        + (r * A ^ (1/250:ℝ) / M) * (K * L) ^ 40 := by ring
  linarith [eqL, eqR, hL1, hL2, hL3]

private theorem restore_core {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hG : d.Good k) (hS : d.Sites k) (hSc : d.Scaled) : d.Ends d.rest k := by
  intro b
  have hgeo := hG.geom
  have : IsFiniteMeasure d.χ := hgeo.finite
  have hρ : 0 < d.D.ρ := d.f.ht.1

  have hN : d.x.D.N = n := d.x.time.1
  have hn : 0 < d.x.D.N := by
    have := d.x.size
    omega
  have hr0 : 0 < d.x.r := SKSharp.radius_pos hn
  have hr1 : d.x.r ≤ 1 := SKSharp.radius_le hn
  have hA1 : 1 ≤ d.x.A := d.x.one
  have hH0 : 0 ≤ d.H := by
    show 0 ≤ d.x.r * d.x.A ^ (1/250:ℝ)
    exact mul_nonneg hr0.le (Real.rpow_nonneg (by linarith) _)
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hM : 0 ≤ d.x.M := clock_nonneg_aux _ _ _ hρ
  obtain ⟨-, hTc, -, -, -, hAg, -⟩ := d.f.ready 0
  have hTc1 : ContinuousOn (d.f.T.terms 1)
      (jointDomain d.D 1 (· ≤ ·) ×ˢ (univ : Set (SKSharp.JointTest 1 d.D.N))) := hTc

  obtain ⟨-, hact, hhist⟩ := d.pair
  have hdom : d.χ ≤ d.π := hhist.dominated
  have hpairAE : ∀ᵐ z ∂d.χ, z.2 < z.1 := ae_mono hdom (hact.pair.mono fun z hz => hz.1)
  have hcar : ∀ᵐ q ∂d.x.η, q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D :=
    hgeo.carrier.mono fun q hq => hq.1
  have hz2 : ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    have hsnd : d.χ.map Prod.snd ≤ d.x.η :=
      (Measure.map_mono hdom measurable_snd).trans hact.earlier
    exact ae_of_ae_map measurable_snd.aemeasurable (ae_mono hsnd hcar)
  have hend : ∀ c : Bool, ∀ᵐ z ∂d.χ,
      SKSharp.shortOrderedEnd c z ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := fun c =>
    ae_of_ae_map (end_meas_aux c).aemeasurable (ae_mono (hgeo.dom c) hcar)
  have hmem : ∀ᵐ z ∂d.χ,
      ((![z.2] : Fin 1 → Level), SKSharp.shortOrderedEnd b z) ∈ jointDomain d.D 1 (· ≤ ·) := by
    filter_upwards [hz2, hend b, hpairAE] with z h2 hE hlt
    apply time_mem_aux d.D b z h2 hE
    cases b
    · exact le_rfl
    · exact hlt.le

  have hΨc : ContinuousOn
      (fun p : SKSharp.JointTimes 1 × SKSharp.JointTest 1 d.D.N =>
        ∑ i : Fin 8, d.H * d.f.T.terms 1 p i)
      (jointDomain d.D 1 (· ≤ ·) ×ˢ (univ : Set (SKSharp.JointTest 1 d.D.N))) := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn hTc1)
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : SKSharp.JointTimes 1 × SKSharp.JointTest 1 d.D.N → ℝ,
      Ψ = (jointDomain d.D 1 (· ≤ ·) ×ˢ (univ : Set (SKSharp.JointTest 1 d.D.N))).piecewise
        (fun p : SKSharp.JointTimes 1 × SKSharp.JointTest 1 d.D.N =>
          ∑ i : Fin 8, d.H * d.f.T.terms 1 p i) (fun _ => (0:ℝ)) := ⟨_, rfl⟩
  have hΨm : Measurable Ψ := by
    rw [hΨdef]
    exact ContinuousOn.measurable_piecewise hΨc continuousOn_const (measurableSet_domain_one_aux d.D)
  have hΦm := phi_meas_aux d.D hρ d.H b
  have hXm' := (UpperFlank.clippedCovarianceAt_measurable d.D hρ d.H).comp
    ((end_meas_aux b).prodMk measurable_snd)
  have hXm : Measurable (fun z : Level × Level => d.X b z) := hXm'
  have hgm := hXm.sub (hΨm.comp hΦm)

  have hrest_eq : ∀ᵐ z ∂d.χ, d.rest b z = d.X b z -
      Ψ (((![z.2] : Fin 1 → Level), SKSharp.shortOrderedEnd b z),
        fun w => SKSharp.shortTieClip d.D d.H z.2 w / d.H) := by
    filter_upwards [hSc b, hmem] with z hz hm
    obtain ⟨-, hR⟩ := hz
    have hmemS := Set.mk_mem_prod hm
      (Set.mem_univ (fun w : SKSharp.JointName 1 → Configuration d.D.N =>
        SKSharp.shortTieClip d.D d.H z.2 w / d.H))
    rw [hΨdef, Set.piecewise_eq_of_mem _ _ _ hmemS]
    show d.X b z - ∑ i, d.R i b z = _
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hR i)

  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = d.H *
      ((k:ℝ) * d.x.r ^ (1/50:ℝ) / d.x.M + (k:ℝ) * d.x.r ^ 4) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact mul_nonneg hH0 (add_nonneg
      (div_nonneg (mul_nonneg hk0 (Real.rpow_nonneg hr0.le _)) hM)
      (mul_nonneg hk0 (pow_nonneg hr0.le 4)))
  have hbd : ∀ᵐ z ∂d.χ, ‖d.rest b z‖ ≤ C := by
    filter_upwards [hS b, hSc b] with z hsz hsc
    obtain ⟨-, -, -, -, -, hP⟩ := hsz
    obtain ⟨hX, hR⟩ := hsc
    have hb := hP (d.f.T.terms 1) hTc1 (fun y hy g => (hAg y hy g).1)
    have hrest : d.rest b z = d.X b z - ∑ i, d.R i b z := rfl
    rw [hrest, hX, Finset.sum_congr rfl (fun i _ => hR i), ← Finset.mul_sum, ← mul_sub,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hH0, hCdef]
    exact mul_le_mul_of_nonneg_left hb hH0
  have hbd' : ∀ᵐ z ∂d.χ, |d.rest b z| ≤ C :=
    hbd.mono fun z hz => by rwa [Real.norm_eq_abs] at hz
  have hAE : AEStronglyMeasurable (d.rest b) d.χ :=
    hgm.aestronglyMeasurable.congr (hrest_eq.mono fun z hz => hz.symm)
  have hint : Integrable (d.rest b) d.χ := Integrable.of_bound hAE C hbd
  refine ⟨hint, ?_⟩

  have hsmall : d.χ.real univ ≤ 2 * d.x.v := hgeo.small
  have hcalc : UpperFlank.listAbs d.χ (d.rest b) ≤ 2 * d.x.v * C := by
    unfold UpperFlank.listAbs
    calc ∫ z, |d.rest b z| ∂d.χ ≤ ∫ _z, C ∂d.χ :=
          integral_mono_ae hint.abs (integrable_const C) hbd'
      _ = d.χ.real univ * C := by rw [integral_const, smul_eq_mul]
      _ ≤ 2 * d.x.v * C := mul_le_mul_of_nonneg_right hsmall hC0

  have hrn : d.x.r = SKSharp.radius n := by
    show SKSharp.radius d.x.D.N = SKSharp.radius n
    rw [hN]
  have hcap' : d.x.A ≤ d.x.r ^ (-(7/20:ℝ)) := by
    rw [hrn]
    exact d.x.cap
  have hL1 : 1 ≤ d.L := by
    have : 0 ≤ Real.log d.x.A := Real.log_nonneg hA1
    show (1:ℝ) ≤ 1 + Real.log d.x.A
    linarith
  have hK : (2:ℝ) ≤ k := by
    have : (100000:ℝ) ≤ k := by exact_mod_cast hgeo.large
    linarith
  have hb0 : 0 ≤ d.x.b₀ := by
    show 0 ≤ d.x.r * d.x.A ^ (49/50:ℝ)
    exact mul_nonneg hr0.le (Real.rpow_nonneg (by linarith) _)
  have hIV : 0 ≤ integratedVariance d.D d.x.η := iv_nonneg_aux d.D d.x.η
  have hnum := restore_numeric (k:ℝ) d.L d.x.A d.x.r d.x.v d.H d.x.M
    (integratedVariance d.D d.x.η) d.x.b₀ hK hL1 hA1 hr0 hr1
    (rA_le_aux d.x.r d.x.A hr0 hr1 hcap') d.x.band rfl hM hIV hb0
  refine hcalc.trans ?_
  subst hCdef
  exact hnum

public theorem ShortOrderedRestore : SKSharp.ShortOrderedRestoreStatement := by
  unfold SKSharp.ShortOrderedRestoreStatement SKSharp.ShortOrderedAlong
  intro s
  refine Filter.Eventually.of_forall (fun k => Filter.Eventually.of_forall (fun n d hk => ?_))
  exact fun hG hS hSc => restore_core d k hG hS hSc

end SKSharp.Short.Proofs
