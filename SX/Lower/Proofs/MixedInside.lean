module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open SKSharp.Low SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.CompactShape
  MeasureTheory Set Filter
open scoped Classical ENNReal

variable {P : Parameters}

private lemma mix_price_three_le (n c : ℕ) :
    3 * Sides.price n c ≤ Sides.price n (c + 2) := by
  unfold Sides.price
  let m := (n + 1) ^ 2
  have hm : 1 ≤ m := by
    dsimp [m]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero _))
  have hexp : (c + 2) * m = c * m + 2 * m := Nat.add_mul c 2 m
  have hgap : 2 ≤ 2 * m := Nat.mul_le_mul_left 2 hm
  have hpow : (2:ℝ)^2 ≤ (2:ℝ)^(2*m) := pow_le_pow_right₀ (by norm_num) hgap
  have hpow' : 4 ≤ (2:ℝ)^(2*m) := by norm_num at hpow ⊢; exact hpow
  rw [hexp, pow_add]
  have hp : 0 < (2:ℝ)^(c*m) := by positivity
  calc
    3 * (2:ℝ)^(c*m) ≤ 4 * (2:ℝ)^(c*m) := by nlinarith
    _ ≤ (2:ℝ)^(c*m) * (2:ℝ)^(2*m) := by
      calc
        4 * (2:ℝ)^(c*m) = (2:ℝ)^(c*m) * 4 := by ring
        _ ≤ (2:ℝ)^(c*m) * (2:ℝ)^(2*m) := mul_le_mul_of_nonneg_left hpow' hp.le
    _ = (2:ℝ)^(c*m) * (2:ℝ)^(2*m) := rfl

private lemma mix_phys_nonneg (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ SKUpper.physicalThermalSquare D q :=
  (SKSharp.Energy.physicalThermalSquare_mem D q).1

private lemma mixVariance_nonneg (X : Sample P) (s : History.Word) (e : Bool) (x : ℝ) :
    0 ≤ X.mixVariance s e x := by
  unfold Sample.mixVariance
  apply integral_nonneg
  intro ω
  apply mul_nonneg
  · unfold Sample.sidePower SKSharp.jointSideAverage
    exact integral_nonneg fun y => pow_nonneg (abs_nonneg _) _
  · unfold SKSharp.Energy.drawThermal
    exact integral_nonneg fun z => sq_nonneg _

private lemma mixLocal_nonneg (X : Sample P) (s : History.Word) (e : Bool) (x : ℝ) :
    0 ≤ X.mixLocal s e x := by
  unfold Sample.mixLocal
  apply add_nonneg
  · exact add_nonneg (mixVariance_nonneg X s e x)
      (mix_phys_nonneg X.D (X.mark s e x))
  · exact Finset.sum_nonneg fun i _ => mix_phys_nonneg X.D (X.past s x i)

private lemma mixReserve_nonneg (X : Sample P) (g : ℕ) : 0 ≤ X.mixReserve g := by
  unfold Sample.mixReserve
  have hr : 0 ≤ X.r := (SKSharp.radius_pos (by have := X.hn; omega)).le
  exact mul_nonneg (by positivity) (pow_nonneg hr _)

private lemma mixAllowance_nonneg (X : Sample P) (g : ℕ) (s : History.Word)
    (e : Bool) (x : ℝ) : 0 ≤ X.mixAllowance g s e x := by
  unfold Sample.mixAllowance
  exact add_nonneg (mixLocal_nonneg X s e x) (mixReserve_nonneg X g)

private lemma mix_local_controls_origin (X : Sample P) (s : History.Word) (e : Bool) (x : ℝ)
    {z : SKUpper.Level} (hz : z = X.mark s e x ∨ ∃ i, z = X.past s x i) :
    X.mixVariance s e x + SKUpper.physicalThermalSquare X.D z ≤ X.mixLocal s e x := by
  have hA : 0 ≤ X.mixVariance s e x := mixVariance_nonneg X s e x
  have hM : 0 ≤ SKUpper.physicalThermalSquare X.D (X.mark s e x) :=
    mix_phys_nonneg X.D (X.mark s e x)
  have hsum : 0 ≤ ∑ i, SKUpper.physicalThermalSquare X.D (X.past s x i) :=
    Finset.sum_nonneg fun i _ => mix_phys_nonneg X.D (X.past s x i)
  unfold Sample.mixLocal
  rcases hz with rfl | ⟨i, rfl⟩
  · linarith
  · have hi : SKUpper.physicalThermalSquare X.D (X.past s x i) ≤
        ∑ j, SKUpper.physicalThermalSquare X.D (X.past s x j) :=
      Finset.single_le_sum (fun j _ => mix_phys_nonneg X.D (X.past s x j)) (Finset.mem_univ i)
    linarith

private lemma mix_cost_controls_origin (X : Sample P) (g : ℕ) (s : History.Word)
    (e : Bool) (x a : ℝ) {z : SKUpper.Level}
    (hz : z = X.mark s e x ∨ ∃ i, z = X.past s x i) :
    X.mixVariance s e x +
      (if (z : ℝ) < a / 2 then X.mixReserve g else SKUpper.physicalThermalSquare X.D z) ≤
        X.mixAllowance g s e x := by
  by_cases hsmall : (z : ℝ) < a / 2
  · simp [hsmall]
    unfold Sample.mixAllowance
    have hA : X.mixVariance s e x ≤ X.mixLocal s e x := by
      unfold Sample.mixLocal
      linarith [mix_phys_nonneg X.D (X.mark s e x),
        Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => mix_phys_nonneg X.D (X.past s x i))]
    linarith [mixReserve_nonneg X g]
  · simp [hsmall]
    unfold Sample.mixAllowance
    have h := mix_local_controls_origin X s e x hz
    linarith [mixReserve_nonneg X g]

mutual
  private theorem mix_share_self_tree {α : Type} (a : α) (T : CompactTree α)
      (h : a ∈ T.labels) : T.shareLeaf a a := by
    cases T with
    | leaf A => exact ⟨h, h⟩
    | fork q cs =>
      exact mix_share_self_forest a cs h
  termination_by structural T

  private theorem mix_share_self_forest {α : Type} (a : α) (cs : CompactForest α)
      (h : a ∈ CompactTree.forestLabels cs) : CompactTree.shareLeafForest a a cs := by
    cases cs with
    | nil =>
      change a ∈ (0 : Multiset α) at h
      exact False.elim (Multiset.notMem_zero a h)
    | cons T ts =>
      change a ∈ T.labels + CompactTree.forestLabels ts at h
      rcases Multiset.mem_add.mp h with hT | hts
      · exact Or.inl (mix_share_self_tree a T hT)
      · exact Or.inr (mix_share_self_forest a ts hts)
  termination_by structural cs
end

private theorem mix_integral_remainder_bound
    {ν : Measure SKUpper.Level} [IsFiniteMeasure ν] {S : Set SKUpper.Level}
    {phys r : SKUpper.Level → ℝ} {A R K : ℝ}
    (hS : MeasurableSet S) (hMass : ν.real Set.univ ≤ 1)
    (hPhys : Integrable phys ν) (hTail : (∫ z, phys z ∂(ν.restrict S)) ≤ R)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hK : 0 ≤ K) (hRemainder : Integrable r ν)
    (hbound : ∀ᵐ z ∂ν,
      ‖r z‖ ≤ K * (A + S.indicator phys z + Sᶜ.indicator (fun _ => R) z)) :
    |∫ z, r z ∂ν| ≤ K * (A + 2 * R) := by
  have hPhysS : Integrable (S.indicator phys) ν :=
    (integrable_indicator_iff hS).2 hPhys.restrict
  have hConstS : Integrable (Sᶜ.indicator (fun _ : SKUpper.Level => R)) ν :=
    (integrable_indicator_iff hS.compl).2 (integrable_const R).restrict
  have hMajorant : Integrable (fun z => K *
      (A + S.indicator phys z + Sᶜ.indicator (fun _ => R) z)) ν := by
    exact (integrable_const A).add hPhysS |>.add hConstS |>.const_mul K
  have hnorm := norm_integral_le_integral_norm (μ := ν) r
  rw [Real.norm_eq_abs] at hnorm
  have hmono : (∫ z, ‖r z‖ ∂ν) ≤
      ∫ z, K * (A + S.indicator phys z + Sᶜ.indicator (fun _ => R) z) ∂ν :=
    integral_mono_ae hRemainder.norm hMajorant hbound
  have hPhysEq : (∫ z, S.indicator phys z ∂ν) = ∫ z, phys z ∂(ν.restrict S) := by
    rw [integral_indicator hS]
  have hConstEq : (∫ z, Sᶜ.indicator (fun _ : SKUpper.Level => R) z ∂ν) =
      R * ν.real Sᶜ := by
    rw [integral_indicator_const _ hS.compl, smul_eq_mul, mul_comm]
  have hSComp : ν.real Sᶜ ≤ 1 :=
    (measureReal_mono (subset_univ Sᶜ)).trans hMass
  have hmass0 : 0 ≤ ν.real Set.univ := measureReal_nonneg
  have hSComp0 : 0 ≤ ν.real Sᶜ := measureReal_nonneg
  have hbase : (∫ z, A + S.indicator phys z +
      Sᶜ.indicator (fun _ => R) z ∂ν) ≤ A + 2 * R := by
    have e1 : (∫ z, A + S.indicator phys z + Sᶜ.indicator (fun _ => R) z ∂ν) =
        (∫ z, A + S.indicator phys z ∂ν) + ∫ z, Sᶜ.indicator (fun _ => R) z ∂ν :=
      integral_add (f := fun z => A + S.indicator phys z) ((integrable_const A).add hPhysS) hConstS
    have e2 : (∫ z, A + S.indicator phys z ∂ν) = (∫ _z, A ∂ν) + ∫ z, S.indicator phys z ∂ν :=
      integral_add (f := fun _ => A) (integrable_const A) hPhysS
    rw [e1, e2, integral_const, smul_eq_mul, mul_comm _ A]
    rw [hPhysEq, hConstEq]
    calc
      A * ν.real Set.univ + (∫ z, phys z ∂ν.restrict S) + R * ν.real Sᶜ
          ≤ A + R + R := by
            have hA' : A * ν.real Set.univ ≤ A := by nlinarith
            have hR' : R * ν.real Sᶜ ≤ R := by nlinarith
            have htail' : (∫ z, phys z ∂ν.restrict S) ≤ R := hTail
            linarith
      _ = A + 2 * R := by ring
  have hKint : (∫ z, K * (A + S.indicator phys z +
      Sᶜ.indicator (fun _ => R) z) ∂ν) =
      K * ∫ z, A + S.indicator phys z + Sᶜ.indicator (fun _ => R) z ∂ν := by
    rw [integral_const_mul]
  calc
    |∫ z, r z ∂ν| ≤ ∫ z, ‖r z‖ ∂ν := hnorm
    _ ≤ ∫ z, K * (A + S.indicator phys z + Sᶜ.indicator (fun _ => R) z) ∂ν := hmono
    _ = K * ∫ z, A + S.indicator phys z + Sᶜ.indicator (fun _ => R) z ∂ν := hKint
    _ ≤ K * (A + 2 * R) := mul_le_mul_of_nonneg_left hbase hK

private theorem mix_live_focus {P : Parameters} {c : ℕ} (X : Sample P)
    (hD : X.MixPanelData c) (s : History.Word) (B : MixRow X s) (C : MixPanel B)
    (σ : Times) (hc : C.clean σ) (hnz : C.term σ ≠ 0) : Nonempty (MixFocus C σ) := by
  let a : MixName s := .inl (mixMoving s false)
  have hLive : C.live σ := ⟨hc, hnz⟩
  have hvalid := (hD s B C).2.2.2 σ hLive
  have hroot : a ∈ B.root.labels := by
    have hh : (Sum.inl (mixMoving s false) : MixName s) ∈
        (Placement.combTree (Sum.inl (mixMoving s false)) (Sum.inl (mixMoving s true)) B.q
          (if B.aug then jointAugment (jointPast (X.past s B.x)) (X.mark s B.e B.x)
           else renameObservations (SKSharp.Heat.Sites.renameObserved (jointInclusion (JointName s.length)))
             (jointPast (X.past s B.x)))).labels := by
      rw [Placement.comb_labels]
      simp
    simpa [a, MixRow.root, Sample.mixRoot] using hh
  have hnames := Placement.route_names C.mem
  have ha : a ∈ C.R.tree.labels := by
    rw [hnames, C.fresh]
    exact Multiset.mem_add.mpr (Or.inr hroot)
  have haTree : a ∈ (C.tree σ).labels := by
    rw [MixPanel.tree, CompactTree.retime_labels]
    exact ha
  obtain ⟨F, hfocus, _, _, _⟩ :=
    (C.tree σ).focus_of_nodup a hvalid.unique haTree
  have hself : (C.tree σ).shareLeaf a a := mix_share_self_tree a (C.tree σ) haTree
  have hlevel : (C.tree σ).sharedLevel a a = 1 :=
    CompactTree.sharedLevel_eq_one_of_share a a (C.tree σ) hvalid.unique hself
  refine ⟨⟨hLive, a, F.1, F.2, hfocus, ?_⟩⟩
  change B.p ≤ (C.tree σ).sharedLevel a (.inl (mixMoving s false))
  rw [show a = .inl (mixMoving s false) from rfl, hlevel]
  exact B.p.property.2

private theorem mix_bridge_exists {g : ℕ} (X : Sample P) (hSel : X.MixSelect)
    (hTrim : X.MixTrim) (hPath : X.MixPath g) (s : History.Word) (B : MixRow X s)
    (C : MixPanel B) (hp : C.pivot ∈ C.R.freeSlots) (τ : Times) :
    ∃ β : SKUpper.Level → ℝ,
      (∀ z : SKUpper.Level, B.p < z → C.live (Function.update τ C.pivot z) →
        ∃ F : MixFocus C (Function.update τ C.pivot z), F.Late ∧ F.bridge = β) ∧
      ∀ (f : SKUpper.Level → ℝ) (K : ℝ), Measurable f → 0 ≤ K → (∀ z, |f z| ≤ K) →
        Integrable (fun z => f z * β z) X.mixTail ∧
          |∫ z, f z * β z ∂X.mixTail| ≤ K * (B.A + X.mixReserve g) := by
  obtain ⟨a, U, hU⟩ := hSel s B C hp τ
  by_cases h : ∃ z0 : SKUpper.Level, B.p < z0 ∧ C.live (Function.update τ C.pivot z0)
  · obtain ⟨z0, hz0, hl0⟩ := h
    obtain ⟨F0, hL0, ha0, hU0⟩ := hU z0 hz0 hl0
    refine ⟨F0.bridge, ?_, ?_⟩
    · intro z hz hl
      obtain ⟨Fz, hLz, haz, hUz⟩ := hU z hz hl
      refine ⟨Fz, hLz, ?_⟩
      apply hTrim s B C _ _ Fz F0 hLz hL0 (haz.trans ha0.symm)
      rw [haz, ha0] at *
      rw [hUz, hU0]
    · intro f K hf hK hb
      exact hPath s B C _ F0 hL0 f K hf hK hb
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro z hz hl
      exact False.elim (h ⟨z, hz, hl⟩)
    · intro f K hf hK hb
      have h0 : 0 ≤ K * (B.A + X.mixReserve g) :=
        mul_nonneg hK (add_nonneg (mixVariance_nonneg X s B.e B.x) (mixReserve_nonneg X g))
      simpa using h0

private theorem mix_point_term {c : ℕ} (X : Sample P) (hD : X.MixPanelData c)
    (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (v val : ℝ) (hch : |B.charge (C.tree σ) - val| ≤ B.A + v) :
    |C.term σ - C.coeff σ * val| ≤ Sides.price (depth s) c * (B.A + v) := by
  have hcoeff : |C.coeff σ| ≤ Sides.price (depth s) c := (hD s B C).2.2.1 σ
  have he : C.term σ - C.coeff σ * val = C.coeff σ * (B.charge (C.tree σ) - val) := by
    simp only [MixPanel.term]; ring
  rw [he, abs_mul]
  exact mul_le_mul hcoeff hch (abs_nonneg _) (Sides.price_pos _ _).le

private theorem mix_free_case {c g : ℕ} (X : Sample P) (hB : X.MixBudget g)
    (hD : X.MixPanelData c) (hPt : X.MixPoint g) (hSel : X.MixSelect) (hTrim : X.MixTrim)
    (hPath : X.MixPath g) (s : History.Word) (B : MixRow X s) (C : MixPanel B)
    (hp : C.pivot ∈ C.R.freeSlots) (τ : Times)
    (hclean : ∀ᵐ z ∂SKUpper.freeMeasure X.D, C.clean (Function.update τ C.pivot z)) :
    |∫ z, C.term (Function.update τ C.pivot z) ∂SKUpper.freeMeasure X.D| ≤
      Sides.price (depth s) (c + 2) * B.cost g := by
  have : IsFiniteMeasure (SKUpper.freeMeasure X.D) := by
    unfold SKUpper.freeMeasure; infer_instance
  obtain ⟨htermReg, hcoeffReg, hcoeff, hvalidAll⟩ := hD s B C
  obtain ⟨β, hβ, hβpath⟩ := mix_bridge_exists X hSel hTrim hPath s B C hp τ
  let ν : Measure SKUpper.Level := SKUpper.freeMeasure X.D
  let S : Set SKUpper.Level := SKSharp.Thermal.cutoffBand (P.J.a / 2)
  let K : ℝ := Sides.price (depth s) c
  let A : ℝ := B.A
  let R : ℝ := X.mixReserve g
  let η : SKUpper.Level → ℝ := fun z => C.term (Function.update τ C.pivot z)
  have hmass : ν.real Set.univ ≤ 1 := by
    dsimp [ν]
    exact SKSharp.Heat.Spine.freeReal_mass X.D (le_refl _)
  have hS : MeasurableSet S := by
    dsimp [S]
    exact SKSharp.Thermal.cutoffBand_measurable (P.J.a / 2)
  have hPhys : Integrable (SKUpper.physicalThermalSquare X.D) ν := by
    dsimp [ν]
    have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
    exact SKSharp.Energy.physicalThermalSquare_integrable X.D hN X.ht.1 _
  have hTail : (∫ z, SKUpper.physicalThermalSquare X.D z ∂(ν.restrict S)) ≤ R := by
    simpa [ν, S, Sample.mixTail] using hB.tail
  have hR0 : 0 ≤ R := by dsimp [R]; exact mixReserve_nonneg X g
  have hA0 : 0 ≤ A := by dsimp [A, MixRow.A]; exact mixVariance_nonneg X s B.e B.x
  have hK0 : 0 ≤ K := by dsimp [K]; exact (Sides.price_pos (depth s) c).le
  have htermInt : Integrable η ν := by
    dsimp [η, ν]
    exact htermReg.integrable τ C.pivot
  have htermMeas : Measurable η := by
    dsimp [η]
    exact htermReg.meas.comp (measurable_update τ)
  have hcoeffMeas : Measurable (fun z : SKUpper.Level => C.coeff (Function.update τ C.pivot z)) :=
    hcoeffReg.meas.comp (measurable_update τ)
  have hmarks := hB.marks s B.hs B.e B.x B.hx
  have hAR : A + R ≤ B.cost g := by
    dsimp [A, R, MixRow.A, MixRow.cost, Sample.mixAllowance, Sample.mixLocal]
    have hM : 0 ≤ SKUpper.physicalThermalSquare X.D (X.mark s B.e B.x) :=
      mix_phys_nonneg X.D (X.mark s B.e B.x)
    have hSum : 0 ≤ ∑ i, SKUpper.physicalThermalSquare X.D (X.past s B.x i) :=
      Finset.sum_nonneg fun i _ => mix_phys_nonneg X.D (X.past s B.x i)
    linarith
  have hAR0 : 0 ≤ A + R := add_nonneg hA0 hR0
  have hprice3 : 3 * K ≤ Sides.price (depth s) (c + 2) := by
    dsimp [K]
    exact mix_price_three_le (depth s) c

  let T : Set SKUpper.Level := {z | B.p < z ∧ η z ≠ 0}
  have hT : MeasurableSet T := by
    have h1 : MeasurableSet {z : SKUpper.Level | B.p < z} := measurableSet_lt measurable_const measurable_id
    have h2 : MeasurableSet {z : SKUpper.Level | η z ≠ 0} :=
      (measurableSet_eq_fun htermMeas measurable_const).compl
    exact h1.inter h2
  let f : SKUpper.Level → ℝ := T.indicator (fun z => C.coeff (Function.update τ C.pivot z))
  have hfMeas : Measurable f := hcoeffMeas.indicator hT
  have hfBound : ∀ z, |f z| ≤ K := by
    intro z
    by_cases hz : z ∈ T
    · simp only [f, Set.indicator_of_mem hz]; exact hcoeff _
    · simp only [f, Set.indicator_of_notMem hz, abs_zero]; exact hK0
  obtain ⟨hgIntTail, hgBound⟩ := hβpath f K hfMeas hK0 hfBound
  let gc : SKUpper.Level → ℝ := fun z => f z * β z
  have hgS : S.indicator gc = gc := by
    funext z
    by_cases hz : z ∈ S
    · simp [hz]
    · rw [Set.indicator_of_notMem hz]
      have hzT : z ∉ T := by
        rintro ⟨hlt, -⟩
        apply hz
        change P.J.a / 2 ≤ (z : ℝ)
        have h1 : P.J.a ≤ (B.p : ℝ) := hmarks.1
        have h2 : (B.p : ℝ) < (z : ℝ) := hlt
        have h3 : (0 : ℝ) ≤ (z : ℝ) := z.property.1
        linarith
      simp [gc, f, Set.indicator_of_notMem hzT]
  have hgInt : Integrable gc ν := by
    rw [← hgS]
    exact (integrable_indicator_iff hS).2 hgIntTail
  have hgEq : (∫ z, gc z ∂ν) = ∫ z, f z * β z ∂X.mixTail := by
    rw [← hgS, integral_indicator hS]
    rfl

  let rem : SKUpper.Level → ℝ := fun z => η z - gc z
  have hremInt : Integrable rem ν := htermInt.sub hgInt
  have hremBound : ∀ᵐ z ∂ν, ‖rem z‖ ≤
      K * (A + S.indicator (SKUpper.physicalThermalSquare X.D) z +
        Sᶜ.indicator (fun _ => R) z) := by
    filter_upwards [hclean] with z hzclean
    have hmajEq : A + S.indicator (SKUpper.physicalThermalSquare X.D) z +
        Sᶜ.indicator (fun _ => R) z = A +
          (if (z : ℝ) < P.J.a / 2 then R else SKUpper.physicalThermalSquare X.D z) := by
      by_cases hzS : z ∈ S
      · have hzcut : P.J.a / 2 ≤ (z : ℝ) := hzS
        simp [hzS, not_lt.mpr hzcut]
      · have hzcut : (z : ℝ) < P.J.a / 2 := lt_of_not_ge hzS
        simp [hzS, hzcut]
    have hmaj0 : 0 ≤ A + (if (z : ℝ) < P.J.a / 2 then R
        else SKUpper.physicalThermalSquare X.D z) := by
      split_ifs
      · exact add_nonneg hA0 hR0
      · exact add_nonneg hA0 (mix_phys_nonneg X.D z)
    rw [Real.norm_eq_abs, hmajEq]
    let σz : Times := Function.update τ C.pivot z
    by_cases hη : η z = 0
    · have hfz : f z = 0 := by
        have : z ∉ T := fun h => h.2 hη
        simp [f, Set.indicator_of_notMem this]
      simp only [rem, gc, hη, hfz, zero_mul, sub_zero, abs_zero]
      exact mul_nonneg hK0 hmaj0
    · have hlive : C.live σz := ⟨hzclean, hη⟩
      have hvalid := hvalidAll σz hlive
      have hzeq : B.z (C.tree σz) = z := by
        rw [hvalid.split]
        simp [σz]
      by_cases hlt : B.p < z
      · have hzT : z ∈ T := ⟨hlt, hη⟩
        obtain ⟨F, hLate, hFβ⟩ := hβ z hlt hlive
        have hpt := (hPt s B C σz F).2 hLate
        simp only [hzeq, hFβ] at hpt
        have hb := mix_point_term X hD s B C σz _ (β z) hpt
        have hfz : f z = C.coeff σz := by simp [f, Set.indicator_of_mem hzT, σz]
        simpa [rem, gc, hfz, η, σz] using hb
      · have hzle : z ≤ B.p := le_of_not_gt hlt
        have hfz : f z = 0 := by
          have : z ∉ T := fun h => hlt h.1
          simp [f, Set.indicator_of_notMem this]
        have hF := Classical.choice (mix_live_focus X hD s B C σz hzclean hη)
        have hpt := (hPt s B C σz hF).1 (by rw [hzeq]; exact hzle)
        simp only [hzeq] at hpt
        have hb := mix_point_term X hD s B C σz _ 0 (by simpa using hpt)
        simpa [rem, gc, hfz, η, σz] using hb
  have hremEstimate := mix_integral_remainder_bound hS hmass hPhys hTail hR0 hA0 hK0
    hremInt hremBound
  have hsplit : (∫ z, η z ∂ν) = (∫ z, rem z ∂ν) + ∫ z, gc z ∂ν := by
    rw [← integral_add hremInt hgInt]
    congr 1
    funext z
    simp [rem]
  have hgBound' : |∫ z, gc z ∂ν| ≤ K * (A + R) := by
    rw [hgEq]; exact hgBound
  have htotal : |∫ z, η z ∂ν| ≤ 3 * K * (A + R) := by
    rw [hsplit]
    calc |(∫ z, rem z ∂ν) + ∫ z, gc z ∂ν|
        ≤ |∫ z, rem z ∂ν| + |∫ z, gc z ∂ν| := abs_add_le _ _
      _ ≤ K * (A + 2 * R) + K * (A + R) := add_le_add hremEstimate hgBound'
      _ ≤ 3 * K * (A + R) := by nlinarith [mul_nonneg hK0 hA0, mul_nonneg hK0 hR0]
  calc |∫ z, η z ∂ν| ≤ 3 * K * (A + R) := htotal
    _ ≤ Sides.price (depth s) (c + 2) * (A + R) := mul_le_mul_of_nonneg_right hprice3 hAR0
    _ ≤ Sides.price (depth s) (c + 2) * B.cost g :=
        mul_le_mul_of_nonneg_left hAR (Sides.price_pos _ _).le

public theorem MixedInside : SKSharp.Low.MixedInsideStatement := by
  intro hnorm c
  refine ⟨c + 2, ?_⟩
  intro P g X hX hB hD hPt hSel hTrim hPath s B C
  change (C.pivot ∉ C.R.freeSlots → ∀ σ, C.clean σ →
      |C.term σ| ≤ Sides.price (depth s) (c + 2) * B.cost g) ∧
    (C.pivot ∈ C.R.freeSlots → ∀ τ : Times,
      (∀ᵐ z ∂SKUpper.freeMeasure X.D, C.clean (Function.update τ C.pivot z)) →
      |∫ z, C.term (Function.update τ C.pivot z) ∂SKUpper.freeMeasure X.D| ≤
        Sides.price (depth s) (c + 2) * B.cost g)
  constructor
  · intro hp σ hc
    by_cases hnz : C.term σ = 0
    · have hK : 0 ≤ Sides.price (depth s) (c + 2) * B.cost g :=
        mul_nonneg (Sides.price_pos _ _).le (mixAllowance_nonneg X g s B.e B.x)
      simpa [hnz] using hK
    · have hLive : C.live σ := ⟨hc, hnz⟩
      obtain ⟨_, _, hcoeff, hvalidAll⟩ := hD s B C
      have hvalid := hvalidAll σ hLive
      have hF := Classical.choice (mix_live_focus X hD s B C σ hc hnz)
      have hlabels := Placement.route_names C.mem
      have hmi : MarkedNames.mark B.i false ∈ C.R.tree.labels := by
        rw [hlabels, C.fresh]
        simp [MarkedNames.marks]
      have hmj : MarkedNames.mark B.i true ∈ C.R.tree.labels := by
        rw [hlabels, C.fresh]
        simp [MarkedNames.marks]
      have htreeUnique : C.R.tree.labels.Nodup := by
        simpa only [MixPanel.tree, CompactTree.retime_labels] using hvalid.unique
      have hOff : ¬ C.R.tree.shareLeaf (MarkedNames.mark B.i false)
          (MarkedNames.mark B.i true) := by
        simpa only [MixPanel.tree, CompactTree.retime_shareLeaf] using hvalid.off
      have hnode := CompactTree.sharedLevel_mem htreeUnique hmi hmj hOff
      have hrootNode : C.pivot ∈ B.root.forkNodes := by
        have hroute := Placement.route_has_slot C.mem C.pivot
        have hnode' : C.pivot ∈ C.R.tree.forkNodes := by
          simpa [MixPanel.pivot, MixRow.z] using hnode
        rcases hroute.mp hnode' with hfree | hroot
        · exact False.elim (hp hfree)
        · exact hroot
      have hfixed : C.pivot ∈ C.fixed := by
        unfold MixPanel.fixed
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrootNode)
      have hσpivot : σ C.pivot = C.pivot := hc.1 C.pivot hfixed
      have hz : B.z (C.tree σ) = C.pivot := by
        rw [hvalid.split, hσpivot]
      have hOrigin : B.z (C.tree σ) = B.p ∨ ∃ i, B.z (C.tree σ) = X.past s B.x i := by
        rw [hz]
        rcases hvalid.origin with hfree | horig
        · exact False.elim (hp hfree)
        · rcases horig with hmark | hpast
          · exact Or.inl hmark
          · exact Or.inr hpast
      have hle : B.z (C.tree σ) ≤ B.p := by
        rcases hOrigin with hzmark | ⟨i, hzi⟩
        · rw [hzmark]
        · have hdepth : depth s ≤ X.d := by
            unfold depth
            exact (Nat.sub_le _ _).trans B.hs
          have hdom := hX.strict s hdepth B.e B.x B.hx
          obtain ⟨hpair, -⟩ := hdom
          have hlt : X.past s B.x i < X.mark s B.e B.x :=
            (List.pairwise_append.mp hpair).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _
              (List.mem_singleton_self _)
          rw [hzi]
          exact le_of_lt hlt
      have hpt := hPt s B C σ hF
      change (B.z (C.tree σ) ≤ B.p →
          |B.charge (C.tree σ)| ≤ B.A +
            (if (B.z (C.tree σ) : ℝ) < P.J.a / 2 then X.mixReserve g
             else SKUpper.physicalThermalSquare X.D (B.z (C.tree σ)))) ∧ _ at hpt
      have hcharge := hpt.1 hle
      have hcost := mix_cost_controls_origin X g s B.e B.x P.J.a hOrigin
      have hcoeff' : |C.coeff σ| ≤ Sides.price (depth s) c := hcoeff σ
      have hprice0 : 0 ≤ Sides.price (depth s) c := (Sides.price_pos _ _).le
      have hcost0 : 0 ≤ B.cost g := mixAllowance_nonneg X g s B.e B.x
      have hAB : 0 ≤ B.A +
          (if (B.z (C.tree σ) : ℝ) < P.J.a / 2 then X.mixReserve g
           else SKUpper.physicalThermalSquare X.D (B.z (C.tree σ))) := by
        have hA : 0 ≤ B.A := mixVariance_nonneg X s B.e B.x
        by_cases hsml : (B.z (C.tree σ) : ℝ) < P.J.a / 2
        · simp [hsml]
          exact add_nonneg hA (mixReserve_nonneg X g)
        · simp [hsml]
          exact add_nonneg hA (mix_phys_nonneg X.D _)
      change |C.coeff σ * B.charge (C.tree σ)| ≤ _
      calc
        |C.coeff σ * B.charge (C.tree σ)| = |C.coeff σ| * |B.charge (C.tree σ)| := abs_mul _ _
        _ ≤ Sides.price (depth s) c *
            (B.A + (if (B.z (C.tree σ) : ℝ) < P.J.a / 2 then X.mixReserve g
             else SKUpper.physicalThermalSquare X.D (B.z (C.tree σ)))) :=
          mul_le_mul hcoeff' hcharge (abs_nonneg _) hprice0
        _ ≤ Sides.price (depth s) c * B.cost g :=
          mul_le_mul_of_nonneg_left hcost hprice0
        _ ≤ Sides.price (depth s) (c + 2) * B.cost g := by
          exact mul_le_mul_of_nonneg_right (by
            have := mix_price_three_le (depth s) c
            nlinarith [Sides.price_pos (depth s) c]) hcost0
  · intro hp τ hclean
    exact mix_free_case X hB hD hPt hSel hTrim hPath s B C hp τ hclean

end SKSharp.Lower.Proofs
