module
public import SX.Long.Statements.ExteriorMotion
public import UQExteriorPanel
public import HeatTwoRootPrice
public import HeatCubicRunActual
public import HeatCombPrefix
public import HeatCubicAssignment
public import PlacementCombFrame
public import MovingPrice

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKSharp SKSharp.Long SKSharp.Long.Exterior SKSharp.Heat.Sites SKSharp.Heat.Placement SKUpper

private theorem one_slot_abs {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (φ : α → ℝ) (hφ : Integrable φ ν) (a : ℝ) (F : α → ℝ)
    (hF : ∀ r, |F r| ≤ a * φ r) :
    |∫ r, F r ∂ν| ≤ a * ∫ r, φ r ∂ν := by
  have h1 : ‖∫ r, F r ∂ν‖ ≤ ∫ r, a * φ r ∂ν :=
    norm_integral_le_of_norm_le (hφ.const_mul a)
      (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hF r)
  rw [integral_const_mul, Real.norm_eq_abs] at h1
  exact h1

private theorem two_slot_abs {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (φ : α → ℝ) (hφ : Integrable φ ν) (c : ℝ) (F : α → α → ℝ)
    (hF : ∀ r s, |F r s| ≤ c * φ r * φ s) :
    |∫ r, ∫ s, F r s ∂ν ∂ν| ≤ c * (∫ r, φ r ∂ν) * (∫ r, φ r ∂ν) := by
  have inner : ∀ r, |∫ s, F r s ∂ν| ≤ (c * φ r) * ∫ s, φ s ∂ν :=
    fun r => one_slot_abs ν φ hφ (c * φ r) (F r) (fun s => hF r s)
  exact one_slot_abs ν φ hφ (c * ∫ s, φ s ∂ν) (fun r => ∫ s, F r s ∂ν)
    (fun r => (inner r).trans (le_of_eq (by ring)))

public theorem ExteriorSeparate : SKSharp.Long.Exterior.SeparateStatement := by
  unfold SeparateStatement ClassPrice
  intro d t hd hprior w hsep hint
  unfold Separate Earlier at hsep
  obtain ⟨S, k, T, hFr, r₀, s₀, x, y, hrs, hx, hy, hne, hX, hY⟩ := hsep
  unfold Framed at hFr
  unfold Charge Paid
  refine ⟨hint, ?_⟩
  have : IsFiniteMeasure d.π := hd.support.finite

  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have ht : 0 < d.D.ρ := d.ht.1
  obtain ⟨hMpos, hvpos, hHpos, huS, hΔ, hpad⟩ := hd.scale.pos
  have ht16 : (16 : ℝ) ≤ t := by
    have := hd.scale.large
    norm_num at this ⊢
    linarith
  have hsfl : 0 < d.D.s := d.D.floorRange.1
  have hv1 : d.v ≤ 1 := d.geo.scales.2.2
  have hmass : d.π.real univ ≤ 2 := by
    have h1 := hd.support.mass
    linarith

  obtain ⟨hTo, hTf⟩ := hd.thermal
  obtain ⟨hToi, -, hToSi, hToSb⟩ := hTo
  obtain ⟨-, -, hTfSi, hTfSb⟩ := hTf
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = t / Real.sqrt d.M := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (4 * t * (2 * d.H) * J ^ 2) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hc0 : 0 ≤ 4 * t * (2 * d.H) := mul_nonneg (by linarith) (by linarith)
  have hIJ : (∫ q, Real.sqrt (physicalThermalSquare d.D q) ∂freeMeasure d.D) ≤ J := by
    rw [hJ]; exact hTfSb
  have hI0 : 0 ≤ ∫ q, Real.sqrt (physicalThermalSquare d.D q) ∂freeMeasure d.D :=
    integral_nonneg fun q => Real.sqrt_nonneg _
  have hOJ : (∫ z, Real.sqrt (physicalThermalSquare d.D z.2) ∂d.π) ≤ J := by
    rw [hJ]; exact hToSb

  have hRall : w.r ∈ w.f.all := List.mem_of_mem_filter w.mem
  have hU : Unused 0 w.f.base w.f.slots := w.f.comb.fresh
  have hTop : (1 : Level) ∉ w.r.freeSlots := w.f.comb.route_top hRall
  have hpivF : w.f.pivot ∈ w.f.base.forkNodes := history_pivot
  have holdF : w.f.old ∈ w.f.base.forkNodes :=
    (comb_forks _).mpr (Or.inl (by simp [SKSharp.Long.Exterior.history]))
  have hpo : w.f.pivot ≠ w.f.old := by
    intro e
    have hu := w.f.comb.unique
    simp [SKSharp.Long.Exterior.history, e] at hu
  have hfree : ∀ u ∈ w.r.freeSlots, u ≠ w.f.pivot ∧ u ≠ w.f.old := by
    intro u hu
    have hn := freeSlots_disjoint hU hRall hu
    constructor
    · intro e
      apply hn
      rw [Finset.mem_insert]
      exact Or.inr (by rw [e]; exact hpivF)
    · intro e
      apply hn
      rw [Finset.mem_insert]
      exact Or.inr (by rw [e]; exact holdF)

  obtain ⟨hlm, hlo⟩ := w.lower
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : LongList → Times, Ξ = fun z => w.f.clocks (bottom w.l z) := ⟨_, rfl⟩
  have hΞp : ∀ z : LongList, Ξ z w.f.pivot = w.l z := by
    intro z
    subst hΞ
    simp [Panel.clocks, bottom]
  have hΞo : ∀ z : LongList, Ξ z w.f.old = z.2 := by
    intro z
    subst hΞ
    simp [Panel.clocks, bottom, Function.update_of_ne (Ne.symm hpo)]
  have hσp : ∀ (z : LongList) (τ : Times),
      rootPanelAt 0 w.f.base (Ξ z) τ w.f.pivot = w.l z := by
    intro z τ
    unfold rootPanelAt
    rw [panelAt_of_mem _ _ _ hpivF, hΞp]
  have hσo : ∀ (z : LongList) (τ : Times),
      rootPanelAt 0 w.f.base (Ξ z) τ w.f.old = z.2 := by
    intro z τ
    unfold rootPanelAt
    rw [panelAt_of_mem _ _ _ holdF, hΞo]
  have hΞm : Measurable Ξ := by
    subst hΞ
    have m1 : Measurable (fun z : LongList => Function.update (id : Times) w.f.old z.2) :=
      (measurable_update' (a := w.f.old)).comp (measurable_const.prodMk measurable_snd)
    have m2 : Measurable (fun z : LongList =>
        Function.update (Function.update (id : Times) w.f.old z.2) w.f.pivot (w.l z)) :=
      (measurable_update' (a := w.f.pivot)).comp (m1.prodMk hlm)
    exact m2

  have hpt : ∀ (z : LongList) (σ : Times), σ w.f.pivot ≤ z.1 →
      |pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1 σ| ≤
        4 * t * (2 * d.H) *
          Real.sqrt (physicalThermalSquare d.D (σ (SKSharp.UpperFlank.exteriorDeparture 0 S x))) *
          Real.sqrt (physicalThermalSquare d.D (σ (SKSharp.UpperFlank.exteriorDeparture 0 S y))) := by
    intro z σ hσ
    have hlab := w.f.comb.exterior d.D hFr (hprior z).1 σ
    have hG := PriorTest.side d.D (hprior z).1 hlab
    have hb := hd.cap.uniform w.f w.r hRall (Function.update σ w.f.pivot z.1)
    have hL0 : 0 ≤ 2 * d.H := by linarith
    have hL : ∀ v, |oldClip d z v| ≤ 2 * d.H := fun v => (hprior z).2.1 v
    have hK0 : 0 ≤ t := by linarith
    exact pairMovement_exterior_thermal_price (L := 2 * d.H) (K := t) d.D hN ht d.Q a b hFr
      hpivF σ hσ (oldClip d z) hG hL0 hL hrs hx hy hK0 hb
  generalize hXd : SKSharp.UpperFlank.exteriorDeparture 0 S x = X at hpt hne hX
  generalize hYd : SKSharp.UpperFlank.exteriorDeparture 0 S y = Y at hpt hne hY

  have hshift : ∀ z : LongList, w.shift d z =
      integrateSlots (freeMeasure d.D)
        (pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1) w.r.freeSlots
        (rootPanelAt 0 w.f.base (Ξ z) id) := by
    intro z
    subst hΞ
    rfl
  have key : ∀ L : List Level, L.Nodup → L ⊆ w.r.freeSlots →
      (∀ τ : Times, Moving.Majorant d.π
        (fun z : LongList => |integrateSlots (freeMeasure d.D)
          (pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1) L
          (rootPanelAt 0 w.f.base (Ξ z) τ)|) K) →
      ∫ z, |w.shift d z| ∂d.π ≤ K := by
    intro L hL hsub hb
    simp only [hshift]
    exact pairMovement_root_price (χ := d.π) (g := fun z => oldClip d z)
      (t := fun z : LongList => z.1) (Ξ := Ξ) (C := 2 * d.H) (K := K) d.D ht d.Q a b
      (by linarith) (fun x z => (hprior x).2.1 z) (fun z => (hprior (0, 0)).2.2 z)
      hU hRall hTop w.f.i w.f.j w.f.pivot measurable_fst hΞm hL hsub id hb
  have hmain : ∫ z, |w.shift d z| ∂d.π ≤ K := by
    rcases hY with hYo | hYf <;> rcases hX with hXo | hXf
    · exact absurd (hXo.trans hYo.symm) hne
    ·
      apply key [X]
      · simp
      · intro u hu
        simp only [List.mem_singleton] at hu
        rw [hu]; exact hXf
      · intro τ
        refine ⟨fun z => 4 * t * (2 * d.H) * J * Real.sqrt (physicalThermalSquare d.D z.2),
          hToSi.const_mul _, ?_, ?_⟩
        · rw [integral_const_mul]
          have hcJ : 0 ≤ 4 * t * (2 * d.H) * J := mul_nonneg hc0 hJ0
          have h1 := mul_le_mul_of_nonneg_left hOJ hcJ
          rw [hK]
          nlinarith [mul_nonneg hc0 (sq_nonneg J)]
        · filter_upwards [hd.support.good] with z hz
          obtain ⟨hstr, -⟩ := hz
          have hzl : w.l z ≤ z.1 := (hlo z hstr).2
          have hYX : Y ≠ X := by
            intro e
            apply (hfree X hXf).2
            rw [← e, hYo]
          have hF1 : ∀ r : Level, |pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j
              w.f.pivot z.1 (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r)| ≤
              (4 * t * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2)) *
                Real.sqrt (physicalThermalSquare d.D r) := by
            intro r
            have hpv : Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r w.f.pivot ≤ z.1 := by
              rw [Function.update_of_ne (hfree X hXf).1.symm, hσp]
              exact hzl
            have h := hpt z _ hpv
            have e1 : Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r X = r := by simp
            have e2 : Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r Y =
                z.2 := by
              rw [Function.update_of_ne hYX, hYo, hσo]
            rw [e1, e2] at h
            calc _ ≤ _ := h
              _ = _ := by ring
          have hint1 := one_slot_abs (freeMeasure d.D)
            (fun q => Real.sqrt (physicalThermalSquare d.D q)) hTfSi
            (4 * t * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2))
            (fun r => pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
              (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r)) hF1
          have hcJ : 0 ≤ 4 * t * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2) :=
            mul_nonneg hc0 (Real.sqrt_nonneg _)
          refine ⟨mul_nonneg (mul_nonneg hc0 hJ0) (Real.sqrt_nonneg _), ?_⟩
          refine hint1.trans ?_
          have h2 := mul_le_mul_of_nonneg_left hIJ hcJ
          nlinarith [h2]
    ·
      apply key [Y]
      · simp
      · intro u hu
        simp only [List.mem_singleton] at hu
        rw [hu]; exact hYf
      · intro τ
        refine ⟨fun z => 4 * t * (2 * d.H) * J * Real.sqrt (physicalThermalSquare d.D z.2),
          hToSi.const_mul _, ?_, ?_⟩
        · rw [integral_const_mul]
          have hcJ : 0 ≤ 4 * t * (2 * d.H) * J := mul_nonneg hc0 hJ0
          have h1 := mul_le_mul_of_nonneg_left hOJ hcJ
          rw [hK]
          nlinarith [mul_nonneg hc0 (sq_nonneg J)]
        · filter_upwards [hd.support.good] with z hz
          obtain ⟨hstr, -⟩ := hz
          have hzl : w.l z ≤ z.1 := (hlo z hstr).2
          have hXY : X ≠ Y := by
            intro e
            apply (hfree Y hYf).2
            rw [← e, hXo]
          have hF1 : ∀ r : Level, |pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j
              w.f.pivot z.1 (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) Y r)| ≤
              (4 * t * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2)) *
                Real.sqrt (physicalThermalSquare d.D r) := by
            intro r
            have hpv : Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) Y r w.f.pivot ≤ z.1 := by
              rw [Function.update_of_ne (hfree Y hYf).1.symm, hσp]
              exact hzl
            have h := hpt z _ hpv
            have e1 : Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) Y r Y = r := by simp
            have e2 : Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) Y r X =
                z.2 := by
              rw [Function.update_of_ne hXY, hXo, hσo]
            rw [e1, e2] at h
            calc _ ≤ _ := h
              _ = _ := by ring
          have hint1 := one_slot_abs (freeMeasure d.D)
            (fun q => Real.sqrt (physicalThermalSquare d.D q)) hTfSi
            (4 * t * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2))
            (fun r => pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
              (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) Y r)) hF1
          have hcJ : 0 ≤ 4 * t * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2) :=
            mul_nonneg hc0 (Real.sqrt_nonneg _)
          refine ⟨mul_nonneg (mul_nonneg hc0 hJ0) (Real.sqrt_nonneg _), ?_⟩
          refine hint1.trans ?_
          have h2 := mul_le_mul_of_nonneg_left hIJ hcJ
          nlinarith [h2]
    ·
      have hXY : X ≠ Y := hne
      apply key [X, Y]
      · simp [hXY]
      · intro u hu
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl
        · exact hXf
        · exact hYf
      · intro τ
        refine ⟨fun _ => 4 * t * (2 * d.H) * J ^ 2, integrable_const _, ?_, ?_⟩
        · rw [integral_const, smul_eq_mul, hK]
          have hC : 0 ≤ 4 * t * (2 * d.H) * J ^ 2 := mul_nonneg hc0 (sq_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_right hmass hC]
        · filter_upwards [hd.support.good] with z hz
          obtain ⟨hstr, -⟩ := hz
          have hzl : w.l z ≤ z.1 := (hlo z hstr).2
          have hsq : ∀ r s : Level,
              |pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
                (Function.update (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r) Y s)| ≤
              4 * t * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D r) *
                Real.sqrt (physicalThermalSquare d.D s) := by
            intro r s
            have hpv : Function.update (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r) Y s
                w.f.pivot ≤ z.1 := by
              rw [Function.update_of_ne (hfree Y hYf).1.symm, Function.update_of_ne (hfree X hXf).1.symm,
                hσp]
              exact hzl
            have h := hpt z _ hpv
            have e1 : Function.update (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r) Y s
                X = r := by simp [hXY]
            have e2 : Function.update (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r) Y s
                Y = s := by simp
            rw [e1, e2] at h
            exact h
          have htwo := two_slot_abs (freeMeasure d.D)
            (fun q => Real.sqrt (physicalThermalSquare d.D q)) hTfSi
            (4 * t * (2 * d.H))
            (fun r s => pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
              (Function.update (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r) Y s))
            (fun r s => by
              have := hsq r s
              linarith [this, mul_assoc (4 * t * (2 * d.H)) (Real.sqrt (physicalThermalSquare d.D r))
                (Real.sqrt (physicalThermalSquare d.D s))])
          have hII : (∫ q, Real.sqrt (physicalThermalSquare d.D q) ∂freeMeasure d.D) *
              (∫ q, Real.sqrt (physicalThermalSquare d.D q) ∂freeMeasure d.D) ≤ J * J :=
            mul_le_mul hIJ hIJ hI0 hJ0
          have hrw : integrateSlots (freeMeasure d.D)
              (pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1) [X, Y]
              (rootPanelAt 0 w.f.base (Ξ z) τ) =
              ∫ r, ∫ s, pairMovement d.D ht d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
                (Function.update (Function.update (rootPanelAt 0 w.f.base (Ξ z) τ) X r) Y s)
                ∂freeMeasure d.D ∂freeMeasure d.D := rfl
          refine ⟨mul_nonneg hc0 (sq_nonneg _), ?_⟩
          rw [hrw]
          have h3 := mul_le_mul_of_nonneg_left hII hc0
          nlinarith [htwo, h3]

  have hMne : d.M ≠ 0 := hMpos.ne'
  have hJ2 : J ^ 2 = t ^ 2 / d.M := by
    rw [hJ, div_pow, Real.sq_sqrt hMpos.le]
  have hcost : d.H / d.M ≤ Exterior.cost d := by
    unfold Exterior.cost
    have h1 : 0 ≤ d.H ^ 2 * paddedDefect d.D := mul_nonneg (sq_nonneg _) hpad
    have h2 : 0 ≤ d.H ^ 2 / (d.M * d.D.s) :=
      div_nonneg (sq_nonneg _) (mul_nonneg hMpos.le hsfl.le)
    have hsq : 0 ≤ Real.sqrt (d.H / Exterior.uScale d) := Real.sqrt_nonneg _
    have hsum : 0 ≤ d.v + d.Δ + Exterior.uScale d + Real.sqrt (d.H / Exterior.uScale d) := by
      linarith
    have h3 : 0 ≤ d.H / (d.M * d.v) *
        (d.v + d.Δ + Exterior.uScale d + Real.sqrt (d.H / Exterior.uScale d)) :=
      mul_nonneg (div_nonneg hHpos.le (mul_nonneg hMpos.le hvpos.le)) hsum
    linarith
  have hfinal : K ≤ t ^ 4 * Exterior.cost d := by
    have e : K = 16 * t ^ 3 * (d.H / d.M) := by
      rw [hK]
      have : 2 * (4 * t * (2 * d.H) * J ^ 2) = 16 * t * d.H * J ^ 2 := by ring
      rw [this, hJ2]
      field_simp
    rw [e]
    have hA : 0 ≤ t ^ 3 * (d.H / d.M) :=
      mul_nonneg (pow_nonneg (by linarith) _) (div_nonneg hHpos.le hMpos.le)
    have hB : 16 * t ^ 3 * (d.H / d.M) ≤ t ^ 4 * (d.H / d.M) := by
      nlinarith [mul_nonneg hA (sub_nonneg.2 ht16)]
    exact hB.trans (mul_le_mul_of_nonneg_left hcost (by positivity))
  exact hmain.trans hfinal

end SKSharp.Long.Proofs
