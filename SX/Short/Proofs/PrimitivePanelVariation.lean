module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs
open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open SKSharp.Primitive

private theorem strict_replace {β : ℝ} {r : Row β} {o : Order r} (x : oldTimes o) (t : Level)
    (hx : strict o x) (hle : x.2 ≤ t) (ht : t ∈ Ioo (0:Level) 1) : strict o (x.1, t) := by
  obtain ⟨hp, hm⟩ := hx
  have hp' := List.pairwise_append.mp hp
  refine ⟨?_, ?_⟩
  · show (List.ofFn x.1 ++ [t]).Pairwise (· < ·)
    refine List.pairwise_append.mpr ⟨hp'.1, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact lt_of_lt_of_le (hp'.2.2 a ha x.2 (List.mem_singleton_self _)) hle
  · intro p hp₁
    rcases List.mem_append.mp hp₁ with h | h
    · exact hm p (List.mem_append_left _ h)
    · rw [List.mem_singleton] at h
      subst h
      exact ht

private theorem rise_nonneg {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (d : Family o Z) (z : Z) (hle : (d.x z).2 ≤ d.t z) : 0 ≤ rise d z := by
  have hmono : StrictMono (varianceMap r.D) := r.clock.2.2.2.2.1
  have hc : cdf r.D (d.x z).2 ≤ cdf r.D (d.t z) :=
    Paper.parisiCDF_monotone r.D.profile.val (Subtype.coe_le_coe.mpr hle)
  have hv : ((varianceMap r.D (d.x z).2 : Level) : ℝ) ≤ ((varianceMap r.D (d.t z) : Level) : ℝ) :=
    Subtype.coe_le_coe.mpr (hmono.monotone hle)
  unfold rise
  linarith

private theorem freeSlots_card_le {β : ℝ} {r : Row β} {o : Order r} (T : Template o)
    (R : RouteOn o) (hA : R ∈ T.activeRoutes) : (R.freeSlots.length : ℝ) ≤ 8 := by
  have hsub := SKSharp.Heat.Placement.freeSlots_sub (List.mem_filter.mp hA).1
  have hl1 : R.freeSlots.length ≤ T.L.length := by
    have := hsub.length_le
    simpa using this
  have hl2 : T.L.length = 2 * o.a := by
    have h1 := congrArg List.length T.tagsL
    have hcard : (marksA o).card = o.a := Finset.card_range o.a
    rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, hcard] at h1
    exact h1
  have ho4 : o.a ≤ 4 := (Finset.mem_Icc.mp o.bound).2
  have h8 : R.freeSlots.length ≤ 8 := by omega
  exact_mod_cast h8

private theorem near_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (d : Family o Z) (R : RouteOn o) (σ : SKSharp.Heat.Placement.Times) :
    MeasurableSet {z | SKSharp.Heat.Placement.shiftNear R.freeSlots σ (d.lo z) (d.hi z)} := by
  have h2 := (SKSharp.Heat.Placement.shiftNear_measurable R.freeSlots d.lo d.hi d.ml d.mh).preimage
    (measurable_id.prodMk measurable_const : Measurable fun z : Z => (z, σ))
  exact h2

private theorem near_mass {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o) (σ : SKSharp.Heat.Placement.Times)
    (hA : R ∈ T.activeRoutes) :
    d.χ.real {z | SKSharp.Heat.Placement.shiftNear R.freeSlots σ (d.lo z) (d.hi z)} ≤ 8 * d.e := by
  have : IsFiniteMeasure d.χ := d.fin
  have h := SKSharp.Heat.Placement.shiftNear_mass d.χ R.freeSlots σ d.lo d.hi d.occ
  have hlen := freeSlots_card_le T R hA
  have h2 : d.e * (R.freeSlots.length : ℝ) ≤ d.e * 8 := mul_le_mul_of_nonneg_left hlen d.he
  linarith

private theorem pointwise_majorant {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o) (k : ℕ) (σ : SKSharp.Heat.Placement.Times)
    (I : Set Z) (hI : I = {z | SKSharp.Heat.Placement.shiftNear R.freeSlots σ (d.lo z) (d.hi z)})
    (hxs : ∀ᵐ z ∂d.χ, strict o (d.x z))
    (hbd : ∀ z, ∀ y, |d.G z y| ≤ o.C)
    (hwin : ∀ᵐ z ∂d.χ, SKSharp.shortFreshWindow (d.x z) (d.t z) (d.lo z) (d.hi z))
    (hV : PanelValue T R k) (hFar : Far T d R k) (hT0 : 0 ≤ total o R σ) :
    ∀ᵐ z ∂d.χ, |T.moved d R z σ| ≤
      I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z
        + (price o k * amount o * total o R σ) * rise d z
        + price o k * |T.physical d R (z, σ)| := by
  unfold PanelValue at hV
  unfold Far at hFar
  have hP0 : 0 ≤ price o k := pow_nonneg (by norm_num) _
  have hA0 : 0 ≤ amount o := mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
  have hc1 : 0 ≤ price o k * amount o * total o R σ := mul_nonneg (mul_nonneg hP0 hA0) hT0
  filter_upwards [hxs, hwin, hFar] with z hxz hw hfz
  obtain ⟨-, -, hle, ht, -⟩ := hw
  have hother : strict o (d.other z) := strict_replace (d.x z) (d.t z) hxz hle ht
  have hrise : 0 ≤ rise d z := rise_nonneg d z hle
  by_cases hn : SKSharp.Heat.Placement.shiftNear R.freeSlots σ (d.lo z) (d.hi z)
  · have hzI : z ∈ I := by rw [hI]; exact hn
    rw [Set.indicator_of_mem hzI]
    have h1 := hV (d.other z) hother (d.G z) (hbd z) σ
    have h2 := hV (d.x z) hxz (d.G z) (hbd z) σ
    have h3 : |T.moved d R z σ| ≤ |T.read R (d.other z) (d.G z) σ| + |T.read R (d.x z) (d.G z) σ| :=
      abs_sub _ _
    have h4 : 0 ≤ (price o k * amount o * total o R σ) * rise d z := mul_nonneg hc1 hrise
    have h5 : 0 ≤ price o k * |T.physical d R (z, σ)| := mul_nonneg hP0 (abs_nonneg _)
    linarith
  · have hzI : z ∉ I := by rw [hI]; exact hn
    rw [Set.indicator_of_notMem hzI]
    have h6 := hfz σ hn
    linarith

public theorem PrimitivePanelVariation : SKSharp.Primitive.PanelVariationStatement := by
  intro β r o Z _ T d R hF hP hO hFix k hV hFar
  have : IsFiniteMeasure d.χ := d.fin
  unfold Framework at hF
  obtain ⟨hS, -, hA, -⟩ := hF
  unfold PanelRegular at hP
  obtain ⟨-, hPm⟩ := hP
  obtain ⟨hm2, B, -, hB⟩ := hPm d hS
  obtain ⟨hxs, hGb⟩ := hS
  have hwin : ∀ᵐ z ∂d.χ, SKSharp.shortFreshWindow (d.x z) (d.t z) (d.lo z) (d.hi z) :=
    d.good.mono fun z h => h.1
  have hO' : Integrable (rise d) d.χ ∧ (∫ z, rise d z ∂d.χ) ≤ 2 * d.e := hO
  unfold PanelVariation
  intro σ
  have hg : Measurable (fun z : Z => (z, σ)) := measurable_id.prodMk measurable_const
  have hmeas : Measurable (fun z => Function.uncurry (T.moved d R) (z, σ)) := hm2.comp hg
  have hint : Integrable (fun z => T.moved d R z σ) d.χ :=
    Integrable.mono' (integrable_const B) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun z => hB z σ)
  refine ⟨hint, ?_⟩
  show ∫ z, |T.moved d R z σ| ∂d.χ ≤ _
  obtain ⟨I, hI⟩ : ∃ I : Set Z,
      I = {z | SKSharp.Heat.Placement.shiftNear R.freeSlots σ (d.lo z) (d.hi z)} := ⟨_, rfl⟩
  have hImeas : MeasurableSet I := by
    rw [hI]
    exact near_measurable d R σ
  have hmass : d.χ.real I ≤ 8 * d.e := by
    rw [hI]
    exact near_mass T d R σ hA
  have hT0 : 0 ≤ total o R σ :=
    SKSharp.Heat.Sites.frozenReplicaTotal_nonneg r.D R.tree (marksA o) σ 1
  have hP0 : 0 ≤ price o k := pow_nonneg (by norm_num) _
  have hA0 : 0 ≤ amount o := mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
  have hc1 : 0 ≤ price o k * amount o * total o R σ := mul_nonneg (mul_nonneg hP0 hA0) hT0
  have hc2 : 0 ≤ 2 * (price o k * amount o * total o R σ) := by linarith
  have hpt := pointwise_majorant T d R k σ I hI hxs (fun z y => (hGb z).2 y) hwin hV hFar hT0
  have hFx : Integrable (fun z => T.physical d R (z, σ)) d.χ ∧
      SKSharp.UpperFlank.listAbs d.χ (fun z => T.physical d R (z, σ))
        ≤ 64 * amount o * d.e * total o R σ :=
    hFix σ
  obtain ⟨hFi, hFb⟩ := hFx
  have hFb' : ∫ z, |T.physical d R (z, σ)| ∂d.χ ≤ 64 * amount o * d.e * total o R σ := hFb

  have hI1 : Integrable (fun z => I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z)
      d.χ := (integrable_const (2 * (price o k * amount o * total o R σ))).indicator hImeas
  have hI2 : Integrable (fun z => (price o k * amount o * total o R σ) * rise d z) d.χ :=
    hO'.1.const_mul (price o k * amount o * total o R σ)
  have hI3 : Integrable (fun z => price o k * |T.physical d R (z, σ)|) d.χ :=
    hFi.abs.const_mul (price o k)
  have hI12 : Integrable (fun z => I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z
      + (price o k * amount o * total o R σ) * rise d z) d.χ := hI1.add hI2
  have hgI : Integrable (fun z => I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z
        + (price o k * amount o * total o R σ) * rise d z
        + price o k * |T.physical d R (z, σ)|) d.χ := hI12.add hI3
  have hle1 := integral_mono_ae hint.abs hgI hpt
  have e1 : ∫ z, (I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z
      + (price o k * amount o * total o R σ) * rise d z
      + price o k * |T.physical d R (z, σ)|) ∂d.χ
      = ∫ z, (I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z
      + (price o k * amount o * total o R σ) * rise d z) ∂d.χ
        + ∫ z, price o k * |T.physical d R (z, σ)| ∂d.χ :=
    integral_add hI12 hI3
  have e2 : ∫ z, (I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z
      + (price o k * amount o * total o R σ) * rise d z) ∂d.χ
      = ∫ z, I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z ∂d.χ
        + ∫ z, (price o k * amount o * total o R σ) * rise d z ∂d.χ :=
    integral_add hI1 hI2
  have e3 : ∫ z, I.indicator (fun _ => 2 * (price o k * amount o * total o R σ)) z ∂d.χ
      = d.χ.real I * (2 * (price o k * amount o * total o R σ)) := by
    rw [integral_indicator_const _ hImeas, smul_eq_mul]
  have e4 : ∫ z, (price o k * amount o * total o R σ) * rise d z ∂d.χ
      = (price o k * amount o * total o R σ) * ∫ z, rise d z ∂d.χ :=
    integral_const_mul _ _
  have e5 : ∫ z, price o k * |T.physical d R (z, σ)| ∂d.χ
      = price o k * ∫ z, |T.physical d R (z, σ)| ∂d.χ :=
    integral_const_mul _ _
  have hmass' : d.χ.real I * (2 * (price o k * amount o * total o R σ))
      ≤ (8 * d.e) * (2 * (price o k * amount o * total o R σ)) :=
    mul_le_mul_of_nonneg_right hmass hc2
  have hrise' : (price o k * amount o * total o R σ) * ∫ z, rise d z ∂d.χ
      ≤ (price o k * amount o * total o R σ) * (2 * d.e) :=
    mul_le_mul_of_nonneg_left hO'.2 hc1
  have hphys' : price o k * ∫ z, |T.physical d R (z, σ)| ∂d.χ
      ≤ price o k * (64 * amount o * d.e * total o R σ) :=
    mul_le_mul_of_nonneg_left hFb' hP0
  linarith [hle1, e1, e2, e3, e4, e5, hmass', hrise', hphys']

end SKSharp.Short.Proofs
