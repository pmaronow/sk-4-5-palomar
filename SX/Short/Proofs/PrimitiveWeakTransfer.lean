module
public import SX.Short.Statements.PrimitiveBV

@[expose] public section
open MeasureTheory Set Filter Topology SKUpper
open scoped Classical

namespace SKSharp.Short.Proofs

private theorem pw_lt_snoc {L : List Level} {a t : Level}
    (h : (L ++ [a]).Pairwise (· < ·)) (hat : a < t) :
    (L ++ [t]).Pairwise (· < ·) := by
  rw [List.pairwise_append] at h ⊢
  refine ⟨h.1, List.pairwise_singleton _ _, ?_⟩
  intro p hp q hq
  rw [List.mem_singleton] at hq
  subst hq
  exact lt_trans (h.2.2 p hp a (List.mem_singleton_self a)) hat

private theorem pw_le_snoc {L : List Level} {a t : Level}
    (h : (L ++ [a]).Pairwise (· ≤ ·)) (hat : a ≤ t) :
    (L ++ [t]).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append] at h ⊢
  refine ⟨h.1, List.pairwise_singleton _ _, ?_⟩
  intro p hp q hq
  rw [List.mem_singleton] at hq
  subst hq
  exact le_trans (h.2.2 p hp a (List.mem_singleton_self a)) hat

private theorem mem_Ioo_snoc {L : List Level} {a t : Level}
    (h : ∀ p ∈ L ++ [a], p ∈ Ioo (0:Level) 1) (ht : t ∈ Ioo (0:Level) 1) :
    ∀ p ∈ L ++ [t], p ∈ Ioo (0:Level) 1 := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p (List.mem_append_left _ hp)
  · rw [List.mem_singleton] at hp
    subst hp
    exact ht

private theorem strict_other {h : ℕ} {x : (Fin h → Level) × Level} {t : Level}
    (hs : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1)
    (hxt : x.2 < t) (ht : t ∈ Ioo (0:Level) 1) :
    (List.ofFn x.1 ++ [t]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [t], p ∈ Ioo (0:Level) 1 :=
  ⟨pw_lt_snoc hs.1 hxt, mem_Ioo_snoc hs.2 ht⟩

private theorem weak_other {h : ℕ} {x : (Fin h → Level) × Level} {t : Level}
    (hs : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1)
    (hxt : x.2 ≤ t) (ht : t ∈ Ioo (0:Level) 1) :
    (List.ofFn x.1 ++ [t]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [t], p ∈ Ioo (0:Level) 1 :=
  ⟨pw_le_snoc hs.1 hxt, mem_Ioo_snoc hs.2 ht⟩

private theorem cost_tendsto {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r}
    (hLim : SKSharp.Primitive.Limit o)
    (G : SKSharp.Primitive.test o) (hG : SKSharp.Primitive.bounded o G)
    (x y : SKSharp.Primitive.oldTimes o) (xs ys : ℕ → SKSharp.Primitive.oldTimes o)
    (hx : SKSharp.Primitive.weak o x) (hy : SKSharp.Primitive.weak o y)
    (hxs : ∀ i, SKSharp.Primitive.strict o (xs i))
    (hxT : Tendsto xs atTop (𝓝 x)) (hyT : Tendsto ys atTop (𝓝 y))
    (hev : ∀ᶠ i in atTop, SKSharp.Primitive.strict o (ys i)) :
    Tendsto (fun i => SKSharp.Primitive.value o (ys i) G - SKSharp.Primitive.value o (xs i) G)
      atTop (𝓝 (SKSharp.Primitive.value o y G - SKSharp.Primitive.value o x G)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hys : ∀ i, SKSharp.Primitive.strict o (ys (i + N)) :=
    fun i => hN (i + N) (by omega)
  have h1 : Tendsto (fun i => SKSharp.Primitive.value o (ys (i + N)) G) atTop
      (𝓝 (SKSharp.Primitive.value o y G)) :=
    hLim y hy G hG (fun i => ys (i + N)) hys (hyT.comp (tendsto_add_atTop_nat N))
  have h2 : Tendsto (fun i => SKSharp.Primitive.value o (ys i) G) atTop
      (𝓝 (SKSharp.Primitive.value o y G)) :=
    (tendsto_add_atTop_iff_nat (f := fun j => SKSharp.Primitive.value o (ys j) G) N).1 h1
  exact h2.sub (hLim x hx G hG xs hxs hxT)

public theorem PrimitiveWeakTransfer : SKSharp.Primitive.WeakTransferStatement := by
  intro β r o Z _ d hLim hApp k hPrice
  obtain ⟨-, hPall⟩ := hPrice
  obtain ⟨u, hu, hae⟩ := hApp
  have hM : MeasurableSet (SKSharp.Primitive.moving d) := by
    have h1 : Measurable fun z => (d.x z).2 := measurable_snd.comp d.mx
    have hEq : SKSharp.Primitive.moving d =
        {z | (d.x z).2 < d.t z} ∪ {z | d.t z < (d.x z).2} := by
      ext z
      constructor
      · intro hz
        exact lt_or_gt_of_ne hz
      · rintro (hz | hz)
        · exact ne_of_lt hz
        · exact ne_of_gt hz
    rw [hEq]
    exact (measurableSet_lt h1 d.mt).union (measurableSet_lt d.mt h1)
  have hA : ∀ᵐ z ∂(d.χ.restrict (SKSharp.Primitive.moving d)),
      SKSharp.shortFreshWindow (d.x z) (d.t z) (d.lo z) (d.hi z) ∧
        ∀ y, |d.G z y| ≤ o.C :=
    ae_restrict_of_ae (d.good.mono fun z hz => ⟨hz.1, hz.2.2⟩)
  have hB : ∀ i, ∀ᵐ z ∂(d.χ.restrict (SKSharp.Primitive.moving d)),
      SKSharp.shortFreshWindow ((u i).x z) ((u i).t z) ((u i).lo z) ((u i).hi z) ∧
        SKSharp.Primitive.strict o ((u i).x z) := by
    intro i
    have hS : ∀ᵐ z ∂(u i).χ, SKSharp.Primitive.strict o ((u i).x z) := ((hu i).1).1
    have hW : ∀ᵐ z ∂(u i).χ,
        SKSharp.shortFreshWindow ((u i).x z) ((u i).t z) ((u i).lo z) ((u i).hi z) :=
      (u i).good.mono fun z hz => hz.1
    rw [(hu i).2.1] at hS hW
    exact hW.and hS
  have hC := ae_all_iff.2 hB
  have hPu : ∀ i, Integrable (fun z => (u i).cost z)
      (d.χ.restrict (SKSharp.Primitive.moving d)) ∧
      SKSharp.UpperFlank.listAbs (d.χ.restrict (SKSharp.Primitive.moving d)) (fun z => (u i).cost z) ≤
        SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * d.e * r.V := by
    intro i
    have h : Integrable (u i).cost (u i).χ ∧ SKSharp.UpperFlank.listAbs (u i).χ (u i).cost ≤
        SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * (u i).e * r.V :=
      hPall (u i) (hu i).1
    rw [(hu i).2.1, (hu i).2.2] at h
    exact h
  have hB0 : 0 ≤ SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * d.e * r.V := by
    have h0 := (hPu 0).2
    unfold SKSharp.UpperFlank.listAbs at h0
    exact le_trans (integral_nonneg fun z => abs_nonneg _) h0
  have hTend : ∀ᵐ z ∂(d.χ.restrict (SKSharp.Primitive.moving d)),
      Tendsto (fun i => (u i).cost z) atTop (𝓝 (d.cost z)) := by
    filter_upwards [hA, hC, ae_restrict_mem hM, hae] with z hA1 hC1 hzM hae1
    obtain ⟨hGeq, hTx, hTo⟩ := hae1
    have hz' : (d.x z).2 ≠ d.t z := hzM
    obtain ⟨hwin, hbd⟩ := hA1
    obtain ⟨pw, mem, hxt, ht, -⟩ := hwin
    have hxw : (List.ofFn (d.x z).1 ++ [(d.x z).2]).Pairwise (· ≤ ·) ∧
        ∀ p ∈ List.ofFn (d.x z).1 ++ [(d.x z).2], p ∈ Ioo (0:Level) 1 :=
      ⟨pw, fun p hp => (mem p hp).1⟩
    have hyw := weak_other hxw hxt ht
    have hxs : ∀ i, SKSharp.Primitive.strict o ((u i).x z) := fun i => (hC1 i).2
    have hlt0 : (d.x z).2 < d.t z := lt_of_le_of_ne hxt hz'
    have h1 : Tendsto (fun i => ((u i).x z).2) atTop (𝓝 (d.x z).2) :=
      (continuous_snd.tendsto _).comp hTx
    have h2 : Tendsto (fun i => (u i).t z) atTop (𝓝 (d.t z)) :=
      (continuous_snd.tendsto _).comp hTo
    have hev : ∀ᶠ i in atTop, SKSharp.Primitive.strict o ((u i).other z) := by
      filter_upwards [h1.eventually_lt h2 hlt0] with i hi
      obtain ⟨hwi, hsi⟩ := hC1 i
      obtain ⟨-, -, -, hti, -⟩ := hwi
      exact strict_other (x := (u i).x z) hsi hi hti
    have key := cost_tendsto hLim (d.G z) hbd (d.x z) (d.other z)
      (fun i => (u i).x z) (fun i => (u i).other z) hxw hyw hxs hTx hTo hev
    have key2 : Tendsto
        (fun i => SKSharp.Primitive.value o ((u i).other z) ((u i).G z)
          - SKSharp.Primitive.value o ((u i).x z) ((u i).G z))
        atTop (𝓝 (d.cost z)) := by
      simp only [hGeq]
      exact key
    exact key2
  have hcost : ∀ᵐ z ∂(d.χ.restrict (SKSharp.Primitive.moving d)),
      Tendsto (fun i => ENNReal.ofReal |(u i).cost z|) atTop
        (𝓝 (ENNReal.ofReal |d.cost z|)) :=
    hTend.mono fun z hz =>
      ENNReal.tendsto_ofReal ((continuous_abs.tendsto (d.cost z)).comp hz)
  have hfat : ∫⁻ z, ENNReal.ofReal |d.cost z| ∂(d.χ.restrict (SKSharp.Primitive.moving d)) ≤
      ENNReal.ofReal (SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * d.e * r.V) := by
    have hmeas : ∀ i, AEMeasurable (fun z => ENNReal.ofReal |(u i).cost z|)
        (d.χ.restrict (SKSharp.Primitive.moving d)) :=
      fun i => ((hPu i).1.abs.aemeasurable).ennreal_ofReal
    have hF := lintegral_liminf_le' (u := atTop) hmeas
    have hEq : ∫⁻ z, ENNReal.ofReal |d.cost z| ∂(d.χ.restrict (SKSharp.Primitive.moving d)) =
        ∫⁻ z, liminf (fun i => ENNReal.ofReal |(u i).cost z|) atTop
          ∂(d.χ.restrict (SKSharp.Primitive.moving d)) :=
      lintegral_congr_ae (hcost.mono fun z hz => hz.liminf_eq.symm)
    have hbound : ∀ i, ∫⁻ z, ENNReal.ofReal |(u i).cost z|
        ∂(d.χ.restrict (SKSharp.Primitive.moving d)) ≤
        ENNReal.ofReal (SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * d.e * r.V) := by
      intro i
      have e := ofReal_integral_eq_lintegral_ofReal (hPu i).1.abs
        (ae_of_all _ fun z => abs_nonneg _)
      rw [← e]
      exact ENNReal.ofReal_le_ofReal (hPu i).2
    rw [hEq]
    refine hF.trans ?_
    exact (liminf_le_liminf (u := fun _ =>
      ENNReal.ofReal (SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * d.e * r.V))
      (Eventually.of_forall hbound)).trans_eq (liminf_const _)
  have hzero : ∀ z, z ∉ SKSharp.Primitive.moving d → d.cost z = 0 := by
    intro z hz
    have h : (d.x z).2 = d.t z := by
      by_contra hne
      exact hz hne
    have e : d.other z = d.x z := Prod.ext rfl h.symm
    show SKSharp.Primitive.value o (d.other z) (d.G z)
      - SKSharp.Primitive.value o (d.x z) (d.G z) = 0
    rw [e, sub_self]
  have hνint : Integrable (fun z => d.cost z) (d.χ.restrict (SKSharp.Primitive.moving d)) := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hPu i).1.aestronglyMeasurable) hTend, ?_⟩
    show ∫⁻ z, ‖d.cost z‖ₑ ∂(d.χ.restrict (SKSharp.Primitive.moving d)) < ⊤
    calc ∫⁻ z, ‖d.cost z‖ₑ ∂(d.χ.restrict (SKSharp.Primitive.moving d))
        = ∫⁻ z, ENNReal.ofReal |d.cost z| ∂(d.χ.restrict (SKSharp.Primitive.moving d)) :=
          lintegral_congr fun z => by rw [Real.enorm_eq_ofReal_abs]
      _ < ⊤ := lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
  have hχint : Integrable d.cost d.χ := by
    have hind : (SKSharp.Primitive.moving d).indicator d.cost = d.cost := by
      funext z
      by_cases hz : z ∈ SKSharp.Primitive.moving d
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz]
        exact (hzero z hz).symm
    rw [← hind]
    exact (integrable_indicator_iff hM).2 hνint
  have hbd : SKSharp.UpperFlank.listAbs d.χ d.cost ≤
      SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * d.e * r.V := by
    have hfn : (fun z => |d.cost z|) =
        (SKSharp.Primitive.moving d).indicator (fun z => |d.cost z|) := by
      funext z
      by_cases hz : z ∈ SKSharp.Primitive.moving d
      · exact (indicator_of_mem hz (fun z => |d.cost z|)).symm
      · rw [indicator_of_notMem hz, hzero z hz, abs_zero]
    have hint : ∫ z, |d.cost z| ∂(d.χ.restrict (SKSharp.Primitive.moving d)) ≤
        SKSharp.Primitive.price o k * o.C * o.b ^ (o.a - 2) * d.e * r.V :=
      (ENNReal.ofReal_le_ofReal_iff hB0).1 (by
        rw [ofReal_integral_eq_lintegral_ofReal hνint.abs (ae_of_all _ fun z => abs_nonneg _)]
        exact hfat)
    show ∫ z, |d.cost z| ∂d.χ ≤ _
    rw [hfn, integral_indicator hM]
    exact hint
  exact ⟨hχint, hbd⟩

end SKSharp.Short.Proofs
