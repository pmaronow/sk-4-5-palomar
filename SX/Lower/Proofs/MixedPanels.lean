module
public import SX.Lower.Statements.Mixed
public import ShortMixedSlotLimit
public import PlacementFlatten
public import PlacementProduct
public import HeatCubicAssignment

open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Lower.Proofs

open SKSharp.Heat SKSharp.Heat.Placement

private abbrev GoodA (S : Finset ClockLevel) (L : List ClockLevel) (τ : Times) : Prop :=
  (∀ q ∈ S, τ q = q) ∧ (∀ u ∈ L, ∀ q ∈ S, τ u ≠ q) ∧
    (∀ u ∈ L, ∀ v ∈ L, u ≠ v → τ u ≠ τ v)

private abbrev CleanA (S : Finset ClockLevel) (L : List ClockLevel) (σ : Times) : Prop :=
  (∀ q ∈ S, σ q = q) ∧ (∀ u ∈ L, σ u ∉ S) ∧ Set.InjOn σ {u | u ∈ L}

private theorem cleanA_of_goodA {S : Finset ClockLevel} {L : List ClockLevel} {τ : Times}
    (hG : GoodA S L τ) : CleanA S L τ :=
  ⟨hG.1, fun u hu hm => hG.2.1 u hu (τ u) hm rfl, fun u hu v hv e => by
    by_contra hne
    exact hG.2.2 u hu v hv hne e⟩

private theorem abs_integrateSlots_le {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) {K : ℝ} (hK : 0 ≤ K) (F : Times → ℝ) (us : List ClockLevel) :
    ∀ σ : Times, SlotsAE ν (fun τ => |F τ| ≤ K) us σ → |integrateSlots ν F us σ| ≤ K := by
  induction us with
  | nil => intro σ h; exact h
  | cons u us ih =>
    intro σ h
    have h' : ∀ᵐ r ∂ν, SlotsAE ν (fun τ => |F τ| ≤ K) us (Function.update σ u r) := h
    have hb : ∀ᵐ r ∂ν, ‖integrateSlots ν F us (Function.update σ u r)‖ ≤ K := by
      filter_upwards [h'] with r hr
      rw [Real.norm_eq_abs]
      exact ih _ hr
    have h2 := norm_integral_le_of_norm_le_const hb
    have h3 : K * ν.real univ ≤ K :=
      calc K * ν.real univ ≤ K * 1 := mul_le_mul_of_nonneg_left hm hK
        _ = K := mul_one K
    rw [Real.norm_eq_abs] at h2
    show |∫ r, integrateSlots ν F us (Function.update σ u r) ∂ν| ≤ K
    exact h2.trans h3

private theorem ae_ne_of_atomless {ν : Measure ClockLevel} (hν : ∀ p, ν {p} = 0)
    (q : ClockLevel) : ∀ᵐ z ∂ν, z ≠ q := by
  rw [ae_iff]
  simpa using hν q

private theorem ae_avoid {ν : Measure ClockLevel} (hν : ∀ p, ν {p} = 0)
    (l : List ClockLevel) : ∀ᵐ z ∂ν, ∀ q ∈ l, z ≠ q := by
  induction l with
  | nil => exact ae_of_all _ (fun z => by simp)
  | cons q l ih =>
    filter_upwards [ae_ne_of_atomless hν q, ih] with z h1 h2 q' hq'
    rcases List.mem_cons.mp hq' with e | hm
    · rw [e]; exact h1
    · exact h2 q' hm

private theorem ae_goodA {ν : Measure ClockLevel} (hν : ∀ p, ν {p} = 0) (S : Finset ClockLevel)
    (L : List ClockLevel) (hdis : ∀ u ∈ L, u ∉ S) : SlotsAE ν (GoodA S L) L id := by
  have h1 : SlotsAE ν (fun τ => ∀ q ∈ S, τ q = q) L id := by
    refine SlotsAE.if_invariant L id (fun τ => ∀ q ∈ S, τ q = q) (fun q _ => rfl) ?_
    intro u hu τ r ht q hq
    have hqu : q ≠ u := fun e => hdis u hu (by rw [← e]; exact hq)
    rw [Function.update_of_ne hqu]
    exact ht q hq
  have h2 : SlotsAE ν (fun τ => ∀ u ∈ L, ∀ q ∈ S, τ u ≠ q) L id := by
    refine SlotsAE.forall_list L L id (fun τ u => ∀ q ∈ S, τ u ≠ q) ?_
    intro u hu
    refine SlotsAE.mono L id (SlotsAE.forall_list S.toList L id (fun τ q => τ u ≠ q) ?_) ?_
    · intro q _
      exact SlotsAE.avoid_fixed hν L id u q hu
    · intro τ hτ q hq
      exact hτ q (Finset.mem_toList.mpr hq)
  have h3 : SlotsAE ν (fun τ => ∀ u ∈ L, ∀ v ∈ L, u ≠ v → τ u ≠ τ v) L id := by
    refine SlotsAE.forall_list L L id (fun τ u => ∀ v ∈ L, u ≠ v → τ u ≠ τ v) ?_
    intro u hu
    refine SlotsAE.forall_list L L id (fun τ v => u ≠ v → τ u ≠ τ v) ?_
    intro v _
    by_cases huv : u = v
    · exact SlotsAE.if_invariant L id (fun τ => u ≠ v → τ u ≠ τ v)
        (fun h => absurd huv h) (fun _ _ _ _ _ => fun h => absurd huv h)
    · exact (SlotsAE.avoid_pair hν L id u v huv (Or.inl hu)).mono L id (fun τ hτ _ => hτ)
  exact SlotsAE.mono L id (SlotsAE.and L id (SlotsAE.and L id h1 h2) h3)
    (fun τ hτ => ⟨hτ.1.1, hτ.1.2, hτ.2⟩)

private theorem clean_update_of_good (S : Finset ClockLevel) (L : List ClockLevel)
    (p : ClockLevel) (hp : p ∈ L) (hdis : ∀ u ∈ L, u ∉ S) (τ : Times)
    (hG : GoodA S (L.erase p) τ) (z : ClockLevel) (hzS : ∀ q ∈ S, z ≠ q)
    (hzτ : ∀ v ∈ L.erase p, z ≠ τ v) : CleanA S L (Function.update τ p z) := by
  have hpS : p ∉ S := hdis p hp
  have hmem : ∀ u ∈ L, u ≠ p → u ∈ L.erase p := fun u hu hne => (List.mem_erase_of_ne hne).2 hu
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have hqp : q ≠ p := fun e => hpS (by rw [← e]; exact hq)
    rw [Function.update_of_ne hqp]
    exact hG.1 q hq
  · intro u hu
    by_cases hup : u = p
    · rw [hup, Function.update_self]
      exact fun hm => hzS z hm rfl
    · rw [Function.update_of_ne hup]
      exact fun hm => hG.2.1 u (hmem u hu hup) (τ u) hm rfl
  · intro u hu v hv heq
    by_contra hne
    by_cases hup : u = p <;> by_cases hvp : v = p
    · exact hne (hup.trans hvp.symm)
    · rw [hup, Function.update_self, Function.update_of_ne hvp] at heq
      exact hzτ v (hmem v hv hvp) heq
    · rw [hvp, Function.update_self, Function.update_of_ne hup] at heq
      exact hzτ u (hmem u hu hup) heq.symm
    · rw [Function.update_of_ne hup, Function.update_of_ne hvp] at heq
      exact hG.2.2 u (hmem u hu hup) v (hmem v hv hvp) hne heq

private theorem ae_clean_update {ν : Measure ClockLevel} (hν : ∀ p, ν {p} = 0)
    (S : Finset ClockLevel) (L : List ClockLevel) (p : ClockLevel) (hp : p ∈ L)
    (hdis : ∀ u ∈ L, u ∉ S) (τ : Times) (hG : GoodA S (L.erase p) τ) :
    ∀ᵐ z ∂ν, CleanA S L (Function.update τ p z) := by
  filter_upwards [ae_avoid hν (S.toList ++ (L.erase p).map τ)] with z hz
  exact clean_update_of_good S L p hp hdis τ hG z
    (fun q hq => hz q (List.mem_append_left _ (Finset.mem_toList.mpr hq)))
    (fun v hv => hz (τ v) (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩)))

set_option maxHeartbeats 400000 in
public theorem MixedPanels : SKSharp.Low.MixedPanelsStatement := by
  unfold SKSharp.Low.MixedPanelsStatement SKSharp.Low.Sample.MixPanels
  intro hN P g c d X _hX hD hIn s B C
  have hN' : X.D.N = X.n - 1 + 1 := by
    have := X.hn
    rw [X.hN]
    omega
  have hν : ∀ p, freeMeasure X.D {p} = 0 :=
    (hN X.D (X.n - 1) (by have := X.hn; omega) hN' X.ht X.hc X.mass).2.2.1
  have hmass : freeMeasure X.D univ = ENNReal.ofReal (1 - X.D.s) :=
    QuantitativeFollowup.parisiFreeMeasure_univ X.D.profile.val X.D.s
  have hfin : IsFiniteMeasure (freeMeasure X.D) := ⟨by
    rw [hmass]
    exact ENNReal.ofReal_lt_top⟩
  have hm : (freeMeasure X.D).real univ ≤ 1 := by
    have hs0 : (0:ℝ) < X.D.s := X.D.floorRange.1
    have hs1 : X.D.s ≤ 1 / 2 := X.D.floorRange.2
    rw [measureReal_def, hmass, ENNReal.toReal_ofReal (by linarith)]
    linarith
  obtain ⟨hOut, hIn2⟩ := hIn s B C
  have hregC := (hD s B C).1
  have hL : C.R.freeSlots.Nodup := freeSlots_unique C.unused C.mem
  have hdisj : ∀ u ∈ C.R.freeSlots, u ∉ C.fixed := by
    intro u hu hm'
    have hd := freeSlots_disjoint C.unused C.mem hu
    have ht1 : u ≠ 1 := fun e => C.top (by
      have h := (freeSlots_sub C.mem).subset hu
      rwa [e] at h)
    change u ∈ insert 0 (insert 1 B.root.forkNodes) at hm'
    rw [Finset.mem_insert, Finset.mem_insert] at hm'
    rw [Finset.mem_insert, not_or] at hd
    rcases hm' with h | h | h
    · exact hd.1 h
    · exact ht1 h
    · exact hd.2 h
  have hdisj_rest : ∀ u ∈ C.R.freeSlots.erase C.pivot, u ∉ C.fixed :=
    fun u hu => hdisj u (List.mem_of_mem_erase hu)
  show |integrateSlots (freeMeasure X.D) C.term C.R.freeSlots id| ≤ _
  by_cases hp : C.pivot ∈ C.R.freeSlots
  ·
    have hperm : C.R.freeSlots.Perm (C.R.freeSlots.erase C.pivot ++ [C.pivot]) :=
      (List.perm_cons_erase hp).trans (List.perm_append_singleton _ _).symm
    have hint : integrateSlots (freeMeasure X.D) C.term C.R.freeSlots id
        = integrateSlots (freeMeasure X.D) C.term
            (C.R.freeSlots.erase C.pivot ++ [C.pivot]) id :=
      integrateSlots_perm hregC hperm hL id
    rw [hint, integrateSlots_append]
    have hid : GoodA C.fixed (C.R.freeSlots.erase C.pivot) id :=
      ⟨fun _ _ => rfl,
        fun u hu q hq e => hdisj_rest u hu (by have h : u = q := e; rw [h]; exact hq),
        fun u _ v _ hne e => hne e⟩
    have hK0 : 0 ≤ Sides.price (SKSharp.Low.depth s) d * B.cost g := by
      have hae := ae_clean_update hν C.fixed C.R.freeSlots C.pivot hp hdisj id hid
      exact (abs_nonneg _).trans (hIn2 hp id hae)
    have hSl : SlotsAE (freeMeasure X.D) (GoodA C.fixed (C.R.freeSlots.erase C.pivot))
        (C.R.freeSlots.erase C.pivot) id :=
      ae_goodA hν C.fixed _ hdisj_rest
    have hG : SlotsAE (freeMeasure X.D)
        (fun τ => |integrateSlots (freeMeasure X.D) C.term [C.pivot] τ| ≤
          Sides.price (SKSharp.Low.depth s) d * B.cost g)
        (C.R.freeSlots.erase C.pivot) id :=
      SlotsAE.mono _ id hSl (fun τ hτ =>
        hIn2 hp τ (ae_clean_update hν C.fixed C.R.freeSlots C.pivot hp hdisj τ hτ))
    exact abs_integrateSlots_le hm hK0 _ _ id hG
  ·
    have hGood : GoodA C.fixed C.R.freeSlots id :=
      ⟨fun _ _ => rfl,
        fun u hu q hq e => hdisj u hu (by have h : u = q := e; rw [h]; exact hq),
        fun u _ v _ hne e => hne e⟩
    have hK0 : 0 ≤ Sides.price (SKSharp.Low.depth s) d * B.cost g :=
      (abs_nonneg _).trans (hOut hp id (cleanA_of_goodA hGood))
    have hSl : SlotsAE (freeMeasure X.D) (GoodA C.fixed C.R.freeSlots) C.R.freeSlots id :=
      ae_goodA hν C.fixed _ hdisj
    have hSl2 : SlotsAE (freeMeasure X.D)
        (fun τ => |C.term τ| ≤ Sides.price (SKSharp.Low.depth s) d * B.cost g) C.R.freeSlots id :=
      SlotsAE.mono _ id hSl (fun τ hτ => hOut hp τ (cleanA_of_goodA hτ))
    exact abs_integrateSlots_le hm hK0 C.term _ id hSl2

end SKSharp.Lower.Proofs
