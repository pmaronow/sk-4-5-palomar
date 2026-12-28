module
public import SKUpper.Statements.IV.CurvatureCutsParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper

private theorem interval_between_closure {I : Set Level} (hI : IsIntervalPart I)
    {a b z : Level} (ha : a ∈ closure I) (hb : b ∈ closure I)
    (haz : a ≤ z) (hzb : z ≤ b) : z ∈ closure I := by
  rcases eq_or_lt_of_le haz with rfl | haz'
  · exact ha
  rcases eq_or_lt_of_le hzb with rfl | hzb'
  · exact hb
  have hleft : (Iio z ∩ I).Nonempty := (mem_closure_iff.mp ha) (Iio z) isOpen_Iio haz'
  have hright : (Ioi z ∩ I).Nonempty := (mem_closure_iff.mp hb) (Ioi z) isOpen_Ioi hzb'
  obtain ⟨x, hxz, hxI⟩ := hleft
  obtain ⟨y, hyz, hyI⟩ := hright
  have hseg : Icc x y ⊆ I := hI x hxI y hyI
  exact subset_closure (hseg ⟨hxz.le, hyz.le⟩)

private theorem lowerEnd_iff_eq_sInf {s : Set Level} (hs : s.Nonempty) (q : Level) :
    lowerEnd s q ↔ q = sInf s := by
  constructor
  · rintro ⟨_, hcl, hlow⟩
    apply le_antisymm
    · exact le_sInf hlow
    · by_contra hnot
      have hlt : q < sInf s := lt_of_not_ge hnot
      obtain ⟨y, hylt, hys⟩ := (mem_closure_iff.mp hcl) (Iio (sInf s)) isOpen_Iio hlt
      exact (not_lt_of_ge (sInf_le hys)) hylt
  · rintro rfl
    exact ⟨hs.ne_empty, sInf_mem_closure hs, fun y hy => sInf_le hy⟩

private theorem upperEnd_iff_eq_sSup {s : Set Level} (hs : s.Nonempty) (q : Level) :
    upperEnd s q ↔ q = sSup s := by
  constructor
  · rintro ⟨_, hcl, hupp⟩
    apply le_antisymm
    · by_contra hnot
      have hlt : sSup s < q := lt_of_not_ge hnot
      obtain ⟨y, hysup, hys⟩ := (mem_closure_iff.mp hcl) (Ioi (sSup s)) isOpen_Ioi hlt
      exact (not_lt_of_ge (le_sSup hys)) hysup
    · exact sSup_le hupp
  · rintro rfl
    exact ⟨hs.ne_empty, sSup_mem_closure hs, fun y hy => le_sSup hy⟩

private theorem intervalPart_ordConnected {s : Set Level} (hs : IsIntervalPart s) :
    s.OrdConnected := by
  constructor
  intro x hx y hy
  exact hs x hx y hy

private theorem variationCell_interval {D : Trial} {I : Set Level}
    (hI : IsIntervalPart I) (hV : MonotoneOn (nearVariation D I) I) (b : ℝ) (j : ℕ) :
    IsIntervalPart (variationCell D I b j) := by
  intro x hx y hy z hz
  have hzI : z ∈ I := (hI x hx.1 y hy.1) hz
  exact ⟨hzI, hx.2.1.trans (hV hx.1 hzI hz.1),
    (hV hzI hy.1 hz.2).trans_lt hy.2.2⟩

public theorem curvatureCutsVariationThresholdMesh_of_deps :
    CurvatureCutsVariationThresholdMeshStatement := by
  intro D I C v hC hv hcurv
  rcases hcurv with ⟨hCDF, hI, hImeas, hfcont, hfinite, hbound, hident⟩
  let f : Level → ℝ := rightCurvature D
  have hBV : BoundedVariationOn f (closure I) := by
    change eVariationOn f (closure I) ≠ ⊤
    exact ne_of_lt hfinite
  by_cases hIempty : I = ∅
  · have hclosure : closure I = ∅ := by simp [hIempty]
    constructor
    · intro x hx
      simp [hclosure] at hx
    constructor
    · intro x hx y hy hxy
      simp [hclosure] at hx
    constructor
    · intro x hx y hy hxy
      simp [hclosure] at hx
    intro b hb
    refine ⟨⟨∅, ∅⟩, ?_⟩
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        simp [hIempty, variationCell]
      · intro j hj
        simp at hj
      · intro p hp
        simp [hIempty] at hp
      · intro p
        simp
      · intro p hp j hj
        simp [hIempty] at hp
      · intro h
        exact ⟨rfl, rfl⟩
      · intro p hp
        simp [hIempty] at hp
    · simp
      positivity
  · have hIn : I.Nonempty := Set.nonempty_iff_ne_empty.mpr hIempty
    let a : Level := sInf I
    have ha_cl : a ∈ closure I := sInf_mem_closure hIn
    have hInf : (a : ℝ) = sInf {y : ℝ | ∃ q ∈ I, (q : ℝ) = y} := by
      rw [Set.Icc.coe_sInf (by norm_num : (0 : ℝ) ≤ 1) hIn]
      rfl
    have hIclLower : closure I ⊆ Ici a := by
      apply closure_minimal ?_ isClosed_Ici
      intro q hq
      exact sInf_le hq
    have hIccClosure (p : Level) (hp : p ∈ closure I) : Icc a p ⊆ closure I := by
      intro z hz
      exact interval_between_closure hI ha_cl hp hz.1 hz.2
    have hcut (p : Level) (hp : p ∈ closure I) :
        {x : Level | sInf {y : ℝ | ∃ q ∈ I, (q : ℝ) = y} ≤ (x : ℝ) ∧ x ≤ p} = Icc a p := by
      ext x
      simp only [mem_ofPred_eq, mem_Icc]
      rw [← hInf]
      exact Iff.rfl
    have hnear (p : Level) (hp : p ∈ closure I) :
        nearVariation D I p = (eVariationOn f (Icc a p)).toReal := by
      rw [nearVariation, hcut p hp]
    have hlebase (p : Level) (hp : p ∈ closure I) : a ≤ p := hIclLower hp
    have hcontV : ContinuousOn (fun p : Level => variationOnFromTo f (closure I) a p) (closure I) := by
      intro p hp
      rw [hBV.continuousWithinAt_variationOnFromTo_iff ha_cl hp]
      exact hfcont.continuousWithinAt hp
    have hvarEq (q : Level) (hq : q ∈ closure I) :
        nearVariation D I q = variationOnFromTo f (closure I) a q := by
      rw [hnear q hq, variationOnFromTo.eq_of_le f (closure I) (hlebase q hq)]
      simp [Set.inter_eq_right.mpr (hIccClosure q hq)]
    have hcontNear : ContinuousOn (nearVariation D I) (closure I) := by
      intro p hp
      exact (hcontV p hp).congr (fun q hq => hvarEq q hq) (hvarEq p hp)
    have hmonoNear : MonotoneOn (nearVariation D I) (closure I) := by
      intro x hx y hy hxy
      rw [hnear y hy, hnear x hx]
      have hxyv : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) =
          eVariationOn f (Icc a y) := by
        have h := eVariationOn.Icc_add_Icc f (s := univ) (hlebase x hx) hxy (mem_univ x)
        simpa only [univ_inter] using h
      have hfiniteX : eVariationOn f (Icc a x) ≠ ⊤ := by
        apply ne_top_of_le_ne_top hBV
        exact eVariationOn.mono f (hIccClosure x hx)
      have hfiniteXY : eVariationOn f (Icc x y) ≠ ⊤ := by
        apply ne_top_of_le_ne_top hBV
        exact eVariationOn.mono f (by
          intro z hz
          exact interval_between_closure hI hx hy hz.1 hz.2)
      have hadd := congrArg ENNReal.toReal hxyv
      rw [ENNReal.toReal_add hfiniteX hfiniteXY] at hadd
      have hnonneg : 0 ≤ (eVariationOn f (Icc x y)).toReal := ENNReal.toReal_nonneg
      linarith
    have hexact : ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y →
        nearVariation D I y - nearVariation D I x =
          (eVariationOn f (Icc x y)).toReal := by
      intro x hx y hy hxy
      rw [hnear y hy, hnear x hx]
      have hxyv : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) =
          eVariationOn f (Icc a y) := by
        have h := eVariationOn.Icc_add_Icc f (s := univ) (hlebase x hx) hxy (mem_univ x)
        simpa only [univ_inter] using h
      have hfiniteX : eVariationOn f (Icc a x) ≠ ⊤ := by
        apply ne_top_of_le_ne_top hBV
        exact eVariationOn.mono f (hIccClosure x hx)
      have hfiniteXY : eVariationOn f (Icc x y) ≠ ⊤ := by
        apply ne_top_of_le_ne_top hBV
        exact eVariationOn.mono f (by
          intro z hz
          exact interval_between_closure hI hx hy hz.1 hz.2)
      have hadd := congrArg ENNReal.toReal hxyv
      rw [ENNReal.toReal_add hfiniteX hfiniteXY] at hadd
      linarith
    have htotal : (eVariationOn f (closure I)).toReal ≤ C * v := by
      obtain ⟨p, hp⟩ := hIn
      have hbnd := hbound p (subset_closure hp)
      have habs : 0 ≤ |f p| := abs_nonneg _
      linarith
    have hFle (p : Level) (hp : p ∈ I) : nearVariation D I p ≤
        (eVariationOn f (closure I)).toReal := by
      rw [hnear p (subset_closure hp)]
      apply ENNReal.toReal_mono (ne_of_lt hfinite)
      exact eVariationOn.mono f (hIccClosure p (subset_closure hp))
    refine ⟨hcontNear, hmonoNear, hexact, ?_⟩
    intro b hb
    let δ : ℝ := b / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let T : ℝ := (eVariationOn f (closure I)).toReal
    have hT : 0 ≤ T := by dsimp [T]; exact ENNReal.toReal_nonneg
    have hTbound : T ≤ C * v := htotal
    let N : ℕ := ⌊T / δ⌋₊
    let cell : ℕ → Set Level := fun j => variationCell D I b j
    let indices : Finset ℕ := (Finset.range (N + 1)).filter fun j => (cell j).Nonempty
    have hcellIndex (j : ℕ) : j ∈ indices ↔ (cell j).Nonempty := by
      dsimp only [indices]
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, hc⟩
        exact hc
      · intro hc
        obtain ⟨p, hp⟩ := hc
        have hjδ : (j : ℝ) * δ ≤ nearVariation D I p := by
          simpa [cell, variationCell, δ] using hp.2.1
        have hjT : (j : ℝ) ≤ T / δ := (le_div_iff₀ hδ).2 (by
          dsimp [T]
          calc
            (j : ℝ) * δ ≤ nearVariation D I p := hjδ
            _ ≤ (eVariationOn f (closure I)).toReal := hFle p hp.1)
        have hjN : j ≤ N := Nat.le_floor hjT
        exact ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjN), ⟨p, hp⟩⟩
    have hFbounds (p : Level) (hp : p ∈ I) : 0 ≤ nearVariation D I p ∧
        nearVariation D I p ≤ T := by
      constructor
      · rw [hnear p (subset_closure hp)]
        exact ENNReal.toReal_nonneg
      · simpa [T] using hFle p hp
    have hexistsCell (p : Level) (hp : p ∈ I) : ∃ j ∈ indices, p ∈ cell j := by
      let j : ℕ := ⌊nearVariation D I p / δ⌋₊
      have hq0 : 0 ≤ nearVariation D I p / δ := div_nonneg (hFbounds p hp).1 hδ.le
      have hjlo : (j : ℝ) ≤ nearVariation D I p / δ := by
        dsimp [j]
        exact Nat.floor_le hq0
      have hjhi : nearVariation D I p / δ < (j : ℝ) + 1 := by
        dsimp [j]
        exact Nat.lt_floor_add_one _
      have hjl : (j : ℝ) * δ ≤ nearVariation D I p := (le_div_iff₀ hδ).mp hjlo
      have hjh : nearVariation D I p < ((j + 1 : ℕ) : ℝ) * δ := by
        have hh := (div_lt_iff₀ hδ).mp hjhi
        simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hh
      have hmem : p ∈ cell j := by
        change p ∈ variationCell D I b j
        simp only [variationCell, mem_ofPred_eq]
        refine ⟨hp, ?_, ?_⟩
        · simpa [δ] using hjl
        · simpa [δ, Nat.cast_add, Nat.cast_one] using hjh
      have hcell : (cell j).Nonempty := ⟨p, hmem⟩
      have hjT : (j : ℝ) ≤ T / δ := (le_div_iff₀ hδ).2 (by
        calc
          (j : ℝ) * δ ≤ nearVariation D I p := hjl
          _ ≤ T := (hFbounds p hp).2)
      have hjN : j ≤ N := Nat.le_floor hjT
      exact ⟨j, (hcellIndex j).2 hcell, hmem⟩
    have hcellUnique (p : Level) {j k : ℕ} (hj : p ∈ cell j) (hk : p ∈ cell k) : j = k := by
      have hjlo : (j : ℝ) * δ ≤ nearVariation D I p := by simpa [cell, variationCell, δ] using hj.2.1
      have hjhi : nearVariation D I p < ((j + 1 : ℕ) : ℝ) * δ := by simpa [cell, variationCell, δ] using hj.2.2
      have hklo : (k : ℝ) * δ ≤ nearVariation D I p := by simpa [cell, variationCell, δ] using hk.2.1
      have hkhi : nearVariation D I p < ((k + 1 : ℕ) : ℝ) * δ := by simpa [cell, variationCell, δ] using hk.2.2
      apply Nat.le_antisymm
      · by_contra hnot
        have hlt : k < j := Nat.lt_of_not_ge hnot
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        have hmul := mul_le_mul_of_nonneg_right hcast hδ.le
        linarith
      · by_contra hnot
        have hlt : j < k := Nat.lt_of_not_ge hnot
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        have hmul := mul_le_mul_of_nonneg_right hcast hδ.le
        linarith
    have hcellPart (j : ℕ) : IsIntervalPart (cell j) :=
      variationCell_interval hI (hmonoNear.mono subset_closure) b j
    have hcellMeas (j : ℕ) : MeasurableSet (cell j) :=
      (intervalPart_ordConnected (hcellPart j)).measurableSet
    have hcellVariation (j : ℕ) : (eVariationOn f (cell j)).toReal ≤ δ := by
      have hle : eVariationOn f (cell j) ≤ ENNReal.ofReal δ := by
        rw [eVariationOn.eq_biSup_inter_Icc]
        apply iSup_le
        intro pq
        apply iSup_le
        intro hpq
        have hpCell : pq.1 ∈ cell j := hpq.1
        have hqCell : pq.2 ∈ cell j := hpq.2.1
        have hpqOrd : pq.1 ≤ pq.2 := hpq.2.2
        have hreal : (eVariationOn f (Icc pq.1 pq.2)).toReal ≤ δ := by
          rw [← hexact pq.1 (subset_closure hpCell.1) pq.2 (subset_closure hqCell.1) hpqOrd]
          rcases hpCell with ⟨_, hplo, hphi⟩
          rcases hqCell with ⟨_, hqlo, hqhi⟩
          have hqhi' : nearVariation D I pq.2 < ((j : ℝ) + 1) * (b / 4) := by
            simpa [Nat.cast_add, Nat.cast_one] using hqhi
          have hphi' : nearVariation D I pq.1 < ((j : ℝ) + 1) * (b / 4) := by
            simpa [Nat.cast_add, Nat.cast_one] using hphi
          have hgap : nearVariation D I pq.2 - nearVariation D I pq.1 < b / 4 := by
            calc
              nearVariation D I pq.2 - nearVariation D I pq.1 <
                  ((j : ℝ) + 1) * (b / 4) - nearVariation D I pq.1 :=
                sub_lt_sub_right hqhi' _
              _ ≤ ((j : ℝ) + 1) * (b / 4) - (j : ℝ) * (b / 4) := by linarith [hplo]
              _ = b / 4 := by ring
          simpa [δ] using hgap.le
        have hfin : eVariationOn f (Icc pq.1 pq.2) ≠ ⊤ := by
          apply ne_top_of_le_ne_top hBV
          exact eVariationOn.mono f (by
            intro z hz
            exact interval_between_closure hI (subset_closure hpCell.1)
              (subset_closure hqCell.1) hz.1 hz.2)
        calc
          eVariationOn f (cell j ∩ Icc pq.1 pq.2) ≤ eVariationOn f (Icc pq.1 pq.2) :=
            eVariationOn.mono f inter_subset_right
          _ = ENNReal.ofReal (eVariationOn f (Icc pq.1 pq.2)).toReal :=
            (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hreal
      have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      simpa [ENNReal.toReal_ofReal hδ.le] using hle'
    let positions : Finset Level :=
      indices.image (fun j => sInf (cell j)) ∪ indices.image (fun j => sSup (cell j))
    let A : VariationMesh := ⟨indices, positions⟩
    have hpositions (p : Level) : p ∈ positions ↔
        ∃ j ∈ A.indices, lowerEnd (cell j) p ∨ upperEnd (cell j) p := by
      simp only [positions, A, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨j, hj, heq⟩ | ⟨j, hj, heq⟩)
        · exact ⟨j, hj, Or.inl ((lowerEnd_iff_eq_sInf ((hcellIndex j).1 hj) p).2 heq.symm)⟩
        · exact ⟨j, hj, Or.inr ((upperEnd_iff_eq_sSup ((hcellIndex j).1 hj) p).2 heq.symm)⟩
      · rintro ⟨j, hj, hend | hend⟩
        · exact Or.inl ⟨j, hj, (lowerEnd_iff_eq_sInf ((hcellIndex j).1 hj) p).1 hend |>.symm⟩
        · exact Or.inr ⟨j, hj, (upperEnd_iff_eq_sSup ((hcellIndex j).1 hj) p).1 hend |>.symm⟩
    have hcount : (A.indices.card : ℝ) ≤ 1 + 4 * C * v / b := by
      have hcard : A.indices.card ≤ (Finset.range (N + 1)).card := by
        simpa [A, indices] using Finset.card_filter_le (Finset.range (N + 1))
          (fun j => (cell j).Nonempty)
      have hN : (N : ℝ) ≤ T / δ := by
        dsimp [N]
        exact Nat.floor_le (div_nonneg hT hδ.le)
      have hratio : C * v / δ = 4 * C * v / b := by
        dsimp [δ]
        field_simp [ne_of_gt hb]
      calc
        (A.indices.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [Finset.card_range] using hcard)
        _ = 1 + (N : ℝ) := by norm_cast; ring
        _ ≤ 1 + T / δ := by linarith
        _ ≤ 1 + C * v / δ := by
          gcongr
        _ = 1 + 4 * C * v / b := by rw [hratio]
    refine ⟨A, ?_, hcount⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      exact hcellIndex j
    · intro j hj
      exact ⟨hcellMeas j, hcellPart j, hcellVariation j⟩
    · intro p hp
      obtain ⟨j, hj, hpj⟩ := hexistsCell p hp
      refine ⟨j, ⟨hj, hpj⟩, ?_⟩
      intro k hk
      exact (hcellUnique p hpj hk.2).symm
    · exact hpositions
    · intro p hp j hval
      have hupper : nearVariation D I p < ((j + 1 : ℕ) : ℝ) * (b / 4) := by
        rw [hval]
        have hsucc : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
        exact mul_lt_mul_of_pos_right hsucc (by linarith [hb])
      have hmem : p ∈ cell j := by
        change p ∈ variationCell D I b j
        simp only [variationCell, mem_ofPred_eq]
        exact ⟨hp, by rw [hval], hupper⟩
      exact hmem
    · intro hempty
      exact False.elim (hIempty hempty)
    · intro p hsingle
      have hple : p ∈ I := by simp [hsingle]
      have hpa : a = p := by simp [a, hsingle]
      have hFzero : nearVariation D I p = 0 := by
        rw [hnear p (subset_closure hple), hpa]
        simp
      have hδpos : 0 < b / 4 := by linarith
      have hcell0 : p ∈ cell 0 := by
        change p ∈ variationCell D I b 0
        simp [variationCell, hple, hFzero, hδpos]
      have hcellZero : cell 0 = ({p} : Set Level) := by
        ext q
        constructor
        · intro hq
          have hqp : q = p := by simpa [hsingle] using hq.1
          exact Set.mem_singleton_iff.mpr hqp
        · intro hq
          have hqp : q = p := Set.mem_singleton_iff.mp hq
          subst q
          exact hcell0
      have hindicesSingleton : A.indices = {0} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          obtain ⟨q, hq⟩ := (hcellIndex j).1 hj
          have hqp : q = p := by simpa [hsingle] using hq.1
          subst q
          have hlow := hq.2.1
          rw [hFzero] at hlow
          by_contra hne
          have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hne
          have hjreal : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          have hprod : 0 < (j : ℝ) * (b / 4) := mul_pos (by linarith) hδpos
          linarith
        · intro hj
          subst j
          exact (hcellIndex 0).2 ⟨p, hcell0⟩
      constructor
      · exact hindicesSingleton
      · ext q
        rw [hpositions]
        constructor
        · rintro ⟨j, hj, hend⟩
          rw [hindicesSingleton] at hj
          have hj0 : j = 0 := Finset.mem_singleton.mp hj
          subst j
          have hnon : (cell 0).Nonempty := ⟨p, hcell0⟩
          have heq : q = p := by
            rcases hend with hl | hu
            · have hh := (lowerEnd_iff_eq_sInf hnon q).1 hl
              simpa [hcellZero] using hh
            · have hh := (upperEnd_iff_eq_sSup hnon q).1 hu
              simpa [hcellZero] using hh
          exact Finset.mem_singleton.mpr heq
        · intro hq
          have hqp : q = p := Finset.mem_singleton.mp hq
          subst q
          have hnon : (cell 0).Nonempty := ⟨p, hcell0⟩
          refine ⟨0, ?_, Or.inl ?_⟩
          · rw [hindicesSingleton]
            simp
          · exact (lowerEnd_iff_eq_sInf hnon p).2 (by simp [hcellZero])
end SKUpper
