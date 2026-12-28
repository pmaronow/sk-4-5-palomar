module
public import SX.EarlyLong.Statements.Variation

@[expose] public section
open MeasureTheory Set SKUpper
open scoped Classical ENNReal

namespace SKSharp.EL
noncomputable section
open Heat.Placement

private theorem variation_of_increments {S : Set Level} {f E : Level → ℝ} {b : ℝ}
    (hb : ∀ x ∈ S, E x ∈ Icc 0 b)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → |f y - f x| ≤ E y - E x) :
    eVariationOn f S ≤ ENNReal.ofReal b := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, hs⟩ => ?_
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, (E (u (i+1)) - E (u i)) :=
      Finset.sum_le_sum fun i _ => h _ (hs i) _ (hs _) (hu (Nat.le_succ i))
    _ = E (u n) - E (u 0) := Finset.sum_range_sub (fun i => E (u i)) n
    _ ≤ b := (sub_le_self _ (hb _ (hs 0)).1).trans (hb _ (hs n)).2

private theorem physical_variation_of_parts (cut : VariationCutStatement)
    (amp : VariationAmplitudeStatement) (move : VariationMoveStatement)
    (energy : VariationEnergyStatement) (terminal : VariationTerminalStatement)
    (s : Site) (r : VRoute) (hr : r.Ready) (σ : Times) (hn : 0 ≤ r.charge s σ) :
    VBound (r.cell σ) (r.physical s σ) (r.charge s σ) := by
  refine ⟨amp s r hr σ, ?_⟩
  by_cases h : (r.cell σ).Nonempty
  · obtain ⟨f⟩ := cut r hr σ h
    by_cases ht : ∃ a b, f.uses a b
    · obtain ⟨a,b,hu⟩ := ht
      apply variation_of_increments (terminal s r hr σ f a b hu)
      intro x hx y hy hxy
      rw [(move s r hr σ f x hx y hy hxy).2 a b hu]
      exact energy s r hr σ f a b hu x hx y hy hxy
    · apply variation_of_increments (E := fun _ => 0) (fun _ _ => ⟨le_rfl,hn⟩)
      intro x hx y hy hxy
      rw [(move s r hr σ f x hx y hy hxy).1 ht,abs_zero,sub_zero]
  · apply variation_of_increments (E := fun _ => 0) (fun _ _ => ⟨le_rfl,hn⟩)
    exact fun x hx => (h ⟨x,hx⟩).elim

private theorem VBound.mono {S : Set Level} {f : Level → ℝ} {b c : ℝ}
    (h : VBound S f b) (hbc : b ≤ c) : VBound S f c :=
  ⟨fun x hx => (h.1 x hx).trans hbc, h.2.trans (ENNReal.ofReal_le_ofReal hbc)⟩

private theorem VBound.mul {S : Set Level} {f g : Level → ℝ} {a b : ℝ}
    (h : VBound S f a) (k : VBound S g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    VBound S (fun q => f q * g q) ((a+a)*b) := by
  obtain ⟨p,v⟩ := SKUpper.Route.singleForkWeightedCell_variation ha ha hb k.1 k.2 h.1 h.2
  exact ⟨fun q hq => (p q hq).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right ha) hb), v⟩

private theorem VBound.indicator {S : Set Level} {f : Level → ℝ} {b : ℝ}
    (h : VBound S f b) (ho : S.OrdConnected) (hb : 0 ≤ b) :
    VBound univ (S.indicator f) (b+2*b) := by
  obtain ⟨p,v⟩ := SKUpper.Route.singleForkOrderedCell_indicator_variation ho f hb hb h.1 h.2
  exact ⟨fun q _ => (p q).trans (le_add_of_nonneg_right (by positivity)),v⟩

private def panelCap (k : ℝ) : ℝ :=
  let w : ℝ := 4 * 12^4
  3 * ((w+w) * (k+k))

private theorem integrated_variation_of_parts (slots : VariationSlotsStatement)
    (integral : VariationIntegralStatement) (s : Site) (r : VRoute) (hr : r.Ready)
    {k : ℝ} (hk : 0 ≤ k)
    (hw : ∀ σ, VBound (r.cell σ) (r.weight s σ) (4 * 12^4))
    (hs : ∀ σ, VBound (r.cell σ) (r.scalar s σ) k)
    (hp : ∀ σ, 0 ≤ r.charge s σ → VBound (r.cell σ) (r.physical s σ) (r.charge s σ)) :
    VBound univ (r.value s) (panelCap k * defect s.D) := by
  obtain ⟨hf,hg,hn,hc⟩ := slots s r hr
  let _ : IsFiniteMeasure (freeMeasure s.D) := by unfold freeMeasure; infer_instance
  have hb : 0 ≤ panelCap k := by unfold panelCap; positivity
  apply VBound.mono _ (mul_le_mul_of_nonneg_left hc hb)
  apply integral _ _ _ _ _ hb hf hg hn
  intro σ
  have hd := hn σ
  have hp' := (hs σ).mul (hp σ hd) hk hd
  have hm := (hw σ).mul hp' (by positivity) (by positivity)
  refine (hm.indicator (hr.ordered σ) (by positivity)).mono ?_
  unfold panelCap
  exact le_of_eq (by ring)

private theorem primitive_of_bound (s : Site) {b : ℝ} (hb : 0 ≤ b)
    (h : VBound univ (physicalInterior.indicator (s.term 3)) b) :
    ∃ P : Level → ℝ, Measurable P ∧ BddAbove (range fun t => |P t|) ∧
      eVariationOn P univ < ⊤ ∧ scalarPrimitiveBV P ≤ 2*b ∧
      ∀ q : Level, prescribedOriginal s.D q → P (varianceMap s.D q) = -s.term 3 q := by
  obtain ⟨e,he⟩ := s.clock.2.2.2.1
  let F := physicalInterior.indicator (s.term 3)
  let P (t : Level) := -F (e.symm t)
  have hm : Monotone e.symm := by
    intro x y hxy
    apply s.clock.2.2.2.2.1.le_iff_le.mp
    rwa [← he,← he,e.apply_symm_apply,e.apply_symm_apply]
  have hv : eVariationOn P univ ≤ ENNReal.ofReal b := by
    have hh : eVariationOn P univ = eVariationOn (F ∘ e.symm) univ := by
      simp only [P,eVariationOn,Function.comp_apply,edist_neg_neg]
    rw [hh]
    exact (eVariationOn.comp_le_of_monotoneOn F e.symm (hm.monotoneOn univ)
      (mapsTo_univ _ _)).trans h.2
  have hf : eVariationOn P univ < ⊤ := hv.trans_lt ENNReal.ofReal_lt_top
  have hu : b ∈ upperBounds (range fun t => |P t|) := by
    rintro _ ⟨x,rfl⟩
    change |-F (e.symm x)| ≤ b
    rw [abs_neg]
    exact h.1 _ (mem_univ _)
  refine ⟨P,BoundedVariationOn.measurable hf.ne,⟨b,hu⟩,hf,?_,?_⟩
  · have hv' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
      (ENNReal.toReal_ofReal hb)
    rw [scalarPrimitiveBV,two_mul]
    exact add_le_add (csSup_le (range_nonempty _) hu) hv'
  · intro q hq
    unfold P F
    rw [← he,e.symm_apply_apply,indicator_of_mem hq.1]

theorem primitive_of_leaves (rows : VariationRowsStatement)
    (coords : VariationCoordinatesStatement) (cut : VariationCutStatement)
    (amp : VariationAmplitudeStatement) (move : VariationMoveStatement)
    (energy : VariationEnergyStatement) (terminal : VariationTerminalStatement)
    (weight : VariationWeightStatement) (scalar : VariationScalarStatement)
    (slots : VariationSlotsStatement) (integral : VariationIntegralStatement)
    (sum : VariationSumStatement) : PrimitiveStatement := by
  intro β hβ
  obtain ⟨k,hk,hscalar⟩ := scalar β hβ
  let c := β^4 * 22^4 * panelCap k
  have hp : 0 ≤ panelCap k := by unfold panelCap; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨max 1 (2*c), le_max_left _ _, ?_⟩
  intro s hs
  obtain ⟨L,n,hL⟩ := rows s
  have h : VBound univ (physicalInterior.indicator (s.term 3)) (c * defect s.D) := by
    rw [funext hL]
    apply sum β hβ (panelCap k) hp s hs L n
    intro r _
    have hr := coords r
    exact integrated_variation_of_parts slots integral s r hr (zero_le_one.trans hk)
      (weight s r hr) (hscalar s hs r hr)
      (physical_variation_of_parts cut amp move energy terminal s r hr)
  have hd : 0 ≤ defect s.D :=
    QuantitativePaper.vectorInterpolationDefect_nonneg s.D.positiveSize s.D.profile.val s.D.s s.D.β
      (oldTime s.D) (oldTimeBound s.D)
  obtain ⟨P,hm,hu,hv,hp',he⟩ := primitive_of_bound s (mul_nonneg hc hd) h
  refine ⟨P,hm,hu,hv,hp'.trans ?_,he⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd

end
end SKSharp.EL
