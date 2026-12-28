module
public import UQPanelFrame
public import HeatTwoBoxes

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity MarkedNames
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable {O : Type} {k n : ℕ}
  {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {a b : Name O}
  {A : CompactTree (Name O)} {R : Route (Name O)} {i j : ℕ} {r s : Fin k} {x : Name O}
  {p p' : Level}

theorem frame_internal_avoids (hf : Frame R.tree p A a b S T)
    {u : Level} (hu : u ∈ (T s).forkNodes) : S.avoidsWindow {u} := by
  have hMem : u ∈ (.fork p (indexedForest T) : CompactTree (Name O)).windowForks univ := by
    apply (CompactTree.mem_windowForks _ _ _).mpr
    exact ⟨Set.mem_univ _,Finset.mem_insert_of_mem (indexed_node T s hu)⟩
  have hn := hf.levels
  rw [hf.plug,plug_slots,Multiset.nodup_add] at hn
  refine Placement.avoids (fun v hv hv' => ?_)
  have he : v = u := hv
  subst v
  exact Multiset.disjoint_left.mp hn.2.2 hv' hMem

theorem frame_internal_retime_spine (hf : Frame R.tree p A a b S T)
    {u : Level} (hu : u ∈ (T s).forkNodes) (σ : Times) (w : Level) :
    S.retimeClocks (Function.update σ u w) = S.retimeClocks σ :=
  S.retime_congr_of_avoidsWindow _ _ (fun q hq => Function.update_of_ne
    (show q ≠ u from hq) w σ) (frame_internal_avoids hf hu)

theorem pairMovement_mixed_slot_price (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (hν : ∀ q, freeMeasure D {q} = 0) (Q : CompactRow n) (a₀ b₀ : O)
    (hf : Frame R.tree p A a b S T) (hp : p ∈ A.forkNodes)
    (σ : Times) (hpp : σ p≤p') (G : (O → Configuration D.N) → ℝ)
    (hG : SideTest D (S.retimeClocks σ) G) {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ v, |G v| ≤ L)
    (hrs : r ≠ s) (he : OutsideOne S T i r x) (hl : Inside T j s)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ τ, |panelCoefficient D Q a₀ b₀ {i,j} R τ| ≤ K)
    {v B : ℝ} (hBand : p' ∈ cutoffBand v)
    (hEarlier : σ (exteriorDeparture 0 S x) ≤ σ p → (∫ u, (terminalIncrement D (σ p) p' u)^2
      ∂Path.branchLaw D (σ (exteriorDeparture 0 S x))) ≤ B) :
    |integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ G R i j p p')
        [internalTime (T s) j] σ| ≤ 2*K*L*√B*√(bandScoreEnergy D v) := by
  let u := internalTime (T s) j
  let τ (w : Level) := Function.update σ u w
  let F (w : Level) := commonPairCoefficient D Q a₀ b₀ R i j p p' (τ w)
  let G₀ := sideExteriorWeight D (S.retimeClocks σ) x (fun ζ => G (old (sideSpin D (S.retimeClocks σ) ζ)))
  let z := σ (exteriorDeparture 0 S x)
  let I := mixedArmPairing D hN ht z (σ p) p' G₀
  let E (w : Level) := StrictAt 0 (R.tree.retimeClocks (τ w)) ∧
    StrictAt 0 (R.tree.retimeClocks (Function.update (τ w) p p'))
  have hU : u ∈ (T s).forkNodes := frame_slot hf hl
  have hpU : p ≠ u := fun eq => hf.late _ hp (indexed_node T s (eq.symm ▸ hU))
  have hτp (w : Level) : τ w p = σ p := Function.update_of_ne hpU w σ
  have hτS (w : Level) : S.retimeClocks (τ w) = S.retimeClocks σ :=
    frame_internal_retime_spine hf hU σ w
  have hσ : Measurable (fun t : Level => τ t) :=
    (measurable_update' (a := u)).comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F := ((commonPairCoefficient_measurable D Q a₀ b₀ R i j p p').comp hσ)
  have hFbound (w : Level) : |F w| ≤ K :=
    commonPairCoefficient_abs_le D Q a₀ b₀ R i j p p' hK hBound (τ w)
  have hEq : integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ G R i j p p')
        [internalTime (T s) j] σ = ∫ w, F w*I w ∂freeMeasure D := by
    apply integral_congr_ae (.of_forall fun w => ?_)
    change pairMovement D ht Q a₀ b₀ G R i j p p' (τ w) = F w*I w
    rw [pairMovement_mixed_eq D hN ht Q a₀ b₀ hf hp (τ w) ((hτp w).trans_le hpp) G
      (by rw [hτS w]; exact hG) hL hrs he hl]
    rw [hτS w,hτp w,show τ w (internalTime (T s) j) = w from Function.update_self ..]
    have hz' : τ w (exteriorDeparture 0 S x) = z := by
      rw [← exteriorDeparture_retime S (τ w) 0 0 x he.exterior,hτS w,
        exteriorDeparture_retime S σ 0 0 x he.exterior]
    rw [hz']
  have hf₀ (w : Level) (h : ¬ E w) : F w = 0 := by
    unfold F commonPairCoefficient
    dsimp only
    exact ite_eq_right h
  rw [hEq]
  by_cases hSome : ∃ w, E w
  · obtain ⟨w₀,hw₀⟩ := hSome
    have hPhysical : (physicalFork (S.retimeClocks (τ w₀)) (τ w₀ p)
        (fun m => (T m).retimeClocks (τ w₀))).orderedForks := by
      rw [← frame_current_retime hf (τ w₀)]
      exact hw₀.1.2
    have hSide := (physical_frame_order (S.retimeClocks (τ w₀)) (τ w₀ p)
      (fun m => (T m).retimeClocks (τ w₀)) hPhysical)
    have hOrd : (S.retimeClocks σ).ordered 0 := by rw [← hτS w₀]; exact hSide.1
    have hCut : (S.retimeClocks σ).cut 0 ≤ σ p := by rw [← hτS w₀,← hτp w₀]; exact hSide.2.1
    have hzq : z ≤ σ p := by
      unfold z
      rw [← exteriorDeparture_retime S σ 0 0 x he.exterior]
      exact (exteriorDeparture_le_cut _ hOrd x).trans hCut
    have hFm : (∫ w, F w*I w ∂freeMeasure D) = ∫ w in Ioi p', F w*I w ∂freeMeasure D := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      have hη : ∀ᵐ w ∂freeMeasure D,w ≠ p' := by rw [ae_iff]; simpa using hν p'
      filter_upwards [hη] with w hw
      by_cases h : w ∈ Ioi p'
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        have hn : ¬ E w := by
          intro hE
          have hOrd' := (hf.single_move hp (τ w) p') ▸ hE.2.2
          have hC := (physical_frame_order _ _ _ hOrd').2.2 s
          have hLe := forward_sharedLevel_le ((T s).retimeClocks (τ w)) p' hC (markLeft j) (markRight j)
          change p' ≤ internalTime ((T s).retimeClocks (τ w)) j at hLe
          rw [show internalTime ((T s).retimeClocks (τ w)) j = w from
            (hl.clock (τ w)).trans (Function.update_self ..)] at hLe
          have hpw : p' < w := lt_of_le_of_ne hLe hw.symm
          exact h hpw
        rw [hf₀ w hn,zero_mul]
    rw [hFm]
    have hGm : Measurable G₀ := sideExteriorWeight_measurable D hN ht _ hOrd hCut _ _
    have hGq (ζ : Configuration D.N) : Measurable[Path.past D (σ p)] (fun ω => G₀ (ω,ζ)) :=
      sideExteriorWeight_adapted D hN ht _ hOrd hCut _ _ ζ
    have hGb (u : Path.Branch D) : |G₀ u| ≤ L :=
      sideExteriorWeight_abs_le D _ _ _ hL₀ (fun ζ => hL (old (sideSpin D _ ζ))) u
    apply (mixedArm_tail_price D hN ht hzq hpp hGm hGq hGb hBand hF hK hFbound).trans
    have hZ := (averagedExteriorIncrement_sq_le D hN ht z (σ p) p' hGb).trans
      (mul_le_mul_of_nonneg_left (hEarlier hzq) (sq_nonneg L))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ)
      (mul_nonneg (by norm_num) hK)) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL₀]
    ring
  · have hAll (w : Level) : F w = 0 := hf₀ w (fun he => hSome ⟨w,he⟩)
    simp only [hAll,zero_mul,integral_zero,abs_zero]
    positivity

end
end SKSharp.Heat.Sites
