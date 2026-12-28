module
public import HeatCompactObservables
public import HeatFiniteEnvelope
public import HeatGridApprox

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape GridTree MarkedNames SKRow.Schedule

namespace CompactShape
variable {X : Type}
mutual
  theorem mapClocks_id : (t : CompactShape X) → (q : clocks t) → mapClocks id t q = q
    | .leaf _, _ => rfl
    | .fork ts, q => congrArg (fun t => (q.1,t)) (mapForestClocks_id ts q.2)
  theorem mapForestClocks_id : (ts : CompactForestShape X) → (q : forestClocks ts) → mapForestClocks id ts q = q
    | .nil, _ => rfl
    | .cons t ts, q => congrArg₂ Prod.mk (mapClocks_id t q.1) (mapForestClocks_id ts q.2)
end
end CompactShape

theorem GridLaw.schemeClock_eq (G : GridLaw) : schemeClock G.scheme = G.clock := by
  funext j
  apply Subtype.ext
  rw [← G.rowSchedule_level 0 0 0 le_rfl (by constructor <;> norm_num) id monotone_id rfl rfl]
  cases j with
  | zero => rfl
  | succ j =>
    change ↑(anisotropicFiniteMeshNode G.scheme (G.steps+2-j)) = G.scheme.q (G.steps+2-j)
    exact anisotropicFiniteMeshNode_coe _ _ (Nat.sub_le _ _)

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

omit [Fintype O] in
theorem schemeClock_level (j : ℕ) : (schemeClock P.scheme j : ℝ) = P.level j := by
  cases j with
  | zero => rfl
  | succ j => exact anisotropicFiniteMeshNode_coe P.scheme (k+2-j) (Nat.sub_le _ _)

theorem restPair_compact (t : GridTree (Name O) P.rootIndex) {A : Cavity.Labels} (ht : valid P.rootIndex A t.expand)
    {i : ℕ} (hi : i ∈ A) (z : Name O → Configuration n) :
    P.restPair t.expand i z =
      compactRestPair P.alpha P.effectiveCenter i (t.compact (schemeClock P.scheme)) z := by
  have hx := count_valid ht ((active_mark A i false).mpr hi)
  have hy := count_valid ht ((active_mark A i true).mpr hi)
  have h := compact_pairHeight (schemeClock P.scheme) rfl (mark i false) (mark i true) t hx hy
  unfold restPair compactRestPair markHeight
  dsimp only
  rw [h.1,h.2,P.schemeClock_level]
  split_ifs <;> rfl

theorem restPart_compact (F : (O → Configuration n) → ℝ) {A : Cavity.Labels}
    (t : GridTree (Name O) P.rootIndex) (ht : valid P.rootIndex A t.expand) (z : Name O → Configuration n) :
    P.restPart F A t.expand z =
      compactRestPart P.alpha P.effectiveCenter F A (t.compact (schemeClock P.scheme)) z := by
  unfold restPart compactRestPart
  congr 1
  exact Finset.prod_congr rfl (fun _ hi => P.restPair_compact t ht hi z)

theorem full_W_compact (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hβ : P.beta ≠ 0) (ht : P.oldTime < 1) (b : Bool) {A U : Cavity.Labels} (hU : U ⊆ A)
    (t : GridTree (Name O) P.rootIndex) (hvalid : valid P.rootIndex A t.expand) :
    (P.normalizer (O := O) 1)⁻¹ * P.W F L b A U t.expand 1 =
      endpointValue (P.nativeFull hβ ht) (Paper.parisiSchemeMeasure P.scheme) P.floor
        id (fullObservable P.alpha P.effectiveCenter F L b A U) (t.compact (schemeClock P.scheme)) := by
  unfold W
  rw [P.full_joint_endpoint hβ ht t _ _ (fun _ h => count_valid hvalid h)]
  have hZ : 0 < P.normalizer (O := O) 1 := Cascade.rootNormalizer_pos _ _
  change (P.normalizer (O := O) 1)⁻¹ * (P.normalizer (O := O) 1 * _) = _
  rw [← mul_assoc,inv_mul_cancel₀ hZ.ne',one_mul,← realize_clockTuple,endpointValue_ordered,
    mapClocks_id]
  · apply integral_congr_ae
    refine .of_forall fun z => ?_
    unfold markedJointTest markedJointTestOn fullObservable
    rw [realize_clockTuple]
    change P.restPart F A t.expand (fun x => restConfiguration (readAssignment (readNames (active A) (shape t) z) x)) *
        lastPart L b U (fun x => readAssignment (readNames (active A) (shape t) z) x (Fin.last n)) =
      compactRestPart P.alpha P.effectiveCenter F A (t.compact (schemeClock P.scheme))
        (fun x => restConfiguration (readName (shape t) z x)) *
        lastPart L b U (fun x => readName (shape t) z x (Fin.last n))
    refine congrArg₂ (· * ·) ?_ ?_
    · calc
        _ = P.restPart F A t.expand (fun x => SKRow.restConfiguration (readName (shape t) z x)) := by
          apply P.restPart_congr
          intro x hx
          rw [read_mem _ hx]
        _ = _ := P.restPart_compact F t hvalid _
    · apply lastPart_congr
      intro x hx
      rw [read_mem _ (active_mono hU hx)]
  · exact ordered_clockTuple (schemeClock_antitone _) t _ (schemeClock _ _).property.1

theorem scalar_moment_compact (L : (O → Bool) → ℝ) (hc : 0 < P.scalarRate) (b : Bool)
    {A U : Cavity.Labels} (hU : U ⊆ A) (t : GridTree (Name O) P.rootIndex)
    (hvalid : valid P.rootIndex A t.expand) :
    P.scalarMoment L t.expand b U =
      endpointValue (P.nativeScalar hc) ((Paper.parisiSchemeMeasure P.scheme).map P.scalarClock) P.floor
        P.scalarClock (scalarObservable L b U) (t.compact (schemeClock P.scheme)) := by
  rw [P.scalarMoment_eq L hvalid]
  unfold scalarRoot
  rw [P.scalar_joint_endpoint hc t _ _ (fun _ h => count_valid hvalid h),← realize_clockTuple,endpointValue_ordered]
  · change (P.scalarZ O * _) / P.scalarZ O = _
    rw [mul_div_cancel_left₀ _ (P.scalarZ_pos (O := O)).ne']
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    apply lastPart_congr
    intro x hx
    rw [read_mem _ (active_mono hU hx)]
    rfl
  · exact ordered_clockTuple (schemeClock_antitone _) t _ (schemeClock _ _).property.1

end SKRow.Schedule
end
end SKSharp.Heat
