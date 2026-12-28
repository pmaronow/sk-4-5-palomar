module
public import ShortMixedRetainedLocal
public import ShortMixedScalarTie
public import KCompactWindowOrder

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule Thermal SKSharp.Scalar

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [Fintype O] {n : ℕ}

def twicePrefixPredictor (D : Trial) (ht : 0<D.ρ) (p : Level) (S : Spine (Name O))
    (G : (O → Configuration D.N) → ℝ) : ℝ :=
  ∫ ω, S.prefixRead D ht (fun z => G (fun o => S.readSide z (.inl o))) ω*
    (nativeForkPredictor D ht p (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω))^2
      ∂anisotropicMeasureSampleLaw (trialCompleted D ht) D.profile.val D.s

def twicePrefixThermal (D : Trial) (ht : 0<D.ρ) (p : Level) (S : Spine (Name O))
    (G : (O → Configuration D.N) → ℝ) : ℝ :=
  ∫ ω, S.prefixRead D ht (fun z => |G (fun o => S.readSide z (.inl o))|) ω*
    nativeForkVariance D ht p (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω)
      ∂anisotropicMeasureSampleLaw (trialCompleted D ht) D.profile.val D.s

omit [Fintype O] in
theorem twicePrefixThermal_nonneg (D : Trial) (ht : 0<D.ρ) (p : Level) (S : Spine (Name O))
    (G : (O → Configuration D.N) → ℝ) : 0≤twicePrefixThermal D ht p S G :=
  integral_nonneg (fun _ => mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)))

def twiceScalarRun (D : Trial) (Q : CompactRow n) (p : Level) (T : CompactTree (Name O))
    (L : (O → Bool) → ℝ) (i j : ℕ) : ℝ :=
  T.run (.ofFree D.s (freeMeasure D)) 0 (marks i++marks j) (fun U =>
    clockGateProduct (hardClockGate p) [pairClockGate i true,pairClockGate j true] U*
      scalarFactor Q D.profile.val L {i,j} U)

theorem twiceRetained_product_price (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n)
    (p : Level) (hp₁ : p<1) (hpν : freeMeasure D {p}=0)
    (S : Spine (Name O)) (hS : S.ordered 0) (hClock : S.excludesClock p)
    (hCut : S.cut 0≤p) (P : CompactForest (Name O)) (hP : CompactTree.forestAfter p P)
    (ho : (S.plug (.fork p P)).orderedForks) (hOld : (S.plug (.fork p P)).labels=(active (O := O) ∅).val)
    (G : (O → Configuration D.N) → ℝ) {M : ℝ} (hM : 0≤M) (hGb : ∀ z, ‖G z‖≤M)
    (R : Finset O) (hG : ∀ f g, (∀ o∈R, f o=g o) → G f=G g) (hR : ∀ o∈R, Sum.inl o∈S.labels)
    (L : (O → Bool) → ℝ) (hL : ∀ z, |L z|≤1) (i j : ℕ) (hij : i≠j) :
    let T : CompactTree (Name O) := .fork p P
    let A : Labels := {i,j}
    let ν := freeMeasure D
    |gatedProductRun D ht Q G L A p [pairClockGate i true,pairClockGate j true] (S.plug T) (marks i++marks j) -
      twicePrefixPredictor D ht p S G*twiceScalarRun D Q p (S.plug T) L i j| ≤
      compactRunEnvelope (1+(‖D.s‖+ν.real univ)+ν.real univ) (cumulantBound A*twicePrefixThermal D ht p S G) 4 T.size := by
  intro T A ν
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let I := twicePrefixPredictor D ht p S G
  let V := twicePrefixThermal D ht p S G
  let C := cumulantBound A*V
  let gs : List (ClockGate (Name O)) := [pairClockGate i true,pairClockGate j true]
  let s := scalarFactor Q D.profile.val L A
  let f := clippedProductMoment D ht D.profile.val G A
  let F (U : CompactTree (Name O)) := clockGateProduct (hardClockGate p) gs U
  let l := marks (O := O) i++marks j
  let Z := S.plug T
  have ho₀ : Z.orderedForks := ho
  have hoT : T.orderedForks := S.strict_plug_split T ho₀
  have hC : 0≤C := mul_nonneg (by unfold cumulantBound; positivity) (twicePrefixThermal_nonneg D ht p S G)
  have hScl := scalar_admissible Q D.profile.val L hL A
  have hf := clippedProductMoment_admissible D ht D.profile.val G hM hGb A
  have h₁ : Admissible (fun U => F U*(s U*f U)) := pairClockGate_admissible p gs (hScl.mul hf)
  have h₂ : Admissible (fun U => F U*(s U*I)) :=
    pairClockGate_admissible p gs (hScl.mul (Admissible.scalar_const I))
  have hPred : I*twiceScalarRun D Q p Z L i j = Z.run w 0 l (fun U => F U*(s U*I)) := by
    unfold twiceScalarRun
    rw [← run_mul]
    congr 1
    funext U
    ring
  have hx (k : ℕ) (b : Bool) : mark k b∉Z.labels := by
    change mark k b∉(S.plug (.fork p P)).labels
    rw [hOld]
    exact fun h => Finset.notMem_empty k ((active_mark ∅ k b).mp h)
  have htags : (↑l : Multiset (Name O))+(active ∅).val = (active A).val := by
    have h := Multiset.coe_eq_coe.mpr (tags_pair_perm (O := O) i j hij)
    change (↑(tags (marks (O := O)) A) : Multiset (Name O))=↑l at h
    rw [← h,tags_labels]
  let g (U : CompactTree (Name O)) := if U.orderedForks then s U*(productMoment D ht G A U-I) else 0
  have hDiff : Z.run w 0 l (fun U => F U*(s U*f U)-F U*(s U*I)) =
      Z.run w 0 l (fun U => F U*g U) := by
    apply run_congr (keep := fun _ => False) w (fun _ _ => id) 0 Z ho₀
    intro U hU _ _
    dsimp only [g]
    unfold f
    rw [ite_eq_left hU,clippedProductMoment_eq D ht G A U (forward 0 U (Deletion.from_strict hU))]
    ring
  have hRaw := doubleRetained_run_local w p hp₁ hpν S hClock P ho hoT hP i j hij (hx i) (hx j) g
  let b (U : CompactTree (Name O)) := F U*g (S.plug U)
  have hB (U : CompactForest (Name O)) (hU : CompactTree.forestAfter p U)
      (hUl : CompactTree.forestLabels U = (↑l : Multiset (Name O)) + CompactTree.forestLabels P) :
      ‖b (.fork p U)‖≤C := by
    let Y : CompactTree (Name O) := .fork p U
    have htY : (S.plug Y).labels=(active A).val := by
      change (S.plug (.fork p U)).labels=_
      rw [Spine.plug_labels,CompactTree.labels,hUl,add_left_comm,
        ← show (.fork p P : CompactTree (Name O)).labels=CompactTree.forestLabels P from rfl,
        ← Spine.plug_labels,hOld,htags]
    change ‖F Y*g (S.plug Y)‖≤C
    by_cases hOrd : (S.plug Y).orderedForks
    · dsimp only [g]
      rw [ite_eq_left hOrd]
      by_cases hZero : F Y=0
      · simpa only [hZero,zero_mul,norm_zero] using hC
      · have hNZ₁ : clockGateFactor (hardClockGate p) (pairClockGate i true) Y≠0 := by
          intro h
          apply hZero
          simp [F,gs,clockGateProduct,h]
        have hNZ₂ : clockGateFactor (hardClockGate p) (pairClockGate j true) Y≠0 := by
          intro h
          apply hZero
          simp [F,gs,clockGateProduct,h]
        obtain ⟨hs₁,hl₁⟩ := hardClockGate_nonzero p (mark i false) (mark i true) Y hNZ₁
        obtain ⟨hs₂,hl₂⟩ := hardClockGate_nonzero p (mark j false) (mark j true) Y hNZ₂
        have hSep₁ := U.separated_of_after_shared p hp₁ (mark i false) (mark i true) hU hl₁
        have hSep₂ := U.separated_of_after_shared p hp₁ (mark j false) (mark j true) hU hl₂
        have hMember (k : ℕ) (hk : k∈A) (e : Bool) : mark k e∈CompactTree.forestLabels U := by
          rw [hUl,Multiset.mem_add]
          left
          simp only [Multiset.mem_coe,l,List.mem_append]
          simp only [A,Finset.mem_insert,Finset.mem_singleton] at hk
          rcases hk with rfl|rfl
          · exact Or.inl (by cases e <;> simp [marks])
          · exact Or.inr (by cases e <;> simp [marks])
        have hOutside (k : ℕ) (e : Bool) := S.omitsOutside_of_notMem T (mark k e) (hx k e)
        have hSep (k : ℕ) (h : ¬Y.shareLeaf (mark k false) (mark k true)) :
            ¬(S.plug Y).shareLeaf (mark k false) (mark k true) :=
          fun he => h ((S.shareLeaf_plug Y _ _ (hOutside k true)).mp he)
        have hLev (k : ℕ) (hk : k∈A) (h : Y.sharedLevel (mark k false) (mark k true)=p) :
            (S.plug Y).sharedLevel (mark k false) (mark k true)=p :=
          (S.sharedLevel_plug Y _ _ (hMember k hk false) (hMember k hk true) (hOutside k true)).trans h
        have hi : i∈A := Finset.mem_insert_self _ _
        have hj : j∈A := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hu : U.forward p := forwardForest p U (Deletion.from_strict (S.strict_plug_split Y hOrd)).2
        have hPrice : |productMoment D ht G A (S.plug Y)-I|≤V :=
          productMoment_twiceRetained_price D ht S hS hCut U hu i j hij G R hG hR htY hMember hSep₁ hSep₂
            (hSep i hs₁) (hSep j hs₂) (hLev i hi hl₁) (hLev j hj hl₂)
        rw [norm_mul,norm_mul,Real.norm_eq_abs (s _) ,Real.norm_eq_abs (productMoment D ht G A (S.plug Y)-I)]
        exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (norm_clockGateProduct_le_one (hardClockGate_range p) gs Y)).trans
          (mul_le_mul (abs_scalarFactor Q D.profile.val L hL A _) hPrice (abs_nonneg _) (by unfold cumulantBound; positivity))
    · simpa only [g,ite_eq_right hOrd,mul_zero,norm_zero] using hC
  let b' (U : CompactTree (Name O)) := if ‖b U‖≤C then b U else 0
  have hEqual : T.run w p l b = T.run w p l b' :=
    CompactTree.run_fork_after_congr w l p P hP b b' (fun U hU hu => (ite_eq_left (hB U hU hu)).symm)
  have hB' (U : CompactTree (Name O)) : ‖b' U‖≤C := by
    dsimp only [b']
    split_ifs with hh
    · exact hh
    · simpa only [norm_zero] using hC
  change |gatedProductRun D ht Q G L A p gs Z l-I*twiceScalarRun D Q p Z L i j|≤_
  rw [gatedProductRun_clipped D ht Q G L A p gs Z ho₀ l,hPred,← h₁.run_sub h₂ D.s ν 0 l Z,hDiff,hRaw,hEqual,← Real.norm_eq_abs]
  simpa only [l,marks,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using
    CompactTree.run_bound w (CompactWeights.ofFree_bounded D.s ν) hC p l T b' hB' T.size le_rfl

end
end SKSharp.Heat.Sites
