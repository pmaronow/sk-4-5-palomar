module
public import ShortMixedProjectedScalar
public import ShortMixedStampedRun
public import ShortMixedScalarDelete

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity CompactRow Thermal SKSharp.Scalar

variable {O : Type} {n : ℕ}

set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false

def mixedProjectedCharge (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a b : O) (i j : ℕ) (M : Finset (Name O)) (T : CompactTree (Name O)) : ℝ :=
  projectedScalarFactor D a b i j T * mixedProjectedMoment D ht G p a i M T

theorem mixedProjectedCharge_cont (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (p : Level) (a b : O) (i j : ℕ) (M : Finset (Name O))
    (T : CompactShape (Name O)) :
    Continuous (fun q : clocks T => mixedProjectedCharge D ht G p a b i j M (CompactShape.realize T q)) :=
  (projectedScalarFactor_cont D clock a b i j T).mul (mixedProjectedMoment_cont D ht G p a i M T)

theorem mixedProjectedCharge_admissible (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (p : Level) (a b : O) (i j : ℕ) (M : Finset (Name O))
    {C : ℝ} (hC : 0≤C) (hG : ∀ z,‖G z‖≤C) :
    Admissible (mixedProjectedCharge D ht G p a b i j M) := by
  obtain ⟨B,hB,hP⟩ := (mixedProjectedMoment_admissible D ht G p a i M hC hG).bdd
  refine ⟨fun T => ?_,⟨6*B,mul_nonneg (by norm_num) hB,fun T => ?_⟩⟩
  · let _ := clockBorel T
    exact (mixedProjectedCharge_cont D clock ht G p a b i j M T).measurable
  · rw [mixedProjectedCharge,norm_mul]
    exact mul_le_mul (projectedScalarFactor_bound D a b i j T) (hP T) (norm_nonneg _) (by norm_num)

def guardedProjectedMixed (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p q : Level) (a b : O) (i j : ℕ) (M : Finset (Name O)) (T : CompactTree (Name O)) : ℝ :=
  if T.labels.Nodup then clockGateProduct (hardClockGate q) [(mark i false,mark i true,false),(mark j false,mark j true,true)] T *
    mixedProjectedCharge D ht G p a b i j M T else 0

theorem guardedProjectedMixed_ready (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (p q : Level) (a b : O) (i j : ℕ) (M : Finset (Name O))
    {C : ℝ} (hC : 0≤C) (hG : ∀ z,‖G z‖≤C) :
    Deletion.Ready (guardedProjectedMixed D ht G p q a b i j M) := by
  let gs : List (ClockGate (Name O)) := [(mark i false,mark i true,false),(mark j false,mark j true,true)]
  have h := pairClockGate_admissible q gs (mixedProjectedCharge_admissible D clock ht G p a b i j M hC hG)
  constructor
  · intro T U e
    unfold guardedProjectedMixed
    rw [← e.labels]
    split_ifs with hn
    · rw [clockGateProduct_rearranged e hn q gs]
      exact congrArg (clockGateProduct (hardClockGate q) gs U * ·) (congrArg₂ (·*·)
        (projectedScalarFactor_stable D clock a b i j e)
        (mixedProjectedMoment_stable D ht G p a i M e))
    · rfl
  · intro T
    simp only [guardedProjectedMixed,labels_realize]
    exact (Measurable.ite (MeasurableSet.const _) (h.meas T) measurable_const).comp measurable_snd
  · intro k
    obtain ⟨B,hB,hBd⟩ := h.bdd
    refine ⟨B,hB,fun U _ => ?_⟩
    unfold guardedProjectedMixed
    split_ifs
    · exact hBd U
    · simpa only [norm_zero] using hB

def mixedProjectedRun (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ) (p q : Level)
    (a b : O) (i j : ℕ) (M : Finset (Name O)) (T : CompactTree (Name O)) : ℝ :=
  T.run (.ofFree D.s (freeMeasure D)) 0 (marks i++marks j)
    (guardedProjectedMixed D ht G p q a b i j M)

theorem mixedProjectedRun_trim (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (hν : ∀ p,freeMeasure D {p}=0)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0≤C) (hG : ∀ z,‖G z‖≤C)
    (p q : Level) (a b : O) (i j : ℕ) (M : Finset (Name O))
    (T U : CompactTree (Name O)) (hT : T.orderedForks)
    (keep : Name O → Prop) (hTrim : T.trimKeep keep=some U)
    (ha : Sum.inl a∈T.labels) (hka : keep (.inl a)) (hkb : keep (.inl b))
    (hi : ∀ e,keep (mark i e)) (hj : ∀ e,keep (mark j e))
    (hM : ∀ z∈M,keep z) (hmi : ∀ e, mark i e∈M)
    (hNames : ∀ z∈M, z∈(↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+T.labels)
    (hN : ((↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+T.labels).Nodup) :
    mixedProjectedRun D ht G p q a b i j M T=mixedProjectedRun D ht G p q a b i j M U := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let w := CompactWeights.ofFree D.s ν
  let f := guardedProjectedMixed D ht G p q a b i j M
  let gs : List (ClockGate (Name O)) := [(mark i false,mark i true,false),(mark j false,mark j true,true)]
  let xs := marks (O := O) i++marks j
  have hMass : D.s+ν.real univ=1 := by
    rw [measureReal_def,show ν univ=ENNReal.ofReal (1-D.s) from parisiFreeMeasure_univ D.profile.val D.s,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (D.floorRange.2.trans (by norm_num)))]
    ring
  have hk (z : Name O) (hz : z∈xs) : keep z := by
    change z∈[mark i false,mark i true,mark j false,mark j true] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hi false
    · exact hi true
    · exact hj false
    · exact hj true
  have hReady := guardedProjectedMixed_ready D clock ht G p q a b i j M hC hG
  change T.run w 0 xs f=U.run w 0 xs f
  rw [← Deletion.run_trimKeep hMass hν (Deletion.from_strict hT) hTrim hk hReady U]
  apply run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T hT
  intro V hV _ hVl
  have hVn : V.labels.Nodup := hVl.symm ▸ hN
  have hVa : Sum.inl a∈V.labels := hVl.symm ▸ Multiset.mem_add.mpr (Or.inr ha)
  obtain ⟨J,hJ⟩ := keep_member keep _ hka V hVa
  have hJN : J.labels.Nodup := ((CompactTree.trimKeep_facts keep 0 V hV J hJ).labels).symm ▸ hVn.filter keep
  have hGeo (g : ClockGate (Name O)) (hg : g∈gs) :
      (g.1∈V.labels ∧ g.2.1∈V.labels) ∧ (keep g.1 ∧ keep g.2.1) := by
    simp only [gs,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨⟨hVl.symm ▸ Multiset.mem_add.mpr (Or.inl (by simp [xs,marks])),
        hVl.symm ▸ Multiset.mem_add.mpr (Or.inl (by simp [xs,marks]))⟩,hi false,hi true⟩
    · exact ⟨⟨hVl.symm ▸ Multiset.mem_add.mpr (Or.inl (by simp [xs,marks])),
        hVl.symm ▸ Multiset.mem_add.mpr (Or.inl (by simp [xs,marks]))⟩,hj false,hj true⟩
  have hCnt (z : Name O) (hz : z∈M) : z∈V.labels := hVl.symm ▸ hNames z hz
  have hs := projectedScalarFactor_trim D clock a b i j keep hka hkb hi hj V J hV hJ
  have hp := mixedProjectedMoment_trim D ht G p a i M keep hka hM (hmi false) (hmi true) V J hV hVn hVa hCnt hJ
  have he := clockGateProduct_trim hV hVn keep hJ q gs hGeo
  change f V=f ((V.trimKeep keep).getD U)
  rw [hJ,Option.getD_some]
  unfold f guardedProjectedMixed mixedProjectedCharge
  rw [ite_eq_left hVn,ite_eq_left hJN,hs,hp]
  exact congrArg (· * (projectedScalarFactor D a b i j J*mixedProjectedMoment D ht G p a i M J)) he

end
end SKSharp.Heat.Sites
