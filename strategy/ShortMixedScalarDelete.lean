module
public import ShortMixedTrim
public import KClockGateLimit
public import KScalarMovingMoments
public import KScalarRearranged
public import SitesMarginal
public import KSpineRetainedLocality
public import HeatTrimFacts

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open CompactShape

set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem clockGateProduct_rearranged {T U : CompactTree X} (e : Rearranged T U) (hn : T.labels.Nodup)
    (p : ClockLevel) (gs : List (ClockGate X)) :
    clockGateProduct (hardClockGate p) gs T = clockGateProduct (hardClockGate p) gs U := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change clockGateFactor (hardClockGate p) g T*clockGateProduct (hardClockGate p) gs T =
      clockGateFactor (hardClockGate p) g U*clockGateProduct (hardClockGate p) gs U
    rw [ih]
    unfold clockGateFactor
    rw [e.share g.1 g.2.1,e.level _ _ hn]

def guardedScalarGate (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (p : ClockLevel)
    (gs : List (ClockGate X)) (T : CompactTree X) : ℝ :=
  if T.labels.Nodup then clockGateProduct (hardClockGate p) gs T * scalarSelected β μ keep T else 0

theorem guardedScalarGate_ready (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (keep : X → Bool) (p : ClockLevel)
    (gs : List (ClockGate X)) : Deletion.Ready (guardedScalarGate β μ keep p gs) := by
  constructor
  · intro T U e
    unfold guardedScalarGate
    rw [← e.labels]
    split_ifs with h
    · rw [clockGateProduct_rearranged e h p gs]
      exact congrArg (clockGateProduct (hardClockGate p) gs U * ·)
        (maskedScalarTree_rearranged β hβ μ 0 keep e 0)
    · rfl
  · intro t
    simpa only [guardedScalarGate,labels_realize] using (Measurable.ite (MeasurableSet.const ((shapeLabels t).Nodup))
      ((measurable_clockGateProduct (measurable_hardClockGate p) gs t).comp measurable_snd |>.mul
        (scalarSelected_measurable β μ keep t)) measurable_const :
      Measurable fun z : Unit × clocks t =>
        if (shapeLabels t).Nodup then clockGateProduct (hardClockGate p) gs (CompactShape.realize t z.2)*
          scalarSelected β μ keep (CompactShape.realize t z.2) else 0)
  · intro sz
    refine ⟨1,zero_le_one,fun T _ => ?_⟩
    unfold guardedScalarGate
    split_ifs
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_clockGateProduct_le_one (hardClockGate_range p) gs T)).trans
        (scalarSelected_bound β μ keep T)
    · simp

theorem clockGateProduct_trim {T U : CompactTree X} (ho : T.orderedForks) (hd : T.labels.Nodup) (keep : X → Prop)
    (hU : T.trimKeep keep=some U) (q : ClockLevel) (gs : List (ClockGate X))
    (hgs : ∀ g∈gs, (g.1 ∈ T.labels ∧ g.2.1 ∈ T.labels) ∧ (keep g.1 ∧ keep g.2.1)) :
    clockGateProduct (hardClockGate q) gs T = clockGateProduct (hardClockGate q) gs U := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change clockGateFactor (hardClockGate q) g T*clockGateProduct (hardClockGate q) gs T =
      clockGateFactor (hardClockGate q) g U*clockGateProduct (hardClockGate q) gs U
    rw [ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg))]
    obtain ⟨⟨hm₁,hm₂⟩,hk₁,hk₂⟩ := hgs g List.mem_cons_self
    have h := T.trim_pair_geometry keep U ho hk₁ hk₂ (Multiset.count_eq_one_of_mem hd hm₁)
      (Multiset.count_eq_one_of_mem hd hm₂) hU
    unfold clockGateFactor
    rw [h.1,h.2]

theorem run_gatedScalar_eraseFork (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : ℝ) (hm : s+ν.real univ=1)
    (hν : ∀ p, ν {p}=0) (q : ClockLevel) (hq : q<1)
    (T U : CompactTree X) (ho : T.orderedForks) (keep : X → Prop)
    (hT : T.trimKeep keep=some U) (hU : q∉U.forkNodes) (o : X) (hoT : o∈T.labels) (hko : keep o)
    (xs : List X) (hk : ∀ z∈xs, keep z) (hd : ((↑xs : Multiset X)+T.labels).Nodup)
    (K : X → Bool) (hK : ∀ z, K z=true → keep z) (gs : List (ClockGate X))
    (hgs : ∀ g∈gs, (g.1 ∈ (↑xs : Multiset X)+T.labels ∧ g.2.1 ∈ (↑xs : Multiset X)+T.labels) ∧
      (keep g.1 ∧ keep g.2.1))
    (g : ClockGate X) (hg : g∈gs) (hgt : g.2.2=true) :
    T.run (.ofFree s ν) 0 xs (fun V => clockGateProduct (hardClockGate q) gs V * scalarSelected β μ K V)=0 := by
  let w := CompactWeights.ofFree s ν
  let f := guardedScalarGate β μ K q gs
  have hProj : T.run w 0 xs (fun V => clockGateProduct (hardClockGate q) gs V*scalarSelected β μ K V) =
      T.run w 0 xs (fun V => f ((V.trimKeep keep).getD U)) := by
    apply Sites.run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T ho
    intro V hv _ hl
    obtain ⟨W,hW⟩ := Sites.keep_member keep o hko V (hl.symm ▸ Multiset.mem_add.mpr (Or.inr hoT))
    have hV : V.labels.Nodup := hl.symm ▸ hd
    have hw : W.labels.Nodup := by
      rw [(CompactTree.trimKeep_facts keep 0 V hv W hW).labels]
      exact hV.filter _
    have he := clockGateProduct_trim hv hV keep hW q gs (fun g' hg' => hl.symm ▸ hgs g' hg')
    have hsel := maskedScalarTree_trim_larger β hβ μ K keep hK 0 V W (Deletion.from_strict hv) hW 0
    simp only [hW,Option.getD_some,f,guardedScalarGate,hw,ite_true,he,scalarSelected,hsel]
  rw [hProj,Deletion.run_trimKeep hm hν (Deletion.from_strict ho) hT hk
    (guardedScalarGate_ready β hβ μ K q gs) U]
  have hUo : U.orderedForks := (CompactTree.trimKeep_facts keep 0 T ho U hT).ordered
  have hZero : U.run w 0 xs f = U.run w 0 xs (fun _ => 0) := by
    apply CompactTree.run_congr_support w {q} (hν q) 0 xs U hUo
    intro V hv
    have hN : q ∉ V.forkNodes := by
      intro hqV
      have hqW := (CompactTree.mem_windowForks {q} q V).mpr ⟨mem_singleton q,hqV⟩
      rw [hv.2.1] at hqW
      exact hU ((CompactTree.mem_windowForks {q} q U).mp hqW).2
    have he := V.sharedLevel_ne_noClock q hq g.1 g.2.1 hN
    have hG : clockGateFactor (hardClockGate q) g V=0 := by
      simp [clockGateFactor,hgt,hardClockGate,he]
    have hP : clockGateProduct (hardClockGate q) gs V=0 := by
      unfold clockGateProduct
      exact List.prod_eq_zero (List.mem_map.mpr ⟨g,hg,hG⟩)
    simp [f,guardedScalarGate,hP]
  rw [hZero]
  simpa only [zero_mul] using Sites.run_mul w 0 xs U 0 (fun _ => 1)

end
end SKSharp.Scalar
