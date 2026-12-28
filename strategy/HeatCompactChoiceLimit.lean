module
public import HeatCompactFamily

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type} {L : Type*} {l : Filter L} [l.IsCountablyGenerated]

def CompactForestShape.length : CompactForestShape X → ℕ
  | .nil => 0
  | .cons _ ts => 1+ts.length

omit [l.IsCountablyGenerated] in
theorem length_realizeForest (ts : CompactForestShape X) (q : forestClocks ts) :
    (realizeForest ts q).length = ts.length := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [realizeForest,CompactForest.length,CompactForestShape.length,length_realizeForest]

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν]

theorem TreeTests.birth_integral_converge (F : TreeTests l X) (hν : ∀ r, ν {r} = 0)
    (round : L → ClockLevel → ClockLevel) (hr : ∀ k, Measurable (round k))
    (hrlim : ∀ r, Tendsto (fun k => round k r) l (𝓝 r)) (terminal : Bool) (x : X) (t : CompactShape X)
    {q : L → clocks t} {Q : clocks t} (hq : clockTendsto l t q Q)
    {A B : L → ClockLevel} {a b : ClockLevel} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) :
    Tendsto (fun k => ∫ r in birthWindow terminal (A k) (B k),
      F.grid k (CompactTree.branchAt r x (realize t (q k))) ∂ν.map (round k)) l
      (𝓝 (∫ r in birthWindow terminal a b, F.limit (CompactTree.branchAt r x (realize t Q)) ∂ν)) := by
  obtain ⟨C,hC,h⟩ := F.bounded (t.size+2)
  apply tendsto_birthWindow hν round hr hrlim terminal hA hB _ _
    (fun k => F.birth_measurable k t (q k) x) C hC
  · intro k r _
    apply h k _
    simp only [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size,size_realize]
    omega
  · exact .of_forall fun r _ => F.birth_converge t hq (hrlim r) x

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedSectionVars false in
mutual
  theorem TreeTests.choose_converge (F : TreeTests l X) (hν : ∀ p, ν {p} = 0)
      (round : L → ClockLevel → ClockLevel) (hr : ∀ k, Measurable (round k))
      (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p)) (s : ℝ) (x : X)
      {a : L → ClockLevel} {A : ClockLevel} (ha : Tendsto a l (𝓝 A)) (t : CompactShape X)
      {q : L → clocks t} {Q : clocks t} (hq : clockTendsto l t q Q) :
      Tendsto (fun k => CompactTree.choose (.ofFree s (ν.map (round k))) x (a k) (realize t (q k)) (F.grid k)) l
        (𝓝 (CompactTree.choose (.ofFree s ν) x A (realize t Q) F.limit)) := by
    cases t with
    | leaf B =>
      have hl : Tendsto (fun k => F.grid k (.leaf (x ::ₘ B))) l (𝓝 (F.limit (.leaf (x ::ₘ B)))) :=
        F.converge (.leaf (x ::ₘ B)) (q := fun _ => ()) (Q := ()) trivial
      have hi := F.birth_integral_converge hν round hr hrlim true x (.leaf B) hq ha
        (tendsto_const_nhds (x := (1:ClockLevel)))
      exact hl.sub hi
    | fork ts =>
      have hq₁ : Tendsto (fun k => (q k).1) l (𝓝 Q.1) := hq.1
      have hq₂ : forestClockTendsto l ts (fun k => (q k).2) Q.2 := hq.2
      have hf := (F.fork hq₁).choose_converge hν round hr hrlim s x hq₁ ts hq₂
      have ha' := tendsto_freeMass_cdf hν round hr hrlim false hq₁
      have hb' := tendsto_freeMass_cdf hν round hr hrlim true hq₁
      have hcoeff : Tendsto
          (fun k => (CompactWeights.ofFree s (ν.map (round k))).left (q k).1 -
            (ts.length:ℝ)*(CompactWeights.ofFree s (ν.map (round k))).right (q k).1) l
          (𝓝 ((CompactWeights.ofFree s ν).left Q.1 - (ts.length:ℝ)*(CompactWeights.ofFree s ν).right Q.1)) :=
        (ha'.const_add s).sub ((hb'.const_add s).const_mul (ts.length:ℝ))
      have hf' := F.forkBirth_converge ts hq₂ hq₁ x
      have hi := F.birth_integral_converge hν round hr hrlim false x (.fork ts) hq ha hq₁
      simp only [realize,CompactTree.choose,length_realizeForest]
      exact (hf.add (hcoeff.mul hf')).sub hi
  termination_by structural t

  theorem ForestTests.choose_converge (F : ForestTests l X) (hν : ∀ p, ν {p} = 0)
      (round : L → ClockLevel → ClockLevel) (hr : ∀ k, Measurable (round k))
      (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p)) (s : ℝ) (x : X)
      {a : L → ClockLevel} {A : ClockLevel} (ha : Tendsto a l (𝓝 A)) (ts : CompactForestShape X)
      {q : L → forestClocks ts} {Q : forestClocks ts} (hq : forestClockTendsto l ts q Q) :
      Tendsto (fun k => CompactTree.chooseChildren (.ofFree s (ν.map (round k))) x (a k)
        (realizeForest ts (q k)) (F.grid k)) l
        (𝓝 (CompactTree.chooseChildren (.ofFree s ν) x A (realizeForest ts Q) F.limit)) := by
    cases ts with
    | nil => exact tendsto_const_nhds
    | cons t ts =>
      have hq₁ : clockTendsto l t (fun k => (q k).1) Q.1 := hq.1
      have hq₂ : forestClockTendsto l ts (fun k => (q k).2) Q.2 := hq.2
      have hhead := (F.head ts hq₂).choose_converge hν round hr hrlim s x ha t hq₁
      have htail := (F.tail t hq₁).choose_converge hν round hr hrlim s x ha ts hq₂
      exact hhead.add htail
  termination_by structural ts
end

end
end SKSharp.Heat
