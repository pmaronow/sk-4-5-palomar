module
public import HeatCompactMomentLimit
public import HeatRankLimit

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  def CompactTree.size : CompactTree X → ℕ
    | .leaf _ => 1
    | .fork _ cs => 1 + CompactForest.size cs

  def CompactForest.size : CompactForest X → ℕ
    | .nil => 0
    | .cons t ts => CompactTree.size t + CompactForest.size ts
end

namespace CompactShape

mutual
  @[reducible] def clockMeasurable (t : CompactShape X) : MeasurableSpace (clocks t) :=
    match t with
    | .leaf _ => inferInstanceAs (MeasurableSpace Unit)
    | .fork ts => @Prod.instMeasurableSpace _ _ inferInstance (forestClockMeasurable ts)

  @[reducible] def forestClockMeasurable (ts : CompactForestShape X) : MeasurableSpace (forestClocks ts) :=
    match ts with
    | .nil => inferInstanceAs (MeasurableSpace Unit)
    | .cons t ts => @Prod.instMeasurableSpace _ _ (clockMeasurable t) (forestClockMeasurable ts)
end

instance (t : CompactShape X) : MeasurableSpace (clocks t) := clockMeasurable t
instance (t : CompactForestShape X) : MeasurableSpace (forestClocks t) := forestClockMeasurable t

mutual
  @[reducible] def clockTopology (t : CompactShape X) : TopologicalSpace (clocks t) :=
    match t with
    | .leaf _ => inferInstanceAs (TopologicalSpace Unit)
    | .fork ts => @instTopologicalSpaceProd _ _ inferInstance (forestClockTopology ts)

  @[reducible] def forestClockTopology (ts : CompactForestShape X) : TopologicalSpace (forestClocks ts) :=
    match ts with
    | .nil => inferInstanceAs (TopologicalSpace Unit)
    | .cons t ts => @instTopologicalSpaceProd _ _ (clockTopology t) (forestClockTopology ts)
end

instance (t : CompactShape X) : TopologicalSpace (clocks t) := clockTopology t
instance (t : CompactForestShape X) : TopologicalSpace (forestClocks t) := forestClockTopology t

mutual
  theorem clockSecondCountable (t : CompactShape X) : SecondCountableTopology (clocks t) := by
    cases t with
    | leaf => exact inferInstanceAs (SecondCountableTopology Unit)
    | fork ts =>
      let _ : SecondCountableTopology (forestClocks ts) := forestClockSecondCountable ts
      exact inferInstanceAs (SecondCountableTopology (ClockLevel × forestClocks ts))

  theorem forestClockSecondCountable (ts : CompactForestShape X) : SecondCountableTopology (forestClocks ts) := by
    cases ts with
    | nil => exact inferInstanceAs (SecondCountableTopology Unit)
    | cons t ts =>
      let _ : SecondCountableTopology (clocks t) := clockSecondCountable t
      let _ : SecondCountableTopology (forestClocks ts) := forestClockSecondCountable ts
      exact inferInstanceAs (SecondCountableTopology (clocks t × forestClocks ts))
end

mutual
  theorem clockBorel (t : CompactShape X) : BorelSpace (clocks t) := by
    cases t with
    | leaf => exact inferInstanceAs (BorelSpace Unit)
    | fork ts =>
      let _ : SecondCountableTopology (forestClocks ts) := forestClockSecondCountable ts
      let _ : BorelSpace (forestClocks ts) := forestClockBorel ts
      exact inferInstanceAs (BorelSpace (ClockLevel × forestClocks ts))

  theorem forestClockBorel (ts : CompactForestShape X) : BorelSpace (forestClocks ts) := by
    cases ts with
    | nil => exact inferInstanceAs (BorelSpace Unit)
    | cons t ts =>
      let _ : SecondCountableTopology (clocks t) := clockSecondCountable t
      let _ : SecondCountableTopology (forestClocks ts) := forestClockSecondCountable ts
      let _ : BorelSpace (clocks t) := clockBorel t
      let _ : BorelSpace (forestClocks ts) := forestClockBorel ts
      exact inferInstanceAs (BorelSpace (clocks t × forestClocks ts))
end

mutual
  theorem clockTendsto_iff {L : Type*} {l : Filter L} (t : CompactShape X) (q : L → clocks t) (Q : clocks t) :
      clockTendsto l t q Q ↔ Tendsto q l (𝓝 Q) := by
    cases t with
    | leaf =>
      have he : q = fun _ => Q := funext fun _ => Subsingleton.elim _ _
      simpa only [clockTendsto,he, true_iff] using (tendsto_const_nhds (x := Q) : Tendsto (fun _ : L => Q) l (𝓝 Q))
    | fork ts =>
      change (_ ∧ forestClockTendsto l ts (fun i => (q i).2) Q.2) ↔ _
      rw [forestClockTendsto_iff ts]
      exact ⟨fun ⟨h₁,h₂⟩ => h₁.prodMk_nhds h₂,
        fun h => ⟨continuous_fst.continuousAt.tendsto.comp h,continuous_snd.continuousAt.tendsto.comp h⟩⟩

  theorem forestClockTendsto_iff {L : Type*} {l : Filter L} (ts : CompactForestShape X) (q : L → forestClocks ts)
      (Q : forestClocks ts) : forestClockTendsto l ts q Q ↔ Tendsto q l (𝓝 Q) := by
    cases ts with
    | nil =>
      have he : q = fun _ => Q := funext fun _ => Subsingleton.elim _ _
      simpa only [forestClockTendsto,he,true_iff] using (tendsto_const_nhds (x := Q) : Tendsto (fun _ : L => Q) l (𝓝 Q))
    | cons t ts =>
      change (clockTendsto l t (fun i => (q i).1) Q.1 ∧ forestClockTendsto l ts (fun i => (q i).2) Q.2) ↔ _
      rw [clockTendsto_iff t,forestClockTendsto_iff ts]
      exact ⟨fun ⟨h₁,h₂⟩ => h₁.prodMk_nhds h₂,
        fun h => ⟨continuous_fst.continuousAt.tendsto.comp h,continuous_snd.continuousAt.tendsto.comp h⟩⟩
end

mutual
  def size : CompactShape X → ℕ
    | .leaf _ => 1
    | .fork ts => 1 + forestSize ts

  def forestSize : CompactForestShape X → ℕ
    | .nil => 0
    | .cons t ts => size t+forestSize ts
end

mutual
  theorem size_realize (t : CompactShape X) (q : clocks t) : (realize t q).size = t.size := by
    cases t with
    | leaf => rfl
    | fork ts => simp only [realize,CompactTree.size,size,forestSize_realize]

  theorem forestSize_realize (ts : CompactForestShape X) (q : forestClocks ts) :
      (realizeForest ts q).size = forestSize ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp only [realizeForest,CompactForest.size,forestSize,size_realize,forestSize_realize]
end

mutual
  def shapeOf : CompactTree X → (t : CompactShape X) ×' clocks t
    | .leaf A => ⟨.leaf A,()⟩
    | .fork q ts => let d := forestShapeOf ts; ⟨.fork d.1,(q,d.2)⟩

  def forestShapeOf : CompactForest X → (t : CompactForestShape X) ×' forestClocks t
    | .nil => ⟨.nil,()⟩
    | .cons t ts => let d := shapeOf t; let e := forestShapeOf ts; ⟨.cons d.1 e.1,(d.2,e.2)⟩
end

mutual
  theorem realize_shapeOf (t : CompactTree X) : realize (shapeOf t).1 (shapeOf t).2 = t := by
    cases t with
    | leaf => rfl
    | fork q ts => simp only [shapeOf,realize,realize_forestShapeOf]

  theorem realize_forestShapeOf (ts : CompactForest X) : realizeForest (forestShapeOf ts).1 (forestShapeOf ts).2 = ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp only [forestShapeOf,realizeForest,realize_shapeOf,realize_forestShapeOf]
end

end CompactShape
end
end SKSharp.Heat
