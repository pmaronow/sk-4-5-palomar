module
public import HeatGridCompact
public import HeatRankLimit
public import RowWeight

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X : Type}

mutual
  def CompactTree.charge (f : ClockLevel → ℝ) : CompactTree X → ℝ
    | .leaf _ => 0
    | .fork q ts => ((ts.length:ℝ)-1)*f q + CompactForest.charge f ts
  def CompactForest.charge (f : ClockLevel → ℝ) : CompactForest X → ℝ
    | .nil => 0
    | .cons t ts => t.charge f + ts.charge f
end

namespace GridTree

theorem charge_pad (f : ℕ → ℝ) (h : ℕ) (A : Signed.Tree X h) (k : ℕ) :
    Signed.charge f (h+k) (pad h A k) = Signed.charge f h A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Signed.charge f (h+k+1) (pad h A k ::ₘ 0) = _
    simp only [Signed.charge,card_cons,card_zero,zero_add,Nat.cast_one,sub_self,zero_mul,map_cons,Multiset.map_zero,
      sum_cons,sum_zero,add_zero,ih]

mutual
  theorem charge_compact (q : ℕ → ClockLevel) (f : ClockLevel → ℝ) :
      {h : ℕ} → (t : GridTree X h) →
      Signed.charge (fun j => f (q (j+1))) h t.expand = (compact q t).charge f
    | _, .leaf _ => rfl
    | _, @GridTree.fork _ j ts => by
      have hLength : (↑(expandForest ts) : Multiset (Signed.Tree X j)).card = (compactForest q ts).length :=
        length_compactForest q ts
      change (((↑(expandForest ts) : Multiset (Signed.Tree X j)).card : ℝ)-1)*f (q (j+1)) +
        ((↑(expandForest ts) : Multiset (Signed.Tree X j)).map (Signed.charge (fun i => f (q (i+1))) j)).sum = _
      rw [hLength,charge_compactForest q f ts]
      rfl
    | _, @GridTree.delay _ h t k =>
        (charge_pad (fun j => f (q (j+1))) h t.expand k).trans (charge_compact q f t)
  theorem charge_compactForest (q : ℕ → ClockLevel) (f : ClockLevel → ℝ) :
      {h : ℕ} → (ts : GridForest X h) →
      ((↑(expandForest ts) : Multiset (Signed.Tree X h)).map (Signed.charge (fun j => f (q (j+1))) h)).sum =
        (compactForest q ts).charge f
    | _, .nil => rfl
    | _, .cons t ts => by
      change ((t.expand ::ₘ ↑(expandForest ts)).map (Signed.charge (fun j => f (q (j+1))) _)).sum = _
      rw [map_cons,sum_cons,charge_compact q f t,charge_compactForest q f ts]
      rfl
end

end GridTree

namespace CompactGrid

variable (G : CompactGrid)

theorem gridIntegral_compact (f : ClockLevel → ℝ) {h : ℕ} (hh : h ≤ G.height) :
    gridIntegral G.mass (fun j => f (G.clock (j+1))) h (G.mass h) =
      ∫ q in Ioc (G.lower h) 1, f q ∂G.weight.free := by
  induction h with
  | zero => simp [gridIntegral,G.lower_zero]
  | succ h ih =>
    have hlt : h < G.height := by omega
    have hsl : (∫ q in Ioc (G.lower (h+1)) (G.lower h), f q ∂G.weight.free) =
        (G.mass h-G.mass (h+1))*f (G.clock (h+1)) := by
      rw [G.lower_here hlt]
      exact G.slice h hlt f
    have hd : Disjoint (Ioc (G.lower (h+1)) (G.lower h)) (Ioc (G.lower h) (1:ClockLevel)) :=
      disjoint_left.mpr (fun q hq hq' => hq'.1.not_ge hq.2)
    have hs := setIntegral_union (f := f) (μ := G.weight.free) hd measurableSet_Ioc
      (G.integrable f).integrableOn (G.integrable f).integrableOn
    rw [Ioc_union_Ioc_eq_Ioc (G.lower_succ_le h) (G.lower h).property.2,hsl,← ih (Nat.le_of_lt hlt)] at hs
    exact hs.symm

theorem gridIntegral_root (f : ClockLevel → ℝ) :
    gridIntegral G.mass (fun j => f (G.clock (j+1))) G.height (G.mass G.height) =
      ∫ q in Ioc 0 (1:ClockLevel), f q ∂G.weight.free := by
  rw [G.gridIntegral_compact f le_rfl]
  have hl : G.lower G.height = 0 := by unfold lower; rw [min_eq_right (Nat.le_succ _),G.clock_root]
  rw [hl]

end CompactGrid

variable {K : Type*} {l : Filter K}

mutual
  theorem CompactTree.charge_tendsto {f : K → ClockLevel → ℝ} {F : ClockLevel → ℝ}
      (hf : ∀ p, Tendsto (fun k => f k p) l (𝓝 (F p))) : (T : CompactTree X) →
      Tendsto (fun k => T.charge (f k)) l (𝓝 (T.charge F))
    | .leaf _ => tendsto_const_nhds
    | .fork q ts => ((hf q).const_mul _).add (CompactForest.charge_tendsto hf ts)
  theorem CompactForest.charge_tendsto {f : K → ClockLevel → ℝ} {F : ClockLevel → ℝ}
      (hf : ∀ p, Tendsto (fun k => f k p) l (𝓝 (F p))) : (ts : CompactForest X) →
      Tendsto (fun k => ts.charge (f k)) l (𝓝 (ts.charge F))
    | .nil => tendsto_const_nhds
    | .cons t ts => (CompactTree.charge_tendsto hf t).add (CompactForest.charge_tendsto hf ts)
end

theorem tendsto_integral_map_free [l.IsCountablyGenerated] {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hν : ∀ p, ν {p} = 0) (R : K → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (R k)) (hrlim : ∀ p, Tendsto (fun k => R k p) l (𝓝 p))
    (f : K → ClockLevel → ℝ) (F : ClockLevel → ℝ) (hf : ∀ k, Measurable (f k))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ k p, ‖f k p‖ ≤ C)
    (hlim : ∀ p, Tendsto (fun k => f k (R k p)) l (𝓝 (F p))) :
    Tendsto (fun k => ∫ p in Ioc 0 (1:ClockLevel), f k p ∂ν.map (R k)) l (𝓝 (∫ p, F p ∂ν)) := by
  have hi : Ioc (0:ClockLevel) 1 =ᵐ[ν] (univ : Set ClockLevel) := by
    have ha : ∀ᵐ p ∂ν, p ≠ (0:ClockLevel) := by rw [ae_iff]; simpa using hν 0
    filter_upwards [ha] with p hp
    exact propext ⟨fun _ => mem_univ _,fun _ => ⟨lt_of_le_of_ne (show (0:ClockLevel) ≤ p from p.property.1) hp.symm,p.property.2⟩⟩
  have he : (∫ p, F p ∂ν) = ∫ p in Ioc 0 (1:ClockLevel), F p ∂ν := by
    rw [Measure.restrict_congr_set hi,Measure.restrict_univ]
  rw [he]
  exact tendsto_birthWindow hν R hr hrlim true tendsto_const_nhds tendsto_const_nhds f F hf C hC
    (fun k p _ => hb k p) (.of_forall fun p _ => hlim p)

end
end SKSharp.Heat
