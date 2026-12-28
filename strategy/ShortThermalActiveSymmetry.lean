module
public import ShortThermalPhysicalGeometry2
public import ShortThermalTreeNames

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactTree.namedEval_renameTree {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X) (e : X ≃ X) (hn : T.labels.Nodup)
    (f : (X → Configuration n) → ℝ) :
    (T.rename e).namedEval D μ s f = T.namedEval D μ s (fun σ => f (fun x => σ (e.symm x))) := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  have he : realize t q = T := realize_shapeOf T
  have hc (x : X) : (shapeLabels t).count x ≤ 1 := by
    rw [← labels_realize t q,he]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have h := CompactTree.namedEval_rename D μ s e t q f hc
  rwa [realize_rename,he] at h

mutual
  theorem CompactTree.rename_eq_self (e : X → X) (T : CompactTree X)
      (he : ∀ x ∈ T.labels, e x = x) : T.rename e = T := by
    cases T with
    | leaf A =>
      change CompactTree.leaf (A.map e) = .leaf A
      have hf : A.map e = A.map id := Multiset.map_congr (rfl : A=A) (fun x hx => he x hx)
      rw [hf,Multiset.map_id]
    | fork q ts =>
      simp only [CompactTree.rename, CompactForest.rename_eq_self e ts he]
  theorem CompactForest.rename_eq_self (e : X → X) (ts : CompactForest X)
      (he : ∀ x ∈ CompactTree.forestLabels ts, e x = x) : ts.rename e = ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.rename,CompactTree.rename_eq_self e t
        (fun x hx => he x (Multiset.mem_add.mpr (.inl hx))),
        CompactForest.rename_eq_self e ts (fun x hx => he x (Multiset.mem_add.mpr (.inr hx)))]
end

local infixr:65 " +++ " => CompactForest.append

theorem Rearranged.swapArms (p : ClockLevel) (L M R : CompactForest X) (t u : CompactTree X) :
    Rearranged (.fork p (L +++ .cons t (M +++ .cons u R)))
      (.fork p (L +++ .cons u (M +++ .cons t R))) := by
  let C : CompactForest X := .cons t M
  let U : CompactForest X := .cons u .nil
  let T : CompactForest X := .cons t .nil
  have h₁ := Rearranged.swap p L C U R
  have h₂ := Rearranged.swap p (L +++ U) T M R
  simpa only [C,U,T,CompactForest.append_assoc,CompactForest.append] using h₁.trans (by
    simpa only [C,U,T,CompactForest.append_assoc,CompactForest.append] using h₂)

end
end SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

def activeExchange : FourNames ≃ FourNames := Equiv.swap 0 3

def endExchange : FourNames ≃ FourNames := Equiv.swap 4 5

theorem thermalSpinTest_activeExchange {n : ℕ} (g : ℝ) (z : FourNames → Configuration n) :
    thermalSpinTest g (fun x => z (activeExchange.symm x)) = -thermalSpinTest g z := by
  have e (i : FourNames) : activeExchange.symm i = (![3,1,2,0,4,5] : Fin 6 → Fin 6) i := by
    fin_cases i <;> decide
  simp only [thermalSpinTest,e]
  simp
  ring

theorem thermalSpinTest_endExchange {n : ℕ} (g : ℝ) (z : FourNames → Configuration n) :
    thermalSpinTest g (fun x => z (endExchange.symm x)) = thermalSpinTest g z := by
  have e (i : FourNames) : endExchange.symm i = (![0,1,2,3,5,4] : Fin 6 → Fin 6) i := by
    fin_cases i <;> decide
  simp [thermalSpinTest,e,overlap,mul_comm (Paper.spinSign (z 5 _)) (Paper.spinSign (z 4 _))]

theorem physicalNamedResponse_activeExchange (D : Trial) (ht : 0 < D.ρ)
    (q : Level) (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    physicalNamedResponse D ht q (T.rename activeExchange) = -physicalNamedResponse D ht q T := by
  unfold physicalNamedResponse
  rw [CompactTree.namedEval_renameTree _ _ _ _ _ hn]
  simp_rw [thermalSpinTest_activeExchange]
  exact CompactTree.namedEval_neg _ _ _ _ _

theorem physicalNamedResponse_endExchange (D : Trial) (ht : 0 < D.ρ)
    (q : Level) (T : CompactTree FourNames) (hn : T.labels.Nodup) :
    physicalNamedResponse D ht q (T.rename endExchange) = physicalNamedResponse D ht q T := by
  unfold physicalNamedResponse
  rw [CompactTree.namedEval_renameTree _ _ _ _ _ hn]
  simp_rw [thermalSpinTest_endExchange]

theorem physicalNamedResponse_zero_of_exchange (D : Trial) (ht : 0 < D.ρ)
    (q : Level) (T : CompactTree FourNames) (hn : T.labels.Nodup)
    (h : Rearranged T (T.rename activeExchange)) : physicalNamedResponse D ht q T = 0 := by
  have he : physicalNamedResponse D ht q T = physicalNamedResponse D ht q (T.rename activeExchange) :=
    h.namedEval_eq _ _ _ hn _
  rw [physicalNamedResponse_activeExchange D ht q T hn] at he
  linarith only [he]

theorem activeExchange_rightArm (p : Level) (T : CompactTree FourNames) :
    Rearranged ((activeArm p T).rename activeExchange)
      (indexedFork p (Function.update originalArm 3 (T.rename activeExchange))) := by
  exact Rearranged.swapArms p .nil (.cons (.twig 1) (.cons (.twig 2) .nil)) .nil (T.rename activeExchange) (.twig 0)

end
end SKSharp.Thermal
