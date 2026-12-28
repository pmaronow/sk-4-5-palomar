module
public import SX.Short.Statements.PrimitiveBV

open MeasureTheory Set
open SKUpper
open scoped ENNReal

namespace SKSharp.Short.Proofs

public theorem PrimitivePullback : SKSharp.Primitive.PullbackStatement := by
  intro β r B hB hC
  have hthree : ∀ i : Fin 3, i.val + 2 ∈ Finset.Icc 2 4 := fun i =>
    Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  have hcb : ∀ i : Fin 3,
      (∀ q, |SKSharp.Primitive.extend (SKSharp.Primitive.fresh r (i.val+2)) q| ≤ B) ∧
        eVariationOn (SKSharp.Primitive.extend (SKSharp.Primitive.fresh r (i.val+2))) univ
          ≤ ENNReal.ofReal (4*B) :=
    fun i => hC _ (hthree i)
  obtain ⟨P, hPm, hPread, hPbound⟩ :=
    SKUpper.Route.selectedCorrector_of_integratedRows r.clock
      (fun i : Fin 3 => SKSharp.Primitive.extend (SKSharp.Primitive.fresh r (i.val+2)))
      (fun _ => B) (fun _ => 4*B) (fun _ => hB) (fun _ => by linarith)
      (fun i q => (hcb i).1 q)
      (fun i => (hcb i).2)
  have h2 : ∑ i : Fin 3, ((fun _ : Fin 3 => B) i + (fun _ : Fin 3 => 4*B) i) = 15*B := by
    simp only [Fin.sum_univ_three]
    ring
  have hkey : ∀ w, ENNReal.ofReal |P w| + eVariationOn P univ ≤ ENNReal.ofReal (15*B) := by
    intro w
    exact (hPbound w).trans (le_of_eq (congrArg ENNReal.ofReal h2))
  have hfin : eVariationOn P univ < ⊤ := by
    have h := (le_add_self : eVariationOn P univ ≤ ENNReal.ofReal |P 0| + eVariationOn P univ).trans
      (hkey 0)
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hreal : ∀ w, |P w| + (eVariationOn P univ).toReal ≤ 15*B := by
    intro w
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkey w)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin.ne, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal (by linarith)] at h
    exact h
  have hbdd : BddAbove (range fun q => |P q|) := by
    refine ⟨15*B - (eVariationOn P univ).toReal, ?_⟩
    rintro _ ⟨q, rfl⟩
    show |P q| ≤ 15*B - (eVariationOn P univ).toReal
    linarith [hreal q]
  have hsup : sSup (range fun q => |P q|) ≤ 15*B - (eVariationOn P univ).toReal := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨q, rfl⟩
    show |P q| ≤ 15*B - (eVariationOn P univ).toReal
    linarith [hreal q]
  refine ⟨P, hPm, hbdd, hfin, ?_, ?_⟩
  · unfold scalarPrimitiveBV
    linarith [hsup]
  · intro p hp
    have hI : ∀ a, SKSharp.Primitive.extend (SKSharp.Primitive.fresh r a) p
        = SKSharp.Primitive.fresh r a p := fun a => Set.indicator_of_mem hp _
    have hs : ∑ i : Fin 3, SKSharp.Primitive.extend (SKSharp.Primitive.fresh r (i.val+2)) p
        = ∑ a ∈ Finset.Icc 2 4, SKSharp.Primitive.fresh r a p := by
      simp only [hI]
      rw [Fin.sum_univ_three, show Finset.Icc 2 4 = {2, 3, 4} from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        add_assoc]
      rfl
    rw [hPread p]
    exact congrArg Neg.neg hs

end SKSharp.Short.Proofs
