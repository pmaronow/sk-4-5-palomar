module
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
import all SKUpper.Assemblies.III.PairedProtectedSelectionV6
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
public import SKUpper.Definitions.Local.III.SignedSummands
open FourPapersCommon

@[expose] public section
noncomputable section
namespace SKUpper.Route

theorem strictSeed_pairMarked {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (i j : Fin 4) (hne : i ≠ j) :
    let H := ProtectedGenealogy.strictHistory protectedLabels hq hqp hp
    ∃ m ∈ H.marks, m.vertex = H.testedVertex (i,j) := by
  dsimp only
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact ⟨_, List.mem_cons_self, rfl⟩
    | exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

theorem tiedSeed_pairMarked {q : Level} (hq : 0 < q) (hu : q < 1)
    (i j : Fin 4) (hne : i ≠ j) :
    let H := ProtectedGenealogy.tiedHistory protectedLabels hq hu
    ∃ m ∈ H.marks, m.vertex = H.testedVertex (i,j) := by
  dsimp only
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact ⟨_, List.mem_cons_self, rfl⟩

theorem selectedSeed_pairMarked {D : Trial} (source : SourceChoices D)
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) (i j : Fin 4) (hne : i ≠ j) :
    let pair := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    (∃ m ∈ pair.strict.val.base.marks, m.vertex = pair.strict.val.base.testedVertex (i,j)) ∧
    (∃ m ∈ pair.tied.val.base.marks, m.vertex = pair.tied.val.base.testedVertex (i,j)) :=
  ⟨strictSeed_pairMarked hq hqp hp i j hne, tiedSeed_pairMarked hq (hqp.trans hp) i j hne⟩

end SKUpper.Route
