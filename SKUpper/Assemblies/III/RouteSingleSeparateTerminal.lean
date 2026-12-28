module
public import SKUpper.Assemblies.III.RouteCubicSiteSupportedHistories
import SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.RouteCubicSiteSupportedHistories
import all SKUpper.W.K_III_3_2_pure_native_cells_0cdbbbf7af2b.Main

@[expose] public section

namespace SKUpper.Route

open CubicSite (append_with_two_fresh_exits located_level)
open W.K_III_3_2_pure_native_cells_0cdbbbf7af2b (legal_address_of_choice)

set_option backward.isDefEq.respectTransparency false

theorem separate_terminal_injective {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (geometry : CanonicalAppendGeometry S)
    (old : Function.Injective H.skeleton.terminal)
    (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (hb₁ : (choiceAddress D H.skeleton b).2 < (1 : Level))
    (hc₁ : (choiceAddress D H.skeleton c).2 < (1 : Level)) :
    Function.Injective (S.separate b c).after.skeleton.terminal := by
  obtain ⟨v,w,hv,hw,first,second,distinct,_,_⟩ := geometry.2.2.1 b c hb hc
  exact append_with_two_fresh_exits (S.separate b c) old first second distinct
    ((located_level (legal_address_of_choice hb) hv).trans_ne hb₁.ne)
    ((located_level (legal_address_of_choice hc) hw).trans_ne hc₁.ne)

theorem singleSeparate_terminal_injective {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c)
    (hb₁ : (choiceAddress D A.val.base.skeleton b).2 < (1 : Level))
    (hc₁ : (choiceAddress D A.val.base.skeleton c).2 < (1 : Level)) :
    Function.Injective (A.val.first.separate b c).after.skeleton.terminal := by
  have tips := (singleTaggedVertex_children A hp).1
  have old : Function.Injective A.val.base.skeleton.terminal := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (tips e).elim
    | exact (tips e.symm).elim
  exact separate_terminal_injective A.val.firstGeometry old b c hb hc hb₁ hc₁

end SKUpper.Route
