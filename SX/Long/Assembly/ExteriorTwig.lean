module
public import SX.Long.Statements.ExteriorTwig

@[expose] public section
open MeasureTheory Filter

namespace SKSharp.Long.Exterior
noncomputable section

theorem twig_of_parts (hT : LongTwig.TwigTraceStatement)
    (hS : LongTwig.TwigScalarStatement) (hP : TwigPhysicalStatement)
    (hI : TwigIncrementStatement) (hD : TwigDisconnectedStatement)
    (hF : TwigFreezeStatement) (hB : TwigSplitStatement)
    (hY : TwigFieldStatement) (hA : TwigAverageStatement) (hJ : TwigIntegralStatement)
    (hZ : TwigPayStatement) : TwigStatement := by
  intro d t h f u
  obtain ⟨hj,hj'⟩ := hJ d t h
  apply hZ hT d t h f u _ hj hj'
  filter_upwards [h.support.good] with z hz
  obtain ⟨hp,hq⟩ := hP d t h f u z hz
  have hi := hI d t h f u z hz
  exact ⟨hB d t h f u z hz hp hq hi (hD d t h f u z hz) (hF d t h f u z hz),
    hA d t h f u z hz (hY hS d t h f u z hz hi)⟩

theorem twig_of_group (h : TwigPartsStatement) : TwigStatement := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l⟩ := h
  exact twig_of_parts a b c d e f g i j k l

end
end SKSharp.Long.Exterior
