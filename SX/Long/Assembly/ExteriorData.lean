module
public import SX.Long.Statements.ExteriorData
public import SX.Long.Assembly.Common

@[expose] public section

namespace SKSharp.Long.Exterior
noncomputable section

theorem data_of_parts (s : SupportStatement) (g : ScalesStatement)
    (h : ThermalStatement) (y : ScoreStatement) (b : CapsStatement) : DataStatement := by
  apply across_mono (across_and g (across_and h (across_and y b)))
  rintro d t ⟨hg,hh,hy,hb⟩
  exact ⟨s d,hg,hh (s d) hg,hy,hb hg⟩

theorem data_of_group (h : DataPartsStatement) : DataStatement :=
  data_of_parts h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end
end SKSharp.Long.Exterior
