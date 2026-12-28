module
public import SX.Lower.Statements.Transfer
public import SX.Lower.Assembly.Rows
@[expose] public section
namespace SKSharp.Low

theorem quick_of_parts (p : PrescribedStatement) (m : MixedStatement)
    (c : CurrentStatement) (r : RestorationStatement) : QuickStatement := by
  have f : Fast (fun X => X.prescribed) := p
  have g : Fast (fun X => X.mixed) := m
  have h : Fast (fun X s => X.slot s 5) := c
  have l : Fast (fun X => X.rest) := r
  exact ((f.plus g).plus h).plus l

theorem totalDelta_of_parts (o : OffStatement) (c : FreshDeltaStatement)
    (q : QuickStatement) : TotalDeltaStatement := by
  have f : Change (fun X s => X.slot s 3) := o
  have g : Change (fun X => X.fresh) := c
  have v : Fast (fun X => X.quick) := q
  exact (f.plus g).plus v.change

theorem totalSquare_of_parts (h : Inputs) (sq : SquareStatement) (o : MeanOffStatement)
    (c : FreshSquareStatement) (q : QuickStatement) : TotalSquareStatement := by
  have f : Oscillation (fun X s => X.slot s 3) := o
  have g : Oscillation (fun X => X.fresh) := c
  have v : Fast (fun X => X.quick) := q
  exact (f.plus g).plus (v.oscillation h.geo sq)

theorem lowerSplit_of_prices (h : Inputs) (ad : AdmissionStatement) (sq : SquareStatement)
    (jen : JensenStatement) (seed : SeedReadoutStatement) (cells : SecantCellsStatement)
    (reg : FreshRegularStatement) (off : OffStatement) (meanOff : MeanOffStatement)
    (fresh : FreshDeltaStatement ∧ FreshSquareStatement) (quick : QuickStatement)
    (left : LeftStatement) (moving : MovingStatement) (terminal : TerminalStatement) :
    LowerSplitRowsStatement := by
  have id := identities_of_parts h seed (slots_of_inputs h)
  have md := totalSquare_of_parts h sq meanOff fresh.2 quick
  have mean := mean_of_square h sq jen reg quick id md
  have delta := totalDelta_of_parts off fresh.1 quick
  have balance := balance_of_delta h left id delta
  have split := split_of_prices h cells balance moving
  exact lowerSplit_of_rows ad (rows_of_parts h mean split terminal)

theorem cavity_of_transfer (t : LowerTransferStatement) : CavityTransferStatement :=
  fun norm exp move errors => lowerCavity_of_splitRows (t norm exp move errors)

end SKSharp.Low
