module
public import SKUpper.Statements.III.ActiveRowCorners
public import SKUpper.Statements.III.SingleForkResponse
public import SKUpper.Statements.III.OrderedResponse

public section
namespace SKUpper

theorem singleForkResponse_from_corners : ActiveRowCornersStatement → SingleForkResponseStatement :=
  fun corners => corners.2.2.2.2.1

theorem orderedResponse_from_corners : ActiveRowCornersStatement → OrderedResponseStatement :=
  fun corners => corners.2.2.2.2.2

end SKUpper
