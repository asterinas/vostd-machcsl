import M0.Runtime.Kspace.Pool.Split.Code
import M0.Runtime.Kspace.Pool.Finish.Code
import M0.Runtime.Kspace.Pool.Remove.Code
import M0.Runtime.Kspace.Pool.GlobalReturn.Spec
import M0.Runtime.Kspace.Pool.BalanceCall.Spec

/-! Enter at the pop's equal-order or split branch. The release of
the guard and the subsequent return follow the balancing call. -/
namespace M0.Runtime.Kspace.Pool.Success

def entry := Remove.exitPC
def exitPC := BalanceCall.exitPC
def returnRows := GlobalReturn.rows true ++ BalanceCall.rows
def exactRows := Finish.rows ++ returnRows
def rows := Split.rows ++ exactRows

end M0.Runtime.Kspace.Pool.Success
