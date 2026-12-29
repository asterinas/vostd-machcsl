import M0.Runtime.Kspace.Pool.Save.Spec
import M0.Runtime.Kspace.Pool.Borrow.Spec
import M0.Runtime.Kspace.Pool.Order.Spec
import M0.Runtime.Kspace.Pool.Miss.Frame.Spec
import M0.Runtime.Kspace.Pool.Miss.Search.Spec
import M0.Runtime.Kspace.Pool.Miss.Return.Spec

/-! Static sites for the refill, including one copy of the search loop.
The execution proof can visit that loop many times. -/
namespace M0.Runtime.Kspace.Pool
open M0.Early

def sites := Save.sites ++ Borrow.sites ++ Order.sites ++
  Miss.Frame.sites ++ Miss.Search.sites ++ Miss.Return.sites
def rows := code sites

def entry := Save.entry
def exitPC := Miss.Return.exitPC

end M0.Runtime.Kspace.Pool
