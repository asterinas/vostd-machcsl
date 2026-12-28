import M0.Runtime.Metadata.Borrow.Encode.Code
import M0.Runtime.Metadata.Borrow.Finish.Code

namespace M0.Runtime.Metadata.Borrow.Traversal

/-- One copy of the code windows, shared by all recursive frames. -/
def rows := Walk.rows ++ ((Skip.rows ++ Dive.rows) ++ (Finish.rows ++ Update.rows))

def throughConversion := rows ++ Encode.rows

end M0.Runtime.Metadata.Borrow.Traversal
