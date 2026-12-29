import M0.Runtime.FrameAllocator.Submit.Code
import M0.Runtime.FrameAllocator.WriteLog.Code

namespace M0.Runtime.FrameAllocator.FirstLog
open M0.Early

def rows := (Submit.rows ++ code Feed.Log.sites) ++ WriteLog.rows

end M0.Runtime.FrameAllocator.FirstLog
