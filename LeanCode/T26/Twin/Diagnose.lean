module
meta import T26Reader
public import T26.ExtractBad
public import T26.Twin.Output

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace T26.Twin.Search.Packed
noncomputable section
end
end T26.Twin.Search.Packed
