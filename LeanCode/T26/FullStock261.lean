module
public import T26.Book261Joined
public import T26.Debit261Joined
public import T26.Certificates.Stock.Stock13
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory261
open G16.Production Geo261
def stock : Stock := ⟨sheet,book,master,ledger,2013,22605,1024⟩
theorem sound : Sound stock := ⟨catalog,pages,matched,payments⟩
