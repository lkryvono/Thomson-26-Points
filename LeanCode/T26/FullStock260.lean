module
public import T26.Book260Joined
public import T26.Debit260Joined
public import T26.Certificates.Stock.Stock13
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory260
open G16.Production Geo260
def stock : Stock := ⟨sheet,book,master,ledger,2112,23069,2304⟩
theorem sound : Sound stock := ⟨catalog,pages,matched,payments⟩
