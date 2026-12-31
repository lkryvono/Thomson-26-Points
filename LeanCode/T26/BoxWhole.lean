module
public import T26.Certificates.AllRoutes.AllRoutes8
public import T26.Certificates.BoxInventory.BoxInventory
@[expose] public section
namespace T26.Assembly.Production
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Every triangulation that the search leaves has its boxes. -/
theorem whole : T26.NetPaid.roster8.map Prod.fst = singleCodes ++ branchCodes :=
  T26.NetPaid.rosterKeys.trans (by decide +kernel)
end T26.Assembly.Production
