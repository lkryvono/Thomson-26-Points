module
public import T26.Certificates.Debit.Debit261Check0
public import T26.Certificates.Debit.Debit261Check64
public import T26.Certificates.Debit.Debit261Check128
public import T26.Certificates.Debit.Debit261Check192
public import T26.Certificates.Debit.Debit261Check256
public import T26.Certificates.Debit.Debit261Check320
public import T26.Certificates.Debit.Debit261Check384
public import T26.Certificates.Debit.Debit261Check448
public import T26.Certificates.Debit.Debit261Check512
public import T26.Certificates.Debit.Debit261Check576
public import T26.Certificates.Debit.Debit261Check640
public import T26.Certificates.Debit.Debit261Check704
public import T26.Certificates.Debit.Debit261Check768
public import T26.Certificates.Debit.Debit261Check832
public import T26.Certificates.Debit.Debit261Check896
public import T26.Certificates.Debit.Debit261Check960
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory261
def ledger : Toll.Ledger := (Toll.attach 512 (Toll.attach 256 (Toll.attach 128 (Toll.attach 64 Inventory261.BDebit0.ledger Inventory261.BDebit64.ledger) (Toll.attach 192 Inventory261.BDebit128.ledger Inventory261.BDebit192.ledger)) (Toll.attach 384 (Toll.attach 320 Inventory261.BDebit256.ledger Inventory261.BDebit320.ledger) (Toll.attach 448 Inventory261.BDebit384.ledger Inventory261.BDebit448.ledger))) (Toll.attach 768 (Toll.attach 640 (Toll.attach 576 Inventory261.BDebit512.ledger Inventory261.BDebit576.ledger) (Toll.attach 704 Inventory261.BDebit640.ledger Inventory261.BDebit704.ledger)) (Toll.attach 896 (Toll.attach 832 Inventory261.BDebit768.ledger Inventory261.BDebit832.ledger) (Toll.attach 960 Inventory261.BDebit896.ledger Inventory261.BDebit960.ledger))))
theorem payments : Toll.Balanced ledger 0 1024 := (Toll.bind 512 (Toll.bind 256 (Toll.bind 128 (Toll.bind 64 Inventory261.BDebit0.payments Inventory261.BDebit64.payments) (Toll.bind 192 Inventory261.BDebit128.payments Inventory261.BDebit192.payments)) (Toll.bind 384 (Toll.bind 320 Inventory261.BDebit256.payments Inventory261.BDebit320.payments) (Toll.bind 448 Inventory261.BDebit384.payments Inventory261.BDebit448.payments))) (Toll.bind 768 (Toll.bind 640 (Toll.bind 576 Inventory261.BDebit512.payments Inventory261.BDebit576.payments) (Toll.bind 704 Inventory261.BDebit640.payments Inventory261.BDebit704.payments)) (Toll.bind 896 (Toll.bind 832 Inventory261.BDebit768.payments Inventory261.BDebit832.payments) (Toll.bind 960 Inventory261.BDebit896.payments Inventory261.BDebit960.payments))))
