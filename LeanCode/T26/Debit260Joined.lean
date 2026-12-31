module
public import T26.Certificates.Debit.Debit260Check0
public import T26.Certificates.Debit.Debit260Check96
public import T26.Certificates.Debit.Debit260Check192
public import T26.Certificates.Debit.Debit260Check288
public import T26.Certificates.Debit.Debit260Check384
public import T26.Certificates.Debit.Debit260Check480
public import T26.Certificates.Debit.Debit260Check576
public import T26.Certificates.Debit.Debit260Check672
public import T26.Certificates.Debit.Debit260Check768
public import T26.Certificates.Debit.Debit260Check864
public import T26.Certificates.Debit.Debit260Check960
public import T26.Certificates.Debit.Debit260Check1056
public import T26.Certificates.Debit.Debit260Check1152
public import T26.Certificates.Debit.Debit260Check1248
public import T26.Certificates.Debit.Debit260Check1344
public import T26.Certificates.Debit.Debit260Check1440
public import T26.Certificates.Debit.Debit260Check1536
public import T26.Certificates.Debit.Debit260Check1632
public import T26.Certificates.Debit.Debit260Check1728
public import T26.Certificates.Debit.Debit260Check1824
public import T26.Certificates.Debit.Debit260Check1920
public import T26.Certificates.Debit.Debit260Check2016
public import T26.Certificates.Debit.Debit260Check2112
public import T26.Certificates.Debit.Debit260Check2208
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory260
def ledger : Toll.Ledger := (Toll.attach 1152 (Toll.attach 576 (Toll.attach 288 (Toll.attach 96 Inventory260.BDebit0.ledger (Toll.attach 192 Inventory260.BDebit96.ledger Inventory260.BDebit192.ledger)) (Toll.attach 384 Inventory260.BDebit288.ledger (Toll.attach 480 Inventory260.BDebit384.ledger Inventory260.BDebit480.ledger))) (Toll.attach 864 (Toll.attach 672 Inventory260.BDebit576.ledger (Toll.attach 768 Inventory260.BDebit672.ledger Inventory260.BDebit768.ledger)) (Toll.attach 960 Inventory260.BDebit864.ledger (Toll.attach 1056 Inventory260.BDebit960.ledger Inventory260.BDebit1056.ledger)))) (Toll.attach 1728 (Toll.attach 1440 (Toll.attach 1248 Inventory260.BDebit1152.ledger (Toll.attach 1344 Inventory260.BDebit1248.ledger Inventory260.BDebit1344.ledger)) (Toll.attach 1536 Inventory260.BDebit1440.ledger (Toll.attach 1632 Inventory260.BDebit1536.ledger Inventory260.BDebit1632.ledger))) (Toll.attach 2016 (Toll.attach 1824 Inventory260.BDebit1728.ledger (Toll.attach 1920 Inventory260.BDebit1824.ledger Inventory260.BDebit1920.ledger)) (Toll.attach 2112 Inventory260.BDebit2016.ledger (Toll.attach 2208 Inventory260.BDebit2112.ledger Inventory260.BDebit2208.ledger)))))
theorem payments : Toll.Balanced ledger 0 2304 := (Toll.bind 1152 (Toll.bind 576 (Toll.bind 288 (Toll.bind 96 Inventory260.BDebit0.payments (Toll.bind 192 Inventory260.BDebit96.payments Inventory260.BDebit192.payments)) (Toll.bind 384 Inventory260.BDebit288.payments (Toll.bind 480 Inventory260.BDebit384.payments Inventory260.BDebit480.payments))) (Toll.bind 864 (Toll.bind 672 Inventory260.BDebit576.payments (Toll.bind 768 Inventory260.BDebit672.payments Inventory260.BDebit768.payments)) (Toll.bind 960 Inventory260.BDebit864.payments (Toll.bind 1056 Inventory260.BDebit960.payments Inventory260.BDebit1056.payments)))) (Toll.bind 1728 (Toll.bind 1440 (Toll.bind 1248 Inventory260.BDebit1152.payments (Toll.bind 1344 Inventory260.BDebit1248.payments Inventory260.BDebit1344.payments)) (Toll.bind 1536 Inventory260.BDebit1440.payments (Toll.bind 1632 Inventory260.BDebit1536.payments Inventory260.BDebit1632.payments))) (Toll.bind 2016 (Toll.bind 1824 Inventory260.BDebit1728.payments (Toll.bind 1920 Inventory260.BDebit1824.payments Inventory260.BDebit1920.payments)) (Toll.bind 2112 Inventory260.BDebit2016.payments (Toll.bind 2208 Inventory260.BDebit2112.payments Inventory260.BDebit2208.payments)))))
