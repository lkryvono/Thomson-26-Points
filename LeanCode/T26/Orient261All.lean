module
public import T26.Certificates.Orient.Orient261H4P0
public import T26.Certificates.Orient.Orient261H5P0
public import T26.Certificates.Orient.Orient261H5P2048
public import T26.Certificates.Orient.Orient261H6P0
public import T26.Certificates.Orient.Orient261H6P2048
public import T26.Certificates.Orient.Orient261H6P4096
public import T26.Certificates.Orient.Orient261H6P6144
public import T26.Certificates.Orient.Orient261H6P8192
public import T26.Certificates.Orient.Orient261H6P10240
public import T26.Certificates.Orient.Orient261H6P12288
public import T26.Certificates.Orient.Orient261H6P14336
public import T26.Certificates.Orient.Orient261H7P0
public import T26.Certificates.Orient.Orient261H7P2048
public import T26.Certificates.Orient.Orient261H7P4096
public import T26.Certificates.Orient.Orient261H7P6144
public import T26.Certificates.Orient.Orient261H7P8192
public import T26.Certificates.Orient.Orient261H7P10240
public import T26.Certificates.Orient.Orient261H7P12288
public import T26.Certificates.Orient.Orient261H7P14336
public import T26.Certificates.Orient.Orient261H7P16384
public import T26.Certificates.Orient.Orient261H7P18432
public import T26.Certificates.Orient.Orient261H7P20480
public import T26.Certificates.Orient.Orient261H7P22528
public import T26.Certificates.Orient.Orient261H7P24576
public import T26.Certificates.Orient.Orient261H7P26624
public import T26.Certificates.Orient.Orient261H7P28672
public import T26.Certificates.Orient.Orient261H7P30720
public import T26.Certificates.Orient.Orient261H7P32768
public import T26.Certificates.Orient.Orient261H7P34816
public import T26.Certificates.Orient.Orient261H7P36864
public import T26.Certificates.Orient.Orient261H7P38912
public import T26.Certificates.Orient.Orient261H7P40960
public import T26.Certificates.Orient.Orient261H7P43008
public import T26.Certificates.Orient.Orient261H7P45056
public import T26.Certificates.Orient.Orient261H7P47104
public import T26.Certificates.Orient.Orient261H7P49152
public import T26.Certificates.Orient.Orient261H7P51200
public import T26.Certificates.Orient.Orient261H7P53248
public import T26.Certificates.Orient.Orient261H7P55296
public import T26.Certificates.Orient.Orient261H7P57344
public import T26.Certificates.Orient.Orient261H7P59392
public import T26.Certificates.Orient.Orient261H7P61440
public import T26.Certificates.Orient.Orient261H7P63488
public import T26.Certificates.Orient.Orient261H7P65536
public import T26.Certificates.Orient.Orient261H7P67584
public import T26.Certificates.Orient.Orient261H7P69632
public import T26.Certificates.Orient.Orient261H7P71680
public import T26.Certificates.Orient.Orient261H7P73728
public import T26.Certificates.Orient.Orient261H7P75776
public import T26.Certificates.Orient.Orient261H7P77824
public import T26.Certificates.Orient.Orient261H8P0
public import T26.Certificates.Orient.Orient261H8P2048
public import T26.Certificates.Orient.Orient261H8P4096
public import T26.Certificates.Orient.Orient261H8P6144
public import T26.Certificates.Orient.Orient261H8P8192
public import T26.Certificates.Orient.Orient261H8P10240
public import T26.Certificates.Orient.Orient261H8P12288
public import T26.Certificates.Orient.Orient261H8P14336
public import T26.Certificates.Orient.Orient261H8P16384
public import T26.Certificates.Orient.Orient261H8P18432
public import T26.Certificates.Orient.Orient261H8P20480
public import T26.Certificates.Orient.Orient261H8P22528
public import T26.Certificates.Orient.Orient261H8P24576
public import T26.Certificates.Orient.Orient261H8P26624
public import T26.Certificates.Orient.Orient261H8P28672
public import T26.Certificates.Orient.Orient261H8P30720
public import T26.Certificates.Orient.Orient261H8P32768
public import T26.Certificates.Orient.Orient261H8P34816
public import T26.Certificates.Orient.Orient261H8P36864
public import T26.Certificates.Orient.Orient261H8P38912
public import T26.Certificates.Orient.Orient261H8P40960
public import T26.Certificates.Orient.Orient261H8P43008
public import T26.Certificates.Orient.Orient261H8P45056
public import T26.Certificates.Orient.Orient261H8P47104
public import T26.Certificates.Orient.Orient261H8P49152
public import T26.Certificates.Orient.Orient261H8P51200
public import T26.Certificates.Orient.Orient261H8P53248
public import T26.Certificates.Orient.Orient261H8P55296
public import T26.Certificates.Orient.Orient261H8P57344
public import T26.Certificates.Orient.Orient261H8P59392
public import T26.Certificates.Orient.Orient261H8P61440
public import T26.Certificates.Orient.Orient261H8P63488
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal261
open X3.Registry
theorem cover4 : Checks store 6399 5 4 0 625 := cover4p0
theorem cover5 : Checks store 6399 5 5 0 3125 := (concat 2048 cover5p0 cover5p2048)
theorem cover6 : Checks store 6399 5 6 0 15625 := (concat 8192 (concat 4096 (concat 2048 cover6p0 cover6p2048) (concat 6144 cover6p4096 cover6p6144)) (concat 12288 (concat 10240 cover6p8192 cover6p10240) (concat 14336 cover6p12288 cover6p14336)))
theorem cover7 : Checks store 6399 5 7 0 78125 := (concat 38912 (concat 18432 (concat 8192 (concat 4096 (concat 2048 cover7p0 cover7p2048) (concat 6144 cover7p4096 cover7p6144)) (concat 12288 (concat 10240 cover7p8192 cover7p10240) (concat 14336 cover7p12288 (concat 16384 cover7p14336 cover7p16384)))) (concat 28672 (concat 22528 (concat 20480 cover7p18432 cover7p20480) (concat 24576 cover7p22528 (concat 26624 cover7p24576 cover7p26624))) (concat 32768 (concat 30720 cover7p28672 cover7p30720) (concat 34816 cover7p32768 (concat 36864 cover7p34816 cover7p36864))))) (concat 59392 (concat 49152 (concat 43008 (concat 40960 cover7p38912 cover7p40960) (concat 45056 cover7p43008 (concat 47104 cover7p45056 cover7p47104))) (concat 53248 (concat 51200 cover7p49152 cover7p51200) (concat 55296 cover7p53248 (concat 57344 cover7p55296 cover7p57344)))) (concat 69632 (concat 63488 (concat 61440 cover7p59392 cover7p61440) (concat 65536 cover7p63488 (concat 67584 cover7p65536 cover7p67584))) (concat 73728 (concat 71680 cover7p69632 cover7p71680) (concat 75776 cover7p73728 (concat 77824 cover7p75776 cover7p77824))))))
theorem cover8 : Checks store 6399 5 8 0 65536 := (concat 32768 (concat 16384 (concat 8192 (concat 4096 (concat 2048 cover8p0 cover8p2048) (concat 6144 cover8p4096 cover8p6144)) (concat 12288 (concat 10240 cover8p8192 cover8p10240) (concat 14336 cover8p12288 cover8p14336))) (concat 24576 (concat 20480 (concat 18432 cover8p16384 cover8p18432) (concat 22528 cover8p20480 cover8p22528)) (concat 28672 (concat 26624 cover8p24576 cover8p26624) (concat 30720 cover8p28672 cover8p30720)))) (concat 49152 (concat 40960 (concat 36864 (concat 34816 cover8p32768 cover8p34816) (concat 38912 cover8p36864 cover8p38912)) (concat 45056 (concat 43008 cover8p40960 cover8p43008) (concat 47104 cover8p45056 cover8p47104))) (concat 57344 (concat 53248 (concat 51200 cover8p49152 cover8p51200) (concat 55296 cover8p53248 cover8p55296)) (concat 61440 (concat 59392 cover8p57344 cover8p59392) (concat 63488 cover8p61440 cover8p63488)))))
theorem covered : Complete store 6399 5 := by
  intro m l u
  change m<9 at u
  interval_cases m
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
  · exact cover8
