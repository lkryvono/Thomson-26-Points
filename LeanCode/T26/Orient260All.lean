module
public import T26.Certificates.Orient.Orient260H4P0
public import T26.Certificates.Orient.Orient260H5P0
public import T26.Certificates.Orient.Orient260H6P0
public import T26.Certificates.Orient.Orient260H6P2048
public import T26.Certificates.Orient.Orient260H7P0
public import T26.Certificates.Orient.Orient260H7P2048
public import T26.Certificates.Orient.Orient260H7P4096
public import T26.Certificates.Orient.Orient260H7P6144
public import T26.Certificates.Orient.Orient260H7P8192
public import T26.Certificates.Orient.Orient260H7P10240
public import T26.Certificates.Orient.Orient260H7P12288
public import T26.Certificates.Orient.Orient260H7P14336
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal260
open X3.Registry
theorem cover4 : Checks store 1332 4 4 0 256 := cover4p0
theorem cover5 : Checks store 1332 4 5 0 1024 := cover5p0
theorem cover6 : Checks store 1332 4 6 0 4096 := (concat 2048 cover6p0 cover6p2048)
theorem cover7 : Checks store 1332 4 7 0 16384 := (concat 8192 (concat 4096 (concat 2048 cover7p0 cover7p2048) (concat 6144 cover7p4096 cover7p6144)) (concat 12288 (concat 10240 cover7p8192 cover7p10240) (concat 14336 cover7p12288 cover7p14336)))
theorem covered : Complete store 1332 4 := by
  intro m l u
  change m<8 at u
  interval_cases m
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
