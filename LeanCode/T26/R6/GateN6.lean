module
public import T26.R6.PlaneN

@[expose] public section
namespace T26.Wide.N
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate6 : B.gate 2 6 114341648674226 = true := by decide +kernel
end T26.Wide.N
