module
public import T26.R6.PlaneT

@[expose] public section
namespace T26.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate7 : B.gate 3 7 109930134033514 = true := by decide +kernel
end T26.Wide.T
