module
public import T26.QuadAxes0
public import T26.QuadAxes1
public import T26.QuadAxes2
public import T26.QuadAxes3
public import T26.QuadAxes4
public import T26.QuadAxes5
public import T26.QuadAxes6
public import T26.QuadAxes7
public import T26.QuadAxes8
public import T26.QuadAxes9
public import T26.QuadAxes10
public import T26.QuadAxes11
public import T26.QuadFamily0
public import T26.QuadFamily1
public import T26.QuadFamily2
public import T26.QuadFamily3
public import T26.QuadConclude

@[expose] public section

namespace T26.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem proof26 : Proof := of_batches (on_bands AxisOK ax0 ax1 ax2 ax3 ax4 ax5 ax6 ax7 ax8 ax9 ax10 ax11) covered0 covered1 covered2 covered3
end T26.Quad
