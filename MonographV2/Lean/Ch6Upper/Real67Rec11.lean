module

public import Ch6Upper.Real67Core

@[expose] public section

namespace Ch6Upper.Real67

theorem forward174_rec11 : certifyForward174 rec11 = true := by decide +kernel
theorem adjoint80_rec11 : certifyAdjoint80 rec11 = true := by decide +kernel

end Ch6Upper.Real67
