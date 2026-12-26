module

public import Ch6Upper.Real67Core

@[expose] public section

namespace Ch6Upper.Real67

theorem forward174_rec10 : certifyForward174 rec10 = true := by decide +kernel
theorem adjoint80_rec10 : certifyAdjoint80 rec10 = true := by decide +kernel

end Ch6Upper.Real67
