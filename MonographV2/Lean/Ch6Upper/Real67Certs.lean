module

public import Ch6Upper.Real67CertsA
public import Ch6Upper.Real67Rec10
public import Ch6Upper.Real67Rec11
public import Ch6Upper.Real67Fwd12
public import Ch6Upper.Real67Fwd13
public import Ch6Upper.Real67Fwd14
public import Ch6Upper.Real67Fwd15
public import Ch6Upper.Real67Fwd16
public import Ch6Upper.Real67Fwd17
public import Ch6Upper.Real67Fwd18
public import Ch6Upper.Real67Adj12
public import Ch6Upper.Real67Adj13
public import Ch6Upper.Real67Adj14
public import Ch6Upper.Real67Adj15
public import Ch6Upper.Real67Adj16
public import Ch6Upper.Real67Adj17
public import Ch6Upper.Real67Adj18

/-! Aggregated kernel verification of all 19 forward (`2^-174`) and all 19 reverse/adjoint (`2^-80`)
certificates from `real67.json` (`REAL-SPECTRA-67.md` §§2–3). -/

@[expose] public section

namespace Ch6Upper.Real67

theorem all19_forward174_certified : records19.all certifyForward174 = true := by
  simp [records19, forward174_rec0, forward174_rec1, forward174_rec2,
    forward174_rec3, forward174_rec4, forward174_rec5, forward174_rec6,
    forward174_rec7, forward174_rec8, forward174_rec9, forward174_rec10,
    forward174_rec11, forward174_rec12, forward174_rec13, forward174_rec14,
    forward174_rec15, forward174_rec16, forward174_rec17, forward174_rec18]

theorem all19_adjoint80_certified : records19.all certifyAdjoint80 = true := by
  simp [records19, adjoint80_rec0, adjoint80_rec1, adjoint80_rec2,
    adjoint80_rec3, adjoint80_rec4, adjoint80_rec5, adjoint80_rec6,
    adjoint80_rec7, adjoint80_rec8, adjoint80_rec9, adjoint80_rec10,
    adjoint80_rec11, adjoint80_rec12, adjoint80_rec13, adjoint80_rec14,
    adjoint80_rec15, adjoint80_rec16, adjoint80_rec17, adjoint80_rec18]

end Ch6Upper.Real67
