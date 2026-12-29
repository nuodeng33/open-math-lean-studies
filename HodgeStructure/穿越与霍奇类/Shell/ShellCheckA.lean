import ShellBalance

namespace RootShell

def tested (i : Slot) (a : Axis) (u v : Coord) : Bool := by
  exact @decide (matchAt i a u v) (by unfold matchAt; infer_instance)

def batch (a : Axis) : Bool :=
  (List.finRange 48).all fun i =>
    (List.finRange 4).all fun j =>
      (List.finRange 4).all fun k => tested i a j k

set_option maxRecDepth 5500
set_option maxHeartbeats 2800000

theorem batchA : batch 0 = true := by decide +kernel

end RootShell
