import ShellCheckB

namespace RootShell
set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

theorem batchC : batch 2 = true := by decide +kernel

end RootShell
