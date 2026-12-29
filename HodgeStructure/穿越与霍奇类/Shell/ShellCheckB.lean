import ShellCheckA

namespace RootShell
set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

theorem batchB : batch 1 = true := by decide +kernel

end RootShell
