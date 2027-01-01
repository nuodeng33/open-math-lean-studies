import TriCore
namespace FermatTriples

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem all_valid : ∀ j : Fin 46, valid (j.val+1) := by decide +kernel

end FermatTriples
