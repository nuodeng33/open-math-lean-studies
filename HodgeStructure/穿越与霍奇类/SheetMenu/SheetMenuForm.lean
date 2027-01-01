import SheetMenuGraphs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid

namespace SheetMenu

abbrev H (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

variable {n : ℕ}

def nullPairs (n : ℕ) : Set (H n × H n) := { z | symp z.1 z.2 = 0 }

theorem form_closed : IsClosed (nullPairs n) := by
  have f (i : Fin n) : Continuous (fun x : H n × H n => x.1.1 i * x.2.2 i) :=
    ((continuous_apply i).comp continuous_fst.fst).mul
      ((continuous_apply i).comp continuous_snd.snd)
  have g (i : Fin n) : Continuous (fun x : H n × H n => x.2.1 i * x.1.2 i) :=
    ((continuous_apply i).comp continuous_snd.fst).mul
      ((continuous_apply i).comp continuous_fst.snd)
  exact isClosed_eq
    ((continuous_finsetSum _ (fun i _ => f i)).sub
      (continuous_finsetSum _ (fun i _ => g i))) continuous_const

theorem form_nonempty : (nullPairs n).Nonempty := by
  exact ⟨(0,0),sub_self _⟩

theorem conflict (G : SimpleGraph (Fin n)) (i j : Fin n) (e : G.Adj i j) :
    (row G i,row G j) ∉ nullPairs n := (represented G i j).mpr e

end SheetMenu
