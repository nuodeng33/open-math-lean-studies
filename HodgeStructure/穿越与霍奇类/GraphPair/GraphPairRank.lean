import GraphPairTransport

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem both_rank [FiniteDimensional ℚ V] (n : ℕ) (hv : Module.finrank ℚ V = n)
    {q : Form V} {F G : Module.End ℚ (V × V)} {s a : ℚ} (h : Good q F G s a) :
    Module.finrank ℚ (LinearMap.range (F-G)) = n := h.2.2.2.2.trans hv

theorem double_dimension [FiniteDimensional ℚ V] {n : ℕ} (hv : Module.finrank ℚ V = n) :
    Module.finrank ℚ (V × V) = n+n := by
  rw [Module.finrank_prod,hv]

end GraphPair
