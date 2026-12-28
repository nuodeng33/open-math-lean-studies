module

public import LogRank.SquareSlotFixed

/-! Measurements of every order up to twice the inversion parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Finset Matrix Jet Compression
open scoped Classical
variable {X Z : Type} [Fintype Z] {d k : ℕ}

def MonitoredAll (z : X → Z → ℝ) (x : X) (q : Key Z d → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 2*k → ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z x) →
    en (read H q n) ≤ ε^2*(1 + Angle.mass H)

theorem MonitoredAll.even {z : X → Z → ℝ} {x : X} {q : Key Z d → ℝ} {ε : ℝ}
    (h : MonitoredAll z x q k ε) : Monitored z x q k ε :=
  fun s hs hk => h (s+s) (by omega) (by omega)

end LogRank.Square
