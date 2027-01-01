import ThinChargeSplit

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

abbrev empty : Packet where
  X := Unit
  Y := Unit
  D := 0
  h := 0
  S := 1
  A := 1
  B := 1

theorem empty_good : empty.Good := by
  constructor <;> simp [empty, proj]

def power (p : Packet) : ℕ → Packet
  | 0 => empty
  | n+1 => join p (power p n)

variable {p : Packet}

theorem good_power (hp : p.Good) (n : ℕ) : (power p n).Good := by
  induction n with
  | zero => exact empty_good
  | succ n ih => exact join_good hp ih

theorem signed_step (p : Packet) (n : ℕ) :
    (power p (n+1)).D =
      p.D ⊗ₖ (1 : Matrix (power p n).X (power p n).X ℂ) +
      p.S ⊗ₖ (power p n).D := rfl

theorem signed_adjoint (hp : p.Good) (n : ℕ) :
    (power p (n+1)).Dᴴ =
      p.Dᴴ ⊗ₖ (1 : Matrix (power p n).X (power p n).X ℂ) +
      p.S ⊗ₖ (power p n).Dᴴ := join_adjoint hp (power p n)

theorem residual_size (p : Packet) (n : ℕ) :
    Fintype.card (power p n).Y = (Fintype.card p.Y)^n := by
  induction n with
  | zero =>
    change Fintype.card Unit = _
    rw [Fintype.card_unit, pow_zero]
  | succ n ih =>
    change Fintype.card (p.Y × (power p n).Y) = _
    rw [Fintype.card_prod, ih, pow_succ']
end ThinCharge.Packet
