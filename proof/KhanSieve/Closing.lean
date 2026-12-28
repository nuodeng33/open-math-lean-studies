module

public import KhanSieve.Drop

/-! Terminal tests on four entries. All cost comparisons use addition of natural numbers. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

structure Move where
  a : ℕ
  b : ℕ
  z : ℕ
  deriving Repr, DecidableEq

/-- Consequences of using two true products at the end. -/
structure Closing (D : Finset ℕ) (n e r : ℕ) (p : Move) (a b : ℕ) : Prop where
  drop : rank D p.z = 0 → r < p.z → a+b = p.z
  equal : rank D p.z = 0 → p.z = r → a+b = r → p.a = a → p.b = b →
    r+e+rank D a+rank D b+1 ≤ n^2+2*n+2
  square : rank D p.z = 0 → r < p.z → rank D r = 1 →
    a+b = p.z → p.a = a → p.b = b → a = b →
    r+e+rank D a+rank D b+4 ≤ n^2+2*n+2

def extra (q : Four) (p : Move) (a b r : ℕ) :=
  if p.z = q.x ∧ a+b = p.z ∧ p.a = a ∧ p.b = b then
    if p.z = r then 1 else if r < p.z ∧ above4 q r = 1 ∧ a=b then 3 else 0
  else 0

def possible (q : Four) (p : Move) (n e t a b : ℕ) : Prop :=
  let r := n^2+n+t
  let i := above4 q a
  let j := above4 q b
  b ≤ a ∧ a ≤ r ∧ e+t+above4 q r+i+j+extra q p a b r ≤ n+2 ∧
    (a+b ≤ r ∨ has q (a+b)) ∧ (r ≤ a+b ∨ has q r) ∧
    (p.z ≠ q.x ∨ q.x ≤ r ∨ a+b=q.x) ∧
    e+t+i+above4 q (r-a) ≤ n+2 ∧ e+t+j+above4 q (r-b) ≤ n+2

instance (q : Four) (p : Move) (n e t a b : ℕ) :
    Decidable (possible q p n e t a b) := by unfold possible;dsimp only;infer_instance

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

variable {p : Move}

lemma pay_extra (last : Last D n e r a b z) (he : Closing D n e r p a b) (h : Shape D q) :
    r+e+above4 q r+above4 q a+above4 q b+extra q p a b r ≤ n^2+2*n+2 := by
  have h₀ := last.total
  have hi := h.above a
  have hj := h.above b
  have hh := h.above r
  have := fee_lower D n a b z
  unfold extra
  split
  next hu =>
    obtain ⟨hz,hy,ha,hb⟩ := hu
    have ht : rank D p.z = 0 := hz.symm ▸ h.rx
    split
    next hr =>
      have := he.equal ht hr (hy.trans hr) ha hb
      have hv : above4 q r = 0 := by rw [h.truncated,← hr,ht];simp
      omega
    split
    next hx =>
      have hl := hx.2.1
      rw [h.truncated] at hl
      have := he.square ht hx.1 (by omega) hy ha hb hx.2.2
      omega
    omega
  omega

end
end MultiplicationBudget.KhanSieve
