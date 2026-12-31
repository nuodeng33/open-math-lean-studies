import Init

/-!
Squarefree exterior monomials in twelve degree-one generators modulo two.
A monomial is encoded by the mask of its support. A polynomial is a list
with repetitions. Its coefficient at each mask is the parity of occurrences.
-/
namespace PFBridge.Ext

abbrev Form := List Nat

def mulOne (a : Nat) (q : Form) : Form :=
  q.filterMap fun b => if a &&& b = 0 then some (a ||| b) else none

def cup (p q : Form) : Form := p.flatMap (fun a => mulOne a q)

def atom (n : Nat) : Form := [2 ^ n]
def coeff (i : Nat) : Form → Bool
  | [] => false
  | x :: l => decide (x = i) ^^ coeff i l

def bits : Form → Nat
  | [] => 0
  | x :: l => (2 ^ x) ^^^ bits l

theorem bits_coeff (p : Form) (i : Nat) : (bits p).testBit i = coeff i p := by
  induction p with
  | nil => simp [bits, coeff]
  | cons x l ih => rw [bits, coeff, Nat.testBit_xor, Nat.testBit_two_pow, ih]

theorem coeff_congr {p q : Form} (h : bits p = bits q) (i : Nat) : coeff i p = coeff i q := by
  rw [← bits_coeff, ← bits_coeff, h]

def a (i : Nat) : Form := atom (4*i)
def b (m : Bool) (i : Nat) : Form := atom (4*i+1) ++ (if m then a i else [])
def s (i : Nat) : Form := atom (4*i+2)
def t (m : Bool) (i : Nat) : Form := atom (4*i+3) ++ (if m then s i else [])

infixl:70 " ⬝ " => cup
def A (i : Nat) := a i ⬝ s i
def B (m : Bool) (i : Nat) := b m i ⬝ t m i
def V (m : Bool) (i : Nat) := b m i ⬝ s i
def point (m : Bool) (i : Nat) := a i ⬝ b m i ⬝ s i ⬝ t m i
def g (m : Bool) (i j : Nat) := (a i ⬝ b m j) ++ (b m i ⬝ a j)
def l (m : Bool) (i j : Nat) := (s i ⬝ t m j) ++ (t m i ⬝ s j)
def r (m : Bool) (i j : Nat) := (a i ⬝ t m j) ++ (b m i ⬝ s j)
def h (m : Bool) (i : Nat) := r m i i

def cyc (f : Nat → Nat → Nat → Form) := f 0 1 2 ++ f 1 2 0 ++ f 2 0 1
def H (m : Bool) := cyc fun i _ _ => h m i
def T (m : Bool) := cyc fun i j _ => point m i ++ (h m i ⬝ h m j)
def C (m : Bool) := (h m 0 ⬝ h m 1) ++
  cyc fun i j _ => point m i ++ (s i ⬝ b m j ⬝ r m i j)
def F (m : Bool) := cyc fun i j k => V m i ⬝ g m j k ⬝ l m j k
def Z (m : Bool) := r m 0 2 ⬝ r m 2 1 ⬝ r m 1 0
def sumV (m : Bool) := cyc fun i _ _ => V m i
def period := h false 0 ⬝ A 1 ⬝ B false 2
def defect := cyc fun i j k => point false i ⬝ ((A j ⬝ h false k) ++ (h false j ⬝ A k))

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem triangle : bits (F false) =
    bits (Z false ++ (H false ⬝ C false) ++ (T false ⬝ sumV false)) := by
  decide +kernel

theorem triangle_coeff (i : Nat) : coeff i (F false) =
    coeff i (Z false ++ (H false ⬝ C false) ++ (T false ⬝ sumV false)) :=
  coeff_congr triangle i

theorem primitive : bits (H false ⬝ period) = 0 := by decide +kernel

theorem pairing : coeff 4095 (F false ⬝ period) = true := by decide +kernel

theorem h_square : bits (H false ⬝ H false) = 0 := by decide +kernel

theorem shear_h : bits (H true) = bits (H false) := by decide +kernel

theorem shear_z : bits (Z true) = bits (Z false) := by decide +kernel

theorem shear_defect :
    bits ((H false ⬝ F false) ++ (H true ⬝ F true)) = bits defect := by
  decide +kernel

theorem defect_nonzero : bits defect ≠ 0 := by decide +kernel

end PFBridge.Ext
