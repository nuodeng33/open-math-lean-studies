import Init

namespace EightCore

structure Core where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

-- The first entry is fixed to 389. Even parity denotes a positive sign.
def signed (x parity : Nat) : Nat :=
  if parity % 2 == 0 then x else 420-x

def label (k u v p q : Nat) : Nat :=
  let i := k % 2
  let j := (k / 2) % 2
  (signed 105 i + signed 140 j + signed (60*u) (i+j+p)
                              + signed (84*v) (i+j+q)) % 420

-- Five slots use bits 0..9, the row signs then use bits 10 and 11,
-- the second column uses bit 12.
def unpack (i : Nat) : Core :=
  let a₂ := i / 1024
  let a₃ := i / 2048
  let b₂ := i / 4096
  ⟨label i 1 2 0 b₂, label (i/4) 2 1 a₂ 0, label (i/16) 2 2 a₂ b₂,
      label (i/64) 3 1 a₃ 0, label (i/256) 3 2 a₃ b₂⟩

def total (x : Core) (u : Nat) : Nat :=
  (389*u)%420 + (x.a*u)%420 + (x.b*u)%420 + (x.c*u)%420 +
                    (x.d*u)%420 + (x.e*u)%420

def neq (x y : Nat) : Nat := if x == y then 0 else 1
def gaps (x y : Core) : Nat :=
  neq x.a y.a + neq x.b y.b + neq x.c y.c + neq x.d y.d + neq x.e y.e

def small : List (Nat × Nat) :=
  [(555,151), (651,211), (683,407), (1048,403), (1560,179), (1714,271), (2048,43), (2088,109), (2321,97), (2594,41), (2688,289), (2728,41), (2867,41), (3456,103), (3458,299), (3464,419), (4439,169), (4447,197), (4951,137), (5156,151), (5158,23), (5284,263), (6144,41), (6184,193), (6417,41), (6690,83), (6784,373), (6824,377), (6963,137), (7402,247), (7744,271), (7776,83)]

def certificate (i u : Nat) : Bool :=
  let a := total (unpack i) u
  Nat.gcd u 420 == 1 && decide (1596 ≤ a) &&
    (decide (1680 ≤ a) || small.contains (i,u))

def witness (i : Nat) : Prop := ∃ u, certificate i u = true

def block (a bits : Nat) : Bool :=
  (List.range 64).all fun r =>
    certificate (a+r) ((bits >>> (9*r)) % 512)

theorem from_block {a i bits : Nat} (h : block a bits = true)
    (lo : a ≤ i) (hi : i < a+64) : witness i := by
  have h' := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at h'
  exact ⟨_,h'⟩

theorem residue_change (x y u : Nat) :
    (x*u)%420 ≤ (y*u)%420 + 419 * neq x y := by
  by_cases h : x=y
  · simp [h, neq]
  · have h' : neq x y = 1 := by simp [neq,h]
    rw [h']
    omega

theorem total_change (x y : Core) (u : Nat) :
    total x u ≤ total y u + 419*gaps x y := by
  have ha := residue_change x.a y.a u
  have hb := residue_change x.b y.b u
  have hc := residue_change x.c y.c u
  have hd := residue_change x.d y.d u
  have he := residue_change x.e y.e u
  unfold total gaps
  omega

def Tested (a b : Nat) : Prop := ∀i, a ≤ i → i < b → witness i

theorem interval {a bits : Nat} (h : block a bits = true) :
    Tested a (a+64) := fun _ lo hi => from_block h lo hi

theorem merge {a b c : Nat} (h : Tested a b) (k : Tested b c) : Tested a c := by
  intro i lo hi
  by_cases hi' : i < b
  · exact h i lo hi'
  · exact k i (by omega) hi

end EightCore
