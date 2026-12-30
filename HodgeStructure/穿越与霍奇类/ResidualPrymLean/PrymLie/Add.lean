import PrymLie.Fields

/-! Small addition table, in coefficient and evaluation form. -/
namespace PrymLie
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure UV where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

structure Cubic where
  x : Nat
  y : Nat
  z : Nat
  w : Nat

def congruent (p e : Nat) (D : UV) (W : Cubic) : Bool :=
  (W.x + (p-1)*D.a*W.z + D.a*D.b*W.w)%p == (e*D.c)%p &&
  (W.y + (p-1)*D.b*W.z + (D.b*D.b+(p-1)*D.a)*W.w)%p == (e*D.d)%p

def uval (t : Nat) (D : UV) : Nat := D.a + t*(D.b+t)

def cval (t : Nat) (W : Cubic) : Nat := W.x + t*(W.y+t*(W.z+t*W.w))

def addCheck (A B C : UV) (W : Cubic) (h : Nat) : Bool :=
  h % 11 != 0 &&
  congruent 11 1 A W && congruent 11 1 B W && congruent 11 10 C W &&
  (List.range 7).all (fun i =>
    (h*uval i A*uval i B*uval i C + cval i W ^ 2)%11 == poly 11 i D11)

def U1 : UV := ⟨3,6,3,2⟩
def U2 : UV := ⟨5,3,1,3⟩
def U4 : UV := ⟨5,4,6,8⟩
def U5 : UV := ⟨0,2,3,1⟩
def U10 : UV := ⟨0,0,8,0⟩
def U20 : UV := ⟨4,4,5,2⟩
def U40 : UV := ⟨5,1,4,7⟩
def U9 : UV := ⟨1,5,0,4⟩
def U18 : UV := ⟨4,8,6,0⟩
def U36 : UV := ⟨3,9,0,6⟩

theorem low_table :
    addCheck U1 U1 U2 ⟨9,3,2,0⟩ 5 = true ∧
    addCheck U2 U2 U4 ⟨6,10,10,3⟩ 7 = true ∧
    addCheck U1 U4 U5 ⟨8,9,3,10⟩ 4 = true := by decide +kernel

theorem high_table :
    addCheck U5 U5 U10 ⟨3,0,5,0⟩ 5 = true ∧
    addCheck U10 U10 U20 ⟨8,0,6,0⟩ 5 = true ∧
    addCheck U20 U20 U40 ⟨5,0,9,5⟩ 2 = true ∧
    U40.a ≠ U20.a ∧
    addCheck U4 U5 U9 ⟨3,3,7,3⟩ 7 = true ∧
    addCheck U9 U9 U18 ⟨9,4,4,10⟩ 4 = true ∧
    addCheck U18 U18 U36 ⟨10,6,8,5⟩ 2 = true := by decide +kernel

theorem table_suffices (n : Nat) (h : 180 % n = 0)
    (h60 : 60 % n ≠ 0) (h36 : 36 % n ≠ 0) : n % 45 = 0 := by
  have hle : n ≤ 180 := by
    apply Nat.le_of_not_gt
    intro k
    rw [Nat.mod_eq_of_lt k] at h
    contradiction
  have hx : ∀ i ∈ List.range 181,
      180 % i = 0 → 60 % i ≠ 0 → 36 % i ≠ 0 → i % 45 = 0 := by decide +kernel
  exact hx n (List.mem_range.mpr (by omega)) h h60 h36

end PrymLie
