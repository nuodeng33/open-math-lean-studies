import FullTurn
import Mathlib.Tactic.Ring

namespace Sheets

def moves (x y : ℕ) : Prop :=
  ∃ a b c : ℕ, (2*a+c)%12=x%12 ∧ (2*b+11*c)%12=y%12

theorem parity (x y : ℕ) :
    moves x y ↔ x%2=y%2 := by
  constructor
  · rintro ⟨a,b,c,h,k⟩
    omega
  · intro h
    by_cases hx : x%2=0
    · exact ⟨x/2,y/2,0,by omega,by omega⟩
    · exact ⟨x/2,y/2+1,1,by omega,by omega⟩

theorem primitive (k : Fin 12) (h : k.val.Coprime 12) :
    k.val=1 ∨ k.val=5 ∨ k.val=7 ∨ k.val=11 := by
  revert h k
  decide +kernel

def four (a b c d k : ℕ) : ℕ :=
  (a*k)%12 + (b*k)%12 + (c*k)%12 + (d*k)%12

def tri (a b c k : ℕ) : ℕ := (a*k)%12 + (b*k)%12 + (c*k)%12

def residual (k : ℕ) : ℕ :=
  k%6 + (2*k)%6 + k%6 + k%6 + k%6

def hX (k : ℕ) : ℕ := 3 - four 1 2 4 5 k / 12
def hY (k : ℕ) : ℕ := 3 - four 2 2 3 5 k / 12
def hU (k : ℕ) : ℕ := 2 - tri 1 5 6 k / 12
def hV (k : ℕ) : ℕ := 2 - tri 2 2 8 k / 12

def hZ (k : ℕ) : ℕ := 2 - (k%6+k%6+4*k%6)/6

theorem divided (k : ℕ) :
    (2*k)%12 + (4*k)%12 + (2*k)%12 + (2*k)%12 + (2*k)%12 = 2*residual k ∧
    tri 2 2 8 k = 2 * (k%6+k%6+4*k%6) := by
  have d (m : ℕ) : (2*m)%12 = 2*(m%6) := Nat.mul_mod_mul_left 2 m 6
  have e : (4*k)%12 = 2*((2*k)%6) := by rw [← d];congr 1;ring
  have f : (8*k)%12 = 2*((4*k)%6) := by rw [← d];congr 1;ring
  unfold residual tri
  rw [d,e,f]
  omega

theorem branchPair :
    1 + (7*5)%12 = 12 ∧ 5 + (7*3)%12 = 14 ∧ (7*2)%12=2 ∧
    moves 1 11 ∧ moves 5 9 ∧ moves 2 0 ∧ moves 0 2 ∧ ¬ moves 1 0 := by
  simp only [parity]
  decide +kernel

theorem readThree (k : Fin 12) (hk : k.val.Coprime 12) :
    let i := k.val
    hZ i = hV i ∧
    tri 1 2 9 i = tri 2 2 8 i ∧ tri 4 5 3 i = tri 1 5 6 i ∧
    tri 3 5 4 i = tri 1 5 6 i ∧
    hX i = hU i+hV i ∧ hY i = hU i+hV i ∧
    hY (5*i)+hV i=hU i+1 ∧ hY (5*i)+hY (7*i)=2 := by
  revert hk k
  decide +kernel

theorem fivePure (k : Fin 12) (hk : k.val.Coprime 12) :
    let i := k.val
    (residual i = 6 ∧ hZ i = 1) ∨ (residual i = 24 ∧ hZ i = 0) := by
  revert hk k
  decide +kernel

def types (p q z : ℕ) : List ℕ :=
  [ p*q*(1-z),
    p*q*z+(p*(2-q)+(2-p)*q)*(1-z),
    (2-p)*(2-q)*(1-z)+(p*(2-q)+(2-p)*q)*z,
    (2-p)*(2-q)*z ]

theorem tensors (k : Fin 12) (hk : k.val.Coprime 12) :
    let i := k.val
    types (hX i) (hY (7*i)) (hZ i) = [0,2,2,0] ∧
    types (hX i) (hY (5*i)) (hU i) = [0,2,2,0] := by
  revert hk k
  decide +kernel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem transfer {a : K} (ha : IsPrimitiveRoot a 12) (T : Module.End K V)
    (k : Fin 12) (hk : k.val.Coprime 12) :
    let i := k.val
    (shift 1 (1 : Module.End K V)).eigenspace (a^i) = ⊥ ∧
    Module.finrank K ((shift 1 T).eigenspace (a^i)) =
      Module.finrank K (T.eigenspace ((a^i)^2)) ∧
    (residual i = 6 ∧ hV i = 1 ∨ residual i = 24 ∧ hV i = 0) ∧
    hY (5*i) + hV i = hU i + 1 ∧
    types (hX i) (hY (7*i)) (hZ i) = [0,2,2,0] ∧
    types (hX i) (hY (5*i)) (hU i) = [0,2,2,0] := by
  obtain ⟨h,_,_,_,_,_,ht,_⟩ := readThree k hk
  have eh := fivePure k hk
  dsimp only at eh
  rw [h] at eh
  exact ⟨topZero (ha.pow_of_coprime k.val hk) (by decide),multiplicity _ T _,eh,ht,tensors k hk⟩

end Sheets
