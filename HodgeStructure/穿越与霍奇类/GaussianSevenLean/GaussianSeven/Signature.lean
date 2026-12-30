/-!
Eigenvalue multiplicities in the order 1, i, -1, -i.
The integer variables measure four times the two ages. Geometry supplies
the Chevalley--Weil hypotheses in capacity. The numeric conclusion singles
out exactly the common-fixed-space-free components.
-/
namespace GaussianSeven

structure Spectrum where
  fixed : Nat
  plusI : Nat
  minus : Nat
  minusI : Nat

def move (x : Spectrum) := x.plusI + x.minus + x.minusI
def age4 (x : Spectrum) := x.plusI + 2*x.minus + 3*x.minusI
def dual4 (x : Spectrum) := 3*x.plusI + 2*x.minus + x.minusI
def weight32 (x : Spectrum) := 3*x.plusI + 4*x.minus + 3*x.minusI
def realR : Spectrum := ⟨7,0,1,0⟩
def involB : Spectrum := ⟨4,0,4,0⟩
def quartC : Spectrum := ⟨2,3,2,1⟩

theorem ages (x : Spectrum) : age4 x + dual4 x = 4 * move x := by
  unfold age4 dual4 move
  omega

theorem direct_weights :
    (weight32 realR,weight32 involB,weight32 quartC)=(4,16,20) := by decide

def total (f : Spectrum → Nat) (n : Nat) := f involB + f quartC + n*f realR

theorem age_table : (total age4 13,total dual4 13,total move 13)=(44,48,23) :=
  by decide

theorem signature (u v q : Nat)
    (hu : 4*u+32=total age4 13+4*q)
    (hv : 4*v+32=total dual4 13+4*q) :
    u=3+q ∧ v=4+q := by
  have tab := age_table
  simp only [Prod.mk.injEq] at tab
  omega

theorem capacity (u v q : Nat)
    (hu : 4*u+32=total age4 13+4*q)
    (hv : 4*v+32=total dual4 13+4*q) :
    u+v=7+2*q ∧ (u*v=12 ↔ q=0) := by
  obtain ⟨rfl,rfl⟩ := signature u v q hu hv
  constructor
  · omega
  · constructor
    · intro eq
      by_cases hz : q=0
      · exact hz
      · have h := Nat.mul_le_mul (show 4 ≤ 3 + q by omega) (show 5 ≤ 4 + q by omega)
        omega
    · intro e
      rw [e]

theorem balance (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 3) :
    a+(4-a)=4 ∧ b+(3-b)+1=4 ∧
      ((4-a)+(3-b)+1 ≥ 1) ∧ ((3-b)+1+a=(4-a)+b ↔ a=b) := by omega

end GaussianSeven
