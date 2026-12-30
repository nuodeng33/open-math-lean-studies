import TransitRead
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Basic

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

def slot (Q : Form ℤ V) (D : Submodule ℤ V) (x : V) (m : ℤ) : Prop :=
  ∃ n ∈ D, ∃ y ∈ D, m ∣ Q.q (x+n) ∧ IsCoprime m (Q.b (x+n) y)

theorem preserve (u w : V) (h : m ∣ Q.q x) (g : IsCoprime m (Q.b x u)) :
    m ∣ Q.q (x+m • w) ∧ IsCoprime m (Q.b (x+m • w) u) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,b,e⟩ := g
  constructor
  · refine ⟨z+Q.b x w+m*Q.q w,?_⟩
    rw [pencil,hz]
    ring
  · refine ⟨a-b*(Q.b w u),b,?_⟩
    rw [Q.add,Q.mul]
    linear_combination e

theorem slot_dvd (s : slot Q D x m) (d : n ∣ m) : slot Q D x n := by
  obtain ⟨z,hz,y,hy,hq,hb⟩ := s
  exact ⟨z,hz,y,hy,dvd_trans d hq,hb.of_isCoprime_of_dvd_left d⟩

end Transit
