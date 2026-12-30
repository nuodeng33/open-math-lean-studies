import TransitCombine
import Mathlib.Data.ZMod.Coprime
import Mathlib.Algebra.Field.ZMod

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}
variable {p : ℕ} [Fact p.Prime] {z i : ℤ} {u y : V}

theorem mod_coprime (a : ℤ) :
    IsCoprime (p:ℤ) a ↔ (a : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.eq_zero_iff_gcd_ne_one,Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm]
  exact (not_not).symm

theorem residue_slot (hu : u ∈ D) (hy : y ∈ D)
    (hq : (Q.q (x+u) : ZMod p)=0) (hb : (Q.b (x+u) y : ZMod p)≠0) :
    slot Q D x p := by
  exact ⟨u,hu,y,hy,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hq,
    (mod_coprime _).mpr hb⟩

theorem mul_back (hz : (z : ZMod p)≠0) : ∃ d : ℤ, (d : ZMod p)*z=1 := by
  obtain ⟨a,b,h⟩ := (mod_coprime _).mpr hz
  refine ⟨b,?_⟩
  have w := congrArg (fun r : ℤ => (r : ZMod p)) h
  simpa using w

end Transit
