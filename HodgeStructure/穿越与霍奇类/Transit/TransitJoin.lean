import TransitRaise
import Mathlib.Tactic.Abel

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

theorem two_congruences (cop : IsCoprime m n)
    {u v : V} (hu : u ∈ D) (hv : v ∈ D) :
    ∃ z ∈ D, ∃ r s : V, z=u+m • r ∧ z=v+n • s := by
  obtain ⟨a,b,k⟩ := cop
  let z := (b*n) • u + (a*m) • v
  have he (y : V) : y=(a*m) • y+(b*n) • y := by
    rw [←add_smul,k,one_smul]
  refine ⟨z,D.add_mem (D.smul_mem _ hu) (D.smul_mem _ hv),a • (v-u), b • (u-v),?_,?_⟩
  · unfold z
    rw [smul_smul,mul_comm m a,smul_sub,←add_sub_assoc]
    calc
      _ = ((a*m) • u+(b*n) • u) + (a*m) • v - (a*m) • u := by abel
      _ = _ := by rw [←he]
  · unfold z
    rw [smul_smul,mul_comm n b,smul_sub,←add_sub_assoc]
    calc
      _ = ((a*m) • v+(b*n) • v) + (b*n) • u - (b*n) • v := by abel
      _ = _ := by rw [←he]

end Transit
