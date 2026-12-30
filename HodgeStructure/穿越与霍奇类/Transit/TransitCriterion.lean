import TransitIntegral

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

def passAtPrimes (Q : Form ℤ V) (D : Submodule ℤ V) (x : V) (d : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → p ∣ d → slot Q D x p

theorem read_all {d : ℕ} (h : hasPlane (lattice Q D x d)) :
    passAtPrimes Q D x d := by
  intro p hp hpd
  let _ : Fact p.Prime := ⟨hp⟩
  exact slot_of_plane (by exact_mod_cast hpd) h

theorem integral_test {d : ℕ} (hd : d≠0) :
    hasPlane (lattice Q D x d) ↔ passAtPrimes Q D x d :=
  ⟨read_all,fun h => plane_of_slot (simultaneous hd h)⟩

theorem one_column {d : ℕ} (hd : d≠0) :
    hasPlane (lattice Q D x d) ↔ slot Q D x d :=
  ⟨fun h => simultaneous hd (read_all h),plane_of_slot⟩

theorem all_vanish {p : ℕ} [Fact p.Prime] (h : ∀ n ∈ D, ∀ y ∈ D,
    (Q.b (x+n) y : ZMod p) = 0) : ¬slot Q D x p := by
  rintro ⟨u,hu,v,hv,_,c⟩
  exact (mod_coprime _).mp c (h u hu v hv)

end Transit
