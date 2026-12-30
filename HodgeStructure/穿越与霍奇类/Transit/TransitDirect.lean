import TransitCollapse

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

def direct (Q : Form ℤ V) (D : Submodule ℤ V) (x : V) (m : ℤ) : Prop :=
    ∃ u ∈ D, ∃ f ∈ D, Q.q (x+u)=m ∧ Q.b (x+u) f=1

theorem every_value {e f : V} (he : e ∈ D) (hf : f ∈ D) (g : pairs Q e f)
    (x : V) (m : ℤ) : direct Q D x m := by
  obtain ⟨a,b,hq,hb⟩ := paired_translate Q g x
  let y := a • e+b • f
  have hy : y ∈ D := D.add_mem (D.smul_mem _ he) (D.smul_mem _ hf)
  refine ⟨y+m • f,D.add_mem hy (D.smul_mem _ hf),f,hf,?_,?_⟩
  · rw [←add_assoc,pencil,hq,hb,g.2.1]
    ring
  · rw [←add_assoc,Q.add,Q.mul,diagonal,g.2.1,hb]
    ring

theorem direct_tuned (h : direct Q D x m) : tuned Q D x m := by
  obtain ⟨u,hu,y,hy,hq,hb⟩ := h
  refine ⟨u,hu,y,hy,0,by simpa using hq,?_⟩
  rw [hb]
  exact isCoprime_one_right

theorem universal {e f : V} (he : e ∈ D) (hf : f ∈ D) (g : pairs Q e f)
    (x : V) (m : ℤ) : hasPlane (lattice Q D x m) :=
  plane_of_slot (tune_slot (direct_tuned (every_value he hf g x m)))

end Transit
