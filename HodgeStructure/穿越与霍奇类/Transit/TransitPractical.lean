import TransitTransport

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

def state (Q : Form ℤ V) (D : Submodule ℤ V) (x : V) (m : ℤ) : Space where
  base := Whole D
  q := (lattice Q D x m).q
  b := (lattice Q D x m).b

def tuned (Q : Form ℤ V) (D : Submodule ℤ V) (x : V) (m : ℤ) : Prop :=
  ∃ u ∈ D, ∃ y ∈ D, ∃ k : ℤ, Q.q (x+u)=m*(1+m*k) ∧ IsCoprime m (Q.b (x+u) y)

theorem tune (h : slot Q D x m) : tuned Q D x m := by
  obtain ⟨u,hu,y,hy,⟨c,hc⟩,a,b,hb⟩ := h
  let v := ((1-c)*b) • y
  have h1 := (preserve (Q:=Q) (x:=x+u) (m:=m) y v ⟨c,hc⟩ ⟨a,b,hb⟩).2
  refine ⟨u+m • v,D.add_mem hu (D.smul_mem _ (D.smul_mem _ hy)),
    y,hy,Q.q v-(1-c)*a,?_,?_⟩
  · rw [←add_assoc,pencil]
    have hv : Q.b (x+u) v=(1-c)*b*Q.b (x+u) y := b_mul _ _ _ _
    rw [hv]
    linear_combination hc + m*(1-c)*hb
  · rwa [←add_assoc]

theorem tune_slot (h : tuned Q D x m) : slot Q D x m := by
  obtain ⟨u,hu,v,hv,t,hq,hb⟩ := h
  exact ⟨u,hu,v,hv,⟨_,hq⟩,hb⟩

end Transit
