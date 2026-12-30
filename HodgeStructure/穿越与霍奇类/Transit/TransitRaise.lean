import TransitInteger

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

theorem square_step (s : slot Q D x m) : slot Q D x (m*m) := by
  obtain ⟨u,hu,y,hy,⟨c,hc⟩,hb⟩ := s
  obtain ⟨a,b,g⟩ := hb
  let v := (-c*b) • y
  have hd := (preserve (Q:=Q) y v (x:=x+u) (m:=m) ⟨c,hc⟩ ⟨a,b,g⟩).2
  refine ⟨u + m • v,D.add_mem hu (D.smul_mem _ (D.smul_mem _ hy)),y,hy,?_⟩
  rw [←add_assoc]
  refine ⟨⟨c*a + Q.q v,?_⟩,hd.mul_left hd⟩
  rw [pencil]
  have hv : Q.b (x+u) v=(-c*b)*Q.b (x+u) y := b_mul _ _ _ _
  rw [hv]
  linear_combination hc - m*c*g

theorem prime_step (s : slot Q D x m) (h : n ∣ m) : slot Q D x (n*m) :=
  slot_dvd (square_step s) (mul_dvd_mul h (dvd_refl _))

theorem preserve_both (u v w : V) (h : m ∣ Q.q x) (g : IsCoprime m (Q.b x u)) :
    m ∣ Q.q (x+m • w) ∧ IsCoprime m (Q.b (x+m • w) (u+m • v)) := by
  obtain ⟨hq,hc⟩ := preserve u w h g
  refine ⟨hq,?_⟩
  obtain ⟨a,b,t⟩ := hc
  refine ⟨a-b*Q.b (x+m • w) v,b,?_⟩
  rw [b_add,b_mul]
  linear_combination t

end Transit
