import ExactPlane

namespace Transit.Exact

variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {x e f u v w y t : V} {m n k : ℤ}

/-- The mixed difference on four vectors reads the missing coordinate. -/
theorem mixed (g : pairs Q u v) (x e f : V) :
    Q.b x f = evalAt Q x e f u + evalAt Q x e f v -
              evalAt Q x e f (u+v) - Q.b x e := by
  unfold evalAt
  rw [b_add,Q.sum,g.2.2]
  ring

/-- Remove the two components in the original hyperbolic plane. -/
theorem normal (g : pairs Q e f) (y : V) :
    y + (-(Q.b y f)) • e + (-(Q.b y e)) • f ∈ orth Q e f := by
  constructor
  · rw [Q.add,Q.mul,Q.add,Q.mul,diagonal,g.1,Q.sym f e,g.2.2]
    ring
  · rw [Q.add,Q.mul,Q.add,Q.mul,diagonal,g.2.1,g.2.2]
    ring

/-- A primitive input modulo a prime has an isotropic companion on this affine chart. -/
theorem prime_chart {p : ℕ} (hp : p.Prime) (g : Frame Q e f u v)
    (hy : IsCoprime (p:ℤ) (Q.b x y)) :
    ∃ t ∈ orth Q e f, IsCoprime (p:ℤ) (evalAt Q x e f t) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra h
  have hz (t : V) (ht : t ∈ orth Q e f) : (evalAt Q x e f t : ZMod p) = 0 := by
    by_contra hn
    exact h ⟨t,ht,(mod_coprime _).mpr hn⟩
  have he := hz 0 (orth Q e f).zero_mem
  have hq : Q.q 0 = 0 := by simpa using Q.hom 0 e
  have hx : Q.b x 0 = 0 := by simpa using b_mul Q 0 x e
  simp only [evalAt,hq,hx,zero_mul,sub_zero,add_zero] at he
  have hf : (Q.b x f : ZMod p) = 0 := by
    rw [mixed g.uv x e f,Int.cast_sub,Int.cast_sub,Int.cast_add,
      hz u g.uo,hz v g.vo,hz _ ((orth Q e f).add_mem g.uo g.vo),he]
    ring
  have ht := hz _ (normal g.ef y)
  rw [evalAt,b_add,b_mul,b_add,b_mul] at ht
  apply (mod_coprime _).mp hy
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,he,hf,
    mul_zero,add_zero,zero_add,sub_zero] using ht

end Transit.Exact
