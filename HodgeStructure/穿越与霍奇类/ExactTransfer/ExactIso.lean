import ExactMirror

namespace Transit.Exact

variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {x e f u v w y t : V} {m n k : ℤ}

/-- Integral parametrization of the second isotropic vector. -/
def companion (e f u v : V) (a b : ℤ) : V :=
  f + a • u + b • v + (-(a * b)) • e

theorem companion_pair (g : Frame Q e f u v) (a b : ℤ) :
    pairs Q e (companion e f u v a b) := by
  obtain ⟨⟨he,hf,hef⟩,⟨hu,hv,huv⟩,⟨hue,huf⟩,⟨hve,hvf⟩⟩ := g
  have hee : Q.b e e=0 := by rw [diagonal,he,mul_zero]
  have hfe : Q.b f e=1 := by rw [Q.sym,hef]
  have hfu : Q.b f u=0 := by rw [Q.sym,huf]
  have hfv : Q.b f v=0 := by rw [Q.sym,hvf]
  have heu : Q.b e u=0 := by rw [Q.sym,hue]
  have hev : Q.b e v=0 := by rw [Q.sym,hve]
  refine ⟨he,?_,?_⟩
  all_goals
    simp only [companion,Q.sum,Q.hom,Q.add,Q.mul,b_add,b_mul,he,hf,hef,hu,hv,huv,
      hue,hve,hee,hfe,hfu,hfv,heu,hev]
    ring

/-- Two linear congruences set the pairing to one modulo the given modulus. -/
theorem adjust_read (g : Frame Q e f u v) (h : IsCoprime m (Q.b x e)) :
    ∃ F, pairs Q e F ∧ m ∣ 1-Q.b x F := by
  obtain ⟨k,l,w⟩ := h
  let a := (Q.b x v-1)*l
  let b := 1-Q.b x f-a*Q.b x u
  refine ⟨_,companion_pair g a b,-(Q.b x v-1)*k*b,?_⟩
  simp only [companion,b_add,b_mul]
  unfold b a
  linear_combination (Q.b x v-1)*(1-Q.b x f-((Q.b x v-1)*l)*Q.b x u)*w

theorem unit_pair {d : ℕ} (hd : d ≠ 0) (g : Frame Q e f u v)
    (hy : IsCoprime (d:ℤ) (Q.b x y)) :
    ∃ E F, pairs Q E F ∧ (d:ℤ) ∣ 1-Q.b x F := by
  obtain ⟨E,u',v',g',h'⟩ := move_to_unit hd g hy
  exact ⟨E,adjust_read g' h'⟩

end Transit.Exact
