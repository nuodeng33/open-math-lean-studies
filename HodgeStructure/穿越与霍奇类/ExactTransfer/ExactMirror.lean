import ExactPatch

namespace Transit.Exact

variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {x e f u v w y t : V} {m n k : ℤ}

/-- The second hyperbolic plane survives the change of companion vector. -/
theorem move_frame (g : Frame Q e f u v) (h : t ∈ orth Q e f) :
    Frame Q (e+t+(-Q.q t) • f) f
      (u+(-Q.b u t) • f) (v+(-Q.b v t) • f) := by
  obtain ⟨⟨he,hf,hef⟩,⟨hu,hv,huv⟩,⟨hue,huf⟩,⟨hve,hvf⟩⟩ := g
  obtain ⟨hte,htf⟩ := h
  have hff : Q.b f f=0 := by rw [diagonal,hf,mul_zero]
  have hfe : Q.b f e=1 := by rw [Q.sym,hef]
  have het : Q.b e t=0 := by rw [Q.sym,hte]
  have hft : Q.b f t=0 := by rw [Q.sym,htf]
  have hfv : Q.b f v=0 := by rw [Q.sym,hvf]
  refine ⟨⟨?_,hf,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    simp only [Q.sum,Q.hom,Q.add,Q.mul,b_add,b_mul,he,hf,hef,hu,hv,huv,
      hue,huf,hve,hvf,htf,hff,hfe,het,hft,hfv]
    ring

theorem move_to_unit {d : ℕ} (hd : d≠0) (g : Frame Q e f u v)
    (hy : IsCoprime (d:ℤ) (Q.b x y)) :
    ∃ E u' v', Frame Q E f u' v' ∧ IsCoprime (d:ℤ) (Q.b x E) := by
  obtain ⟨a,ha,hb⟩ := one_chart hd g hy
  refine ⟨_,_,_,move_frame g ha,?_⟩
  rw [b_add,b_mul,b_add]
  simpa only [evalAt,neg_mul,←sub_eq_add_neg] using hb
end Transit.Exact
