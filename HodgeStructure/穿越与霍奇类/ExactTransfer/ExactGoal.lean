import ExactIso

namespace Transit.Exact

variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {x e f u v w y t : V} {m n k : ℤ}

/-- First make the pairing exact. Then set the value without changing the pairing. -/
theorem exact_aim (g : pairs Q e f) (hq : m ∣ k-Q.q x)
    (hf : m ∣ 1-Q.b x f) :
    ∃ z : V, Q.q (x+m • z) = k ∧ Q.b (x+m • z) f = 1 := by
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := hf
  let x' := x + (m*b) • e
  have read : Q.b x' f = 1 := by
    unfold x'
    rw [Q.add,Q.mul,g.2.2]
    linear_combination -hb
  let c := a-b*Q.b x e
  have norm : Q.q x' + m*c=k := by
    unfold x' c
    rw [pencil,g.1]
    linear_combination -ha
  refine ⟨b • e+c • f,?_⟩
  rw [smul_add,smul_smul,smul_smul,←add_assoc]
  change Q.q (x'+(m*c) • f)=k ∧ Q.b (x'+(m*c) • f) f=1
  rw [pencil,read,g.2.1,Q.add,read,Q.mul,diagonal,g.2.1]
  simpa only [mul_one,mul_zero,add_zero,and_true] using norm

/-- Exact lifting in a lattice containing two orthogonal hyperbolic planes. -/
theorem lift_value {d : ℕ} (hd : d ≠ 0) (g : Frame Q e f u v)
    (hq : (d:ℤ) ∣ k-Q.q x) (hy : IsCoprime (d:ℤ) (Q.b x y)) :
    ∃ z F : V, Q.q (x+(d:ℤ) • z) = k ∧
      Q.b (x+(d:ℤ) • z) F = 1 ∧ Q.q F = 0 := by
  obtain ⟨E,F,p,h⟩ := unit_pair hd g hy
  obtain ⟨z,hz,hb⟩ := exact_aim p hq h
  exact ⟨z,F,hz,hb,p.2.1⟩

end Transit.Exact
