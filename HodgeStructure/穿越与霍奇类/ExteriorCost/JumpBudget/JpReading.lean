import JpList

noncomputable section

open Finset Classical
namespace Jump

theorem compress {d N : ℕ} (n : Fin N → ℕ) (x : Fin N → G) (sgn : Fin N → ℤ)
    (pn : ∀ i, 0 < n i) (dx : ∀ i, d • x i = 0) (unit : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (jump : ∀ t : G, (∑ i, if n i • t = x i then sgn i else 0) = 0) :
    ∃ l : List (Stamp d N), (l.map Stamp.price).sum ≤ budget N ∧
      (l.map Stamp.tag).sum = ∑ i, sgn i • unitAt (x i) := by
  let w (i : Fin N) := Atom.mk (n i) (x i) (sgn i)
  have ok : Legal d univ w := fun i _ => ⟨pn i,dx i,unit i⟩
  have hw : Vanishes univ w := by
    ext t
    simpa [Atom.mask,w] using jump t
  have h := total d N (N+1) le_rfl univ w (by simp) ok hw
  simpa [Atom.cash,w] using unpack h

theorem dist_at {p : ℕ} (hp : p.Prime) (a t : G) :
    dist p a t = (if t=p • a then 1 else 0) - (if p • t=p • a then 1 else 0) := by
  simp only [dist,Pi.sub_apply,Finset.sum_apply,unitAt]
  simp_rw [add_comm a, ← sub_eq_iff_eq_add]
  rw [sum_ite_eq]
  simp only [memK hp.pos, smul_sub,sub_eq_zero]

theorem support {d N : ℕ} (c : Stamp d N) (t : G) (nz : c.tag t ≠ 0) :
    d • t = 0 := by
  have hit : t = c.p • c.a ∨ c.p • t = c.p • c.a := by
    by_contra h
    have h1 : t ≠ c.p • c.a := fun e => h (.inl e)
    have h2 : c.p • t ≠ c.p • c.a := fun e => h (.inr e)
    apply nz
    unfold Stamp.tag
    cases c.dir <;> simp [dist_at c.prime,h1,h2]
  rcases hit with hit|hit
  · rw [hit,smul_comm,c.base,smul_zero]
  obtain ⟨k,hk⟩ := c.dvd
  rw [hk,mul_comm,mul_smul,hit,← mul_smul,mul_comm,← hk,c.base]

end Jump
