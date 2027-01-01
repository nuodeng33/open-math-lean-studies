import BlockTraceTransfer
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BlockTrace

variable {R : Type*} [CommRing R] {w u v x y : R} {i j : ℕ}

def Small (w : R) := ∀ t : R, IsUnit (1+w*t)

def At (w : R) (n : ℕ) (x : R) := ∃ v, IsUnit v ∧ x=w^n*v

theorem nil_small (h : IsNilpotent w) : Small w :=
  fun t => by
    apply IsNilpotent.isUnit_one_add
    obtain ⟨i,hi⟩ := h
    exact ⟨i, by rw [mul_pow,hi,zero_mul]⟩

theorem add_later (hw : Small w) (hu : IsUnit u) (x : R) :
    IsUnit (u+w*x) := by
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  have h : u*(1+w*(d*x))=u+w*x := by
    calc
      _ = u + w*x*(u*d) := by ring
      _ = _ := by rw [hd,mul_one]
  exact h ▸ hu.mul (hw (d*x))

theorem at_unit (w : R) (hu : IsUnit u) : At w 0 u :=
  ⟨u,hu, by rw [pow_zero,one_mul]⟩

theorem at_mul (hx : At w i x) (hy : At w j y) : At w (i+j) (x*y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u*v,hu.mul hv, by rw [pow_add]; ring⟩

theorem at_pow (hx : At w i x) (k : ℕ) : At w (i*k) (x^k) := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨u^k,hu.pow k, by rw [mul_pow,pow_mul]⟩

theorem at_dvd (hx : At w i x) (h : j≤i) : w^j ∣ x := by
  obtain ⟨u,_,rfl⟩ := hx
  exact dvd_mul_of_dvd_left (pow_dvd_pow w h) _

theorem at_ext (hw : Small w) (hx : At w i x) (hy : w^(i+1) ∣ y) :
    At w i (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨_,add_later hw hu v,by rw [pow_succ]; ring⟩

theorem at_leading (hw : Small w) (x : R) (hk : 1≤i) :
    At w 0 (1+w^i*x) := by
  obtain ⟨t,ht⟩ := pow_dvd_pow w hk
  exact at_unit _ (by rw [ht,pow_one,mul_assoc]; exact hw _)

end BlockTrace
