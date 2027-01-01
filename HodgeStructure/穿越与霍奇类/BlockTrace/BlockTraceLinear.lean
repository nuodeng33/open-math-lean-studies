import BlockTraceColumn

namespace BlockTrace

variable {R : Type*} [CommRing R] {w x y p q : R} {i j : ℕ}

def Regular (w : R) := ∀ a b : R, w*a=w*b → a=b

theorem cancel_power (hw : Regular w) (k : ℕ) (h : w^k*x = w^k*y) : x=y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [pow_succ',mul_assoc] at h
    exact ih (hw _ _ h)

theorem drop (hw : Regular w) (hp : At w i p) (hx : At w j (p*x))
    (h : i ≤ j) : At w (j-i) x := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,he⟩ := hx
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  refine ⟨d*v, (isUnit_of_mul_isUnit_right (show IsUnit (u*d) by rw [hd]; exact isUnit_one)).mul hv, ?_⟩
  apply cancel_power hw i
  calc
    w^i*x = (w^i*u*x)*d := by rw [show w^i*u*x*d=w^i*x*(u*d) by ring,hd,mul_one]
    _ = w^(i+(j-i))*v*d := by rw [he, Nat.add_sub_of_le h]
    _ = _ := by rw [pow_add]; ring

theorem pivot_divides (hp : At w i p) (hy : At w j y) (h : i≤j) : p ∣ y := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  obtain ⟨v,hv⟩ := at_dvd hy h
  refine ⟨v*d,?_⟩
  rw [hv,show w^i*u*(v*d)=w^i*v*(u*d) by ring,hd,mul_one]

theorem scalar_step {a b c t : R} (hp : p*t = b) :
    p*(c-a*t)=p*c-a*b := by rw [← hp]; ring

theorem step_agreement (hw : Regular w) (hp : At w i p) (hq : At w i q)
    (hd : At w j (p*x)) (he : At w j (q*y)) (h : i ≤ j) : agrees w x y :=
  Or.inr ⟨_,drop hw hp hd h,drop hw hq he h⟩

end BlockTrace
