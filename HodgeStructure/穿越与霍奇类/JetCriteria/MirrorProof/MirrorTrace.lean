import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Mirror

structure Second (K : Type*) where
  a : K
  b : K
  c : K
  d : K

namespace Second
variable {K : Type*} [Field K] (P Q : Second K)

def act (v : K × K) := (P.a*v.1+P.b*v.2,P.c*v.1+P.d*v.2)
def diagonal (x y : K) (v : K × K) := (x*v.1,y*v.2)
def tr := P.a+P.d
def det := P.a*P.d-P.b*P.c
def trProd (x y : K) := x*P.a+y*P.d

theorem diagonal_entries (x y : K) (sep : x ≠ y)
    (eq : P.tr = Q.tr) (e : P.trProd x y = Q.trProd x y) :
    P.a = Q.a ∧ P.d = Q.d := by
  unfold tr at eq
  unfold trProd at e
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr sep)
    linear_combination e - y * eq
  · apply mul_left_cancel₀ (sub_ne_zero.mpr sep)
    linear_combination x * eq - e

theorem intertwine (x y : K) (sep : x ≠ y)
    (bp : P.b ≠ 0) (cp : P.c ≠ 0)
    (eq : P.tr = Q.tr) (e : P.trProd x y = Q.trProd x y) (detEq : P.det = Q.det) :
    ∃ r : K, r ≠ 0 ∧
      (∀ v, diagonal r 1 (diagonal x y v) = diagonal x y (diagonal r 1 v)) ∧
      (∀ v, diagonal r 1 (P.act v) = Q.act (diagonal r 1 v)) := by
  obtain ⟨a,d⟩ := P.diagonal_entries Q x y sep eq e
  unfold det at detEq
  rw [a,d] at detEq
  have cross : P.b*P.c = Q.b*Q.c := sub_right_inj.mp detEq
  have bq : Q.b ≠ 0 := by
    intro h
    apply mul_ne_zero bp cp
    rw [cross,h,zero_mul]
  refine ⟨Q.b/P.b, div_ne_zero bq bp, ?_, ?_⟩
  · rintro ⟨u,v⟩
    apply Prod.ext <;> simp only [diagonal] <;> ring
  · rintro ⟨u,v⟩
    apply Prod.ext
    · simp only [act,diagonal,a]
      field_simp
    · simp only [act,diagonal,d]
      field_simp
      linear_combination u * cross

end Second
end Mirror
