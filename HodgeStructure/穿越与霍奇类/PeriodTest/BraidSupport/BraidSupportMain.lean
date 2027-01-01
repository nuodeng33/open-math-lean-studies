import BraidSupportNormal

namespace BraidSupport

variable {I J K L V : Type*} [Fintype K] [Fintype L] [LinearOrder I] [LinearOrder J]
  [AddCommGroup V] [Module ℚ V]

theorem reverse {Z : Type*} {c : Z → Z → ℚ} (h : Joined c) :
    Joined (fun i j => c j i) := by
  intro i j
  induction h j i with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact ih.head ⟨Ne.symm e.1,e.2⟩

theorem read_pair (A : Matrix I K ℚ) (B : Matrix L J ℚ)
    (a : I → K → ℚ) (b : J → L → ℚ)
    (X : V → Matrix I L ℚ) (Y : V → Matrix K J ℚ)
    (v : I × J → V) (f : I × J → Module.Dual ℚ V)
    (hf : ∀ u x, f u x = table A B (X x) (Y x) u.1 u.2)
    (hv : ∀ u, ∃ T, X (v u) = dx A a b u + A * T ∧
                         Y (v u) = dy B a b u + T * B)
    (u t : I × J) : f u (v t) = coeff A B a b u t := by
  obtain ⟨r,hx,hy⟩ := hv t
  rw [hf, hx, hy, clean]
  rfl

variable [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq L]
    [Nontrivial (I × J)] [Module.Finite ℚ V]

theorem one_moving
    (A : Matrix I K ℚ) (B : Matrix L J ℚ) (a : I → K → ℚ) (b : J → L → ℚ)
    (P : Matrix K I ℚ) (R : Matrix J L ℚ) (hp : P * A = 1) (hr : B * R = 1)
    (ha : ∀ i, left A a i i = 2) (hb : ∀ j, right B b j j = 2)
    (hs : Joined (left A a)) (ht : Joined (right B b))
    (X : V → Matrix I L ℚ) (Y : V → Matrix K J ℚ)
    (hk : ∀ x, (∃ T, X x = A * T ∧ Y x = T * B) → x = 0)
    (v : I × J → V) (f : I × J → Module.Dual ℚ V)
    (hf : ∀ u x, f u x = table A B (X x) (Y x) u.1 u.2)
    (hv : ∀ u, ∃ T, X (v u) = dx A a b u + A * T ∧
                         Y (v u) = dy B a b u + T * B)
    (Q : Pairing V)
    (hpres : ∀ i x y, Q.form (x + f i x • v i) (y + f i y • v i) = Q.form x y)
    (H : Submodule ℚ (Module.End ℚ V))
    (hconj : ∀ i T, T ∈ H →
      By (rankOne (v i) (f i)) T ∈ H ∧ By (-rankOne (v i) (f i)) T ∈ H)
    (i : I × J) (hi : rankOne (v i) (f i) ∈ H) :
    (∀ j, (1+rankOne (v j) (f j))*(1-rankOne (v j) (f j)) = 1 ∧
      (1-rankOne (v j) (f j))*(1+rankOne (v j) (f j)) = 1) ∧
    ∀ T, Symplectic Q T → T ∈ H := by
  have he := read_pair A B a b X Y v f hf hv
  constructor
  · intro j
    exact unipotent ((he j j).trans (self_zero ha hb j))
  · have hg : Joined (fun j k => f j (v k)) := by
      simp only [he]
      exact joint ha hb hs ht
    have hz (x : V) (h : ∀ j, f j x = 0) : x = 0 := by
      apply hk
      apply recover P R hp hr
      intro k l
      exact (hf (k,l) x).symm.trans (h (k,l))
    exact fun _ hT => normal Q v f (reverse hg) hz hpres H hconj i hi hT

end BraidSupport
