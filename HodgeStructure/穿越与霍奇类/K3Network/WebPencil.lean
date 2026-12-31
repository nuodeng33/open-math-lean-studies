import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace KSWeb
variable {K ι : Type} [Field K]

structure Pencil (ι K : Type) [Field K] where
  a : ι → K
  b : ι → K
  nz : ∀ i, a i ≠ 0 ∨ b i ≠ 0
  sep : ∀ i j, i ≠ j → a i*b j-b i*a j ≠ 0

namespace Pencil
variable (L : Pencil ι K)

def row (v : ι → K) (i : ι) : K × K := (v i * L.a i, v i * L.b i)

def image (v : ι → K) (x y : K) (i : ι) : K :=
  (L.row v i).1*x+(L.row v i).2*y

def minor (v : ι → K) (i j : ι) : K :=
  (L.row v i).1*(L.row v j).2 - (L.row v i).2*(L.row v j).1

def One (v : ι → K) : Prop :=
  (∃ x y i, L.image v x y i ≠ 0) ∧ ∀ i j, L.minor v i j = 0

theorem factor (v : ι → K) (i j : ι) :
    L.minor v i j=v i*v j*(L.a i*L.b j-L.b i*L.a j) := by
  unfold minor row
  dsimp
  ring

theorem cross (v : ι → K) :
    (∀ i j, L.minor v i j=0) ↔ ∀ i j, i ≠ j → v i*v j=0 := by
  constructor
  · intro h i j hij
    have hh := h i j
    rw [L.factor] at hh
    exact (mul_eq_zero.mp hh).resolve_right (L.sep i j hij)
  · intro h i j
    rw [L.factor]
    by_cases h' : i=j
    · rw [h',mul_comm (L.b j),sub_self,mul_zero]
    · rw [h i j h',zero_mul]

theorem vanishes (v : ι → K) (i : ι) (h : v i=0) (x y : K) :
    L.image v x y i=0 := by
  simp [image,row,h]

theorem nonzero (v : ι → K) (i : ι) (h : v i ≠ 0) :
    ∃ x y, L.image v x y i ≠ 0 := by
  rcases L.nz i with ha|hb
  · refine ⟨1,0,?_⟩
    simpa only [image,row,mul_one,mul_zero,add_zero] using mul_ne_zero h ha
  · refine ⟨0,1,?_⟩
    simpa only [image,row,mul_one,mul_zero,zero_add] using mul_ne_zero h hb

theorem support (v : ι → K) :
    L.One v ↔ ∃ i, v i ≠ 0 ∧ ∀ j, j ≠ i → v j=0 := by
  constructor
  · rintro ⟨⟨x,y,i,hi⟩,hm⟩
    have hv : v i ≠ 0 := fun h => hi (L.vanishes v i h x y)
    refine ⟨i,hv,?_⟩
    intro j hj
    exact (mul_eq_zero.mp ((L.cross v).mp hm j i hj)).resolve_right hv
  · rintro ⟨i,hi,hz⟩
    obtain ⟨x,y,h⟩ := L.nonzero v i hi
    refine ⟨⟨x,y,i,h⟩,(L.cross v).mpr ?_⟩
    intro j k hjk
    by_cases he : j=i
    · rw [he] at hjk
      rw [hz k (Ne.symm hjk),mul_zero]
    · rw [hz j he,zero_mul]

theorem contact (v w : ι → K) (i : ι) :
    (L.row v i).1*(L.row w i).2 - (L.row v i).2*(L.row w i).1=0 := by
  simp only [row]
  ring

theorem injective (v w : ι → K) (h : ∀ x y, L.image v x y=L.image w x y) : v=w := by
  funext i
  by_contra hn
  obtain ⟨x,y,hxy⟩ := L.nonzero (fun j => v j-w j) i (sub_ne_zero.mpr hn)
  apply hxy
  calc
    _ = L.image v x y i - L.image w x y i := by simp only [image,row]; ring
    _ = 0 := by rw [h x y,sub_self]

theorem line (v : ι → K) (h : L.One v) :
    ∃ i, (∀ x y j, j ≠ i → L.image v x y j=0) ∧
      ∀ z : K, ∃ x y, L.image v x y i=z := by
  obtain ⟨i,hv,hz⟩ := (L.support v).mp h
  refine ⟨i,fun x y j hj => L.vanishes v j (hz j hj) x y,?_⟩
  obtain ⟨x,y,hxy⟩ := L.nonzero v i hv
  intro z
  let c := z/L.image v x y i
  refine ⟨c*x,c*y,?_⟩
  calc
    _ = c*L.image v x y i := by simp only [image]; ring
    _ = _ := div_mul_cancel₀ z hxy

end Pencil
end KSWeb
