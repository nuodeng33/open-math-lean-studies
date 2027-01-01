import CmUndo

namespace CyclicCM
open Finset
variable {I : Type} [Fintype I] (D : I → I → ℤ) (S : I ≃ I)

def columns (m : ℕ) := ∀ j, ∑ i, D i j = (m:ℤ)+1
def act (x : I → ℤ) (i : I) := ∑ j, D i j * x j
def rowA (x : I → ℤ) (i : I) := mass x - 2*act D x i
def rowB (y : I → ℤ) (i : I) := mass y - 2*y i
def right (z : I → ℤ) (i : I) := act D (neighbors S z) i - mass z
def balanced (x y : I → ℤ) : Prop := ∀ i, rowA D x i + rowB y i = 0

theorem act_mass {m : ℕ} (h : columns D m) (x : I → ℤ) :
    mass (act D x) = ((m:ℤ)+1)*mass x := by
  unfold mass act
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,h]

theorem rowA_mass {m : ℕ} (hs : Cycle S m) (h : columns D m)
    (x : I → ℤ) : mass (rowA D x) = - mass x := by
  unfold rowA
  rw [const_mass,hs.size,show mass (fun i => 2*act D x i) =
    2*mass (act D x) by simp only [mass,mul_sum],act_mass D h]
  push_cast
  ring

theorem rowB_mass (y : I → ℤ) :
    mass (rowB y) = (Fintype.card I - 2 : ℤ) * mass y := by
  simp only [mass,rowB,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  ring

theorem balanced_mass {m : ℕ} (hs : Cycle S m) (h : columns D m)
    {x y : I → ℤ} (hb : balanced D x y) :
    mass x = (Fintype.card I - 2 : ℤ) * mass y := by
  have z : mass (rowA D x) + mass (rowB y) = 0 := by
    rw [mass,mass,← sum_add_distrib]
    simp [show ∀ i, rowA D x i + rowB y i = 0 from hb]
  rw [rowA_mass D S hs h,rowB_mass] at z
  omega

theorem right_mass {m : ℕ} (hs : Cycle S m) (h : columns D m)
    (z : I → ℤ) : mass (right D S z) = mass z := by
  unfold right
  rw [mass,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [← mass,act_mass D h,neigh_mass,hs.size]
  push_cast
  ring

theorem build {m : ℕ} (hs : Cycle S m) (h : columns D m)
    (hr : columns (fun i j => D j i) m) (z : I → ℤ) :
    balanced D (left S z) (right D S z) := by
  intro i
  have hz : act D (left S z) i = ((m:ℤ)+1)*mass z - act D (neighbors S z) i := by
    unfold act left
    simp only [mul_sub,sum_sub_distrib,← sum_mul,show ∑ j, D i j = (m:ℤ)+1 from hr i]
  unfold rowA rowB
  rw [left_mass,hz,right_mass D S hs h,hs.size]
  unfold right
  push_cast
  ring

end CyclicCM
