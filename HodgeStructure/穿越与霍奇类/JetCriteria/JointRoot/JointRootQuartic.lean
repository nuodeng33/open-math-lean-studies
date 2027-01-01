import JointRootExtra

namespace JointRoot

variable {R ι : Type*} [CommRing R] {I : ι → Ideal R}

def Quartic (a b : R) : R := a ^ 4 + b ^ 4

def localValue (a b hInv : ι → R) (i : ι) : R :=
  Quartic (a i) (b i) * hInv i ^ 2

theorem localSolve {a b h t : R} (J : Ideal R) (ht : h*t-1 ∈ J) :
    Quartic a b - Quartic a b * t^2 * h^2 ∈ J := by
  have e : Quartic a b - Quartic a b * t^2 * h^2 =
      (- Quartic a b * (h*t+1)) * (h*t-1) := by ring
  rw [e]
  exact J.mul_mem_left _ ht

theorem overlap {a b h t : R} (J : Ideal R)
    (ht : h*t-1 ∈ J) (hm : Quartic a b - h^2 ∈ J) :
    Quartic a b * t^2 - 1 ∈ J := by
  have e : Quartic a b * t^2 - 1 =
      (Quartic a b - h^2)*t^2 + (h*t+1)*(h*t-1) := by ring
  rw [e]
  exact J.add_mem (J.mul_mem_right _ hm) (J.mul_mem_left _ ht)

theorem common {a b h t : ι → R}
    (ht : ∀ i, h i * t i - 1 ∈ I i)
    (hm : ∀ i j, i ≠ j → Quartic (a i) (b i) - (h i)^2 ∈ I i ⊔ I j) :
    Compatible I (localValue a b t) := by
  intro i j hij
  have hi := overlap (I i ⊔ I j) (Ideal.mem_sup_left (ht i)) (hm i j hij)
  have hj := overlap (I j ⊔ I i) (Ideal.mem_sup_left (ht j)) (hm j i (Ne.symm hij))
  rw [sup_comm] at hj
  rw [← sub_sub_sub_cancel_right (localValue a b t i) (localValue a b t j) 1]
  exact (I i ⊔ I j).sub_mem hi hj

theorem assemble {a b h t : ι → R}
    (ht : ∀ i, h i * t i - 1 ∈ I i) {P : R}
    (hP : Fits I (localValue a b t) P) (i : ι) :
    Quartic (a i) (b i) - P * (h i)^2 ∈ I i := by
  have hl := localSolve (a:=a i) (b:=b i) (I i) (ht i)
  have hq := (I i).mul_mem_right (h i ^ 2) (hP i)
  rw [sub_mul] at hq
  unfold localValue at hq
  have hsum := (I i).add_mem hl hq
  rw [sub_add_sub_cancel] at hsum
  exact hsum

end JointRoot
