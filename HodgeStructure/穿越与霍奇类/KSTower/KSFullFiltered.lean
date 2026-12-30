import KSFullBlocks

namespace KSTower
open Finset

variable {ι R : Type*} [Ring R]

def order (ℓ : ι → ℕ) (k : ℕ) (A : Matrix ι ι R) : Prop :=
  ∀ i j, ℓ i < ℓ j + k → A i j = 0

def weight (ℓ : ι → ℕ) (k : ℕ) (A : Matrix ι ι R) : Prop :=
  ∀ i j, ℓ i ≠ ℓ j + k → A i j = 0

def layer (ℓ : ι → ℕ) (k : ℕ) (A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => if ℓ i = ℓ j + k then A i j else 0

variable {ℓ : ι → ℕ} {k p q : ℕ} {A B : Matrix ι ι R}

theorem pureLayer (ℓ : ι → ℕ) (k : ℕ) (A : Matrix ι ι R) :
    weight ℓ k (layer ℓ k A) := fun _ _ h => ite_eq_right h

theorem layer_exact (h : weight ℓ k A) : layer ℓ k A = A := by
  ext i j
  by_cases b : ℓ i = ℓ j + k
  · exact ite_eq_left b
  · simp [layer,b,h _ _ b]

theorem layer_mem (U : AddSubgroup R) (h : A ∈ block ι U) (ℓ : ι → ℕ) (k : ℕ) :
    layer ℓ k A ∈ block ι U := by
  intro i j
  simp only [layer, Matrix.of_apply]
  split
  · exact h i j
  · exact U.zero_mem

theorem map_layer (d : R →+ R) (ℓ : ι → ℕ) (k : ℕ) (A : Matrix ι ι R) :
    d.mapMatrix (layer ℓ k A) = layer ℓ k (d.mapMatrix A) := by
  ext i j
  simp only [atMap,layer,Matrix.of_apply]
  split <;> simp

theorem weight.ord (h : weight ℓ k A) : order ℓ k A := fun i j n => h i j (ne_of_lt n)

theorem weight.mapBy (h : weight ℓ k A) (d : R →+ R) :
    weight ℓ k (d.mapMatrix A) := by
  intro i j e
  rw [atMap,h _ _ e,map_zero]

theorem weight.add (h : weight ℓ k A) (g : weight ℓ k B) : weight ℓ k (A+B) := by
  intro i j e
  rw [Matrix.add_apply,h _ _ e,g _ _ e,add_zero]

theorem order.mono (h : order ℓ p A) (b : q ≤ p) : order ℓ q A :=
  fun i j n => h i j (by omega)

theorem order.add (h : order ℓ k A) (g : order ℓ k B) : order ℓ k (A+B) := by
  intro i j e
  rw [Matrix.add_apply,h _ _ e,g _ _ e,add_zero]

theorem order.sub (h : order ℓ k A) (g : order ℓ k B) : order ℓ k (A-B) := by
  intro i j e
  rw [Matrix.sub_apply,h _ _ e,g _ _ e,sub_zero]

theorem order.mapBy (h : order ℓ k A) (d : R →+ R) : order ℓ k (d.mapMatrix A) := by
  intro i j e
  rw [atMap,h _ _ e,map_zero]

theorem order.mul [Fintype ι] (h : order ℓ p A) (g : order ℓ q B) :
    order ℓ (p+q) (A*B) := by
  intro i j e
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  by_cases b : ℓ i < ℓ m + p
  · rw [h _ _ b,zero_mul]
  · rw [g m j (by omega),mul_zero]

theorem order.lower (h : order ℓ p A) (b : ℕ) (hb : ∀ i, ℓ i ≤ b) (e : b < p) :
    A = 0 := by
  ext i j
  exact h i j (by have := hb i; omega)

end KSTower
