import IsoPair
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

namespace VerticalSpin

open Module IsotropicSpin

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

abbrev Endo (K E : Type*) [Field K] [AddCommGroup E] [Module K E] :=
  E →ₗ[K] E

def common (A : ℕ → Endo K E) (n : ℕ) : Submodule K E :=
  ⨅ i : Fin n, (A i).ker

theorem mem {A : ℕ → Endo K E} {n : ℕ} {x : E} :
    x ∈ common A n ↔ ∀ i < n, A i x = 0 := by
  simp only [common,Submodule.mem_iInf,LinearMap.mem_ker,Fin.forall_iff]

theorem first (A : ℕ → Endo K E) : common A 0 = ⊤ := by
  ext x
  simp [mem]

def cut (A : ℕ → Endo K E) (n : ℕ) (B : Endo K E)
    (h : ∀ i < n, Oppose (A i) B) : Endo K (common A n) :=
  B.restrict (by
    intro x hx
    apply mem.mpr
    intro i hi
    have hu := h i hi x
    rw [mem.mp hx i hi,map_zero,add_zero] at hu
    exact hu)

def extend (A : ℕ → Endo K E) (n : ℕ)
    (h : ∀ i < n, Oppose (A i) (A n)) :
    (cut A n (A n) h).ker ≃ₗ[K] common A (n+1) where
  toFun x := ⟨x.val.val,mem.mpr (by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · exact mem.mp x.val.property i hi'
    · exact congrArg Subtype.val (LinearMap.mem_ker.mp x.property))⟩
  invFun x := ⟨⟨x.val,mem.mpr fun i hi => mem.mp x.property i (by omega)⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (mem.mp x.property n (by omega)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure DualFlag (A D : ℕ → Endo K E) (n : ℕ) : Prop where
  sq : ∀ i < n, ∀ x, A i (A i x)=0
  pair : ∀ i < n, DualPair (A i) (D i)
  anti : ∀ j < n, ∀ i < j, Oppose (A i) (A j)
  mix : ∀ j < n, ∀ i < j, Oppose (A i) (D j)

variable [FiniteDimensional K E] {A D : ℕ → Endo K E}

theorem step {i n : ℕ} (h : DualFlag A D n) (hi : i < n) :
    2 * finrank K (common A (i+1)) = finrank K (common A i) := by
  let C := cut A i (A i) (h.anti i hi)
  let F := cut A i (D i) (h.mix i hi)
  have hz : ∀ x, C (C x) = 0 := fun x => Subtype.ext (h.sq i hi x.val)
  have hp : DualPair C F := fun x => Subtype.ext (h.pair i hi x.val)
  rw [← (extend A i (h.anti i hi)).finrank_eq]
  exact half hz hp

theorem dyadic {n : ℕ} (h : DualFlag A D n) :
    ∀ i ≤ n, 2^i * finrank K (common A i) = finrank K E := by
  intro i
  induction i with
  | zero => intro _; rw [VerticalSpin.first]; simp
  | succ i ih =>
    intro hi
    rw [pow_succ,Nat.mul_assoc,step h hi]
    exact ih (by omega)

end VerticalSpin
