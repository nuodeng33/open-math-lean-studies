module

public import TensorFrontiers.TR10.Cubic.Upper.Cup

/-! The three distinguished coordinates give the coordinate projection,
and the kernel equations ensure that both variations are supported. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type}

structure Triples (tag : α → Option γ) (v : γ → Fin 3 → α) : Prop where
  distinct : ∀ a, Function.Injective (v a)
  fiber : ∀ a i, tag i = some a ↔ i ∈ Set.range (v a)

variable {tag : α → Option γ} {v : γ → Fin 3 → α} {θ duals : α → Vec}

theorem Triples.tagged (h : Triples tag v) (a : γ) (i : Fin 3) :
    tag (v a i) = some a :=
  (h.fiber _ _).mpr ⟨i,rfl⟩

theorem Paired.expand (hd : Paired θ duals tag) (ht : Triples tag v)
    (a : γ) (x : Vec) (r : Fin 3) :
    (∑ i, θ (v a i) r * eval (duals (v a i)) x) = x r := by
  let M := Matrix.of fun i j => θ (v a j) i
  let N := Matrix.of fun i j => duals (v a i) j
  have he : N * M = 1 := by
    ext i j
    rw [Matrix.one_apply,Matrix.mul_apply]
    change eval (duals (v a i)) (θ (v a j)) = _
    rw [hd.dual a _ _ (ht.tagged _ _) (ht.tagged _ _),
      (ht.distinct a).eq_iff, eq_comm (a := j) (b := i)]
    by_cases hij : i = j <;> simp [hij]
  have hh : M *ᵥ N *ᵥ x = x := by
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp he, Matrix.one_mulVec]
  exact congrFun hh r

variable [Fintype α]

theorem Paired.project (hd : Paired θ duals tag) (ht : Triples tag v)
    (a : γ) (l : α) (r : Fin 3) :
    (∑ i, projector θ duals tag a i l * θ i r) = 0 := by
  have he : ∑ i, (if tag i = some a then eval (duals i) (θ l) else 0) * θ i r =
      θ l r := by
    rw [← hd.expand ht a (θ l) r]
    symm
    apply Fintype.sum_of_injective (v a) (ht.distinct a)
    · intro i hi
      simp [ht.fiber a i,hi]
    intro i
    simp [ht.tagged, mul_comm]
  unfold projector
  simp only [sub_mul,Finset.sum_sub_distrib,he]
  simp

def FullKernel (θ : α → Vec) (p : κ → α → ℂ) : Prop :=
  ∀ x, (∀ t, p t ⬝ᵥ x = 0) → ∃ y : Vec, ∀ j, x j = eval y (θ j)

variable {p : κ → α → ℂ}

theorem Paired.preserves (hd : Paired θ duals tag) (ht : Triples tag v)
    (hp : FullKernel θ p) : PreservesSpan p (projector θ duals tag) := by
  intro x hx a l
  obtain ⟨y,hy⟩ := hp x hx
  simp only [hy, eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  simp only [mul_left_comm (projector θ duals tag a _ l) (y r), ← Finset.mul_sum,
    hd.project ht a l r, mul_zero]

/-- A function propagated from a three-coordinate seed is a row combination
of θ. The propagation implication is the elementary face-connectivity check. -/
theorem fullKernel_of_seed (hd : Paired θ duals tag) (ht : Triples tag v)
    (hb : Balanced θ p) (a : γ)
    (hseed : ∀ x, (∀ t, p t ⬝ᵥ x = 0) → (∀ i, x (v a i) = 0) → x = 0) :
    FullKernel θ p := by
  intro x hx
  let y : Vec := fun r => ∑ i, x (v a i) * duals (v a i) r
  have hy (j : α) : eval y (θ j) = ∑ i, x (v a i) * eval (duals (v a i)) (θ j) := by
    simp only [eval, y, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  let z := fun i => x i - eval y (θ i)
  have hz : z = 0 := by
    apply hseed
    · intro t
      change (∑ j, p t j * (x j - eval y (θ j))) = 0
      rw [show (∑ j, p t j * (x j - eval y (θ j))) =
        (p t ⬝ᵥ x) - ∑ j, p t j * eval y (θ j) by
          simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]]
      rw [hx t,hb.eval_zero, sub_zero]
    intro i
    unfold z
    rw [hy, Fintype.sum_eq_single i]
    · simp [hd.dual a _ _ (ht.tagged a i) (ht.tagged a i)]
    intro j hji
    rw [hd.dual a _ _ (ht.tagged a j) (ht.tagged a i), (ht.distinct a).eq_iff]
    simp [Ne.symm hji]
  exact ⟨y, fun i => sub_eq_zero.mp (congrFun hz i)⟩

end TensorFrontiers.TR10.Cubic.Upper
