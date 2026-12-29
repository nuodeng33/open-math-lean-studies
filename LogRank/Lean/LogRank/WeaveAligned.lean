module

public import LogRank.WeavePattern

/-! Add signed factorizations in orthogonal direct sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable {F G : U → U → ℝ} {α β : ℝ}

/-- Scale the two budgets separately. A row uses m other row letters in
its mask, while a column uses n other column letters. -/
def Aligned (F : U → U → ℝ) (m n : ℕ) (e : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u v : U → I → ℝ),
    (∀ p, (m+1:ℝ)*(u p ⬝ᵥ u p) ≤ e) ∧
    (∀ q, (n+1:ℝ)*(v q ⬝ᵥ v q) ≤ e) ∧
    ∀ p q, u p ⬝ᵥ v q = F p q

theorem Aligned.mono (h : Aligned F m n α) (he : α ≤ β) : Aligned F m n β := by
  obtain ⟨I,_,u,v,hu,hv,hd⟩ := h
  exact ⟨I,inferInstance,u,v,fun p => (hu p).trans he,fun p => (hv p).trans he,hd⟩

theorem Aligned.zero (m n : ℕ) : Aligned (0 : U → U → ℝ) m n 0 := by
  exact ⟨Unit,inferInstance,0,0,by simp,by simp,by simp⟩

theorem Aligned.neg (h : Aligned F m n α) : Aligned (-F) m n α := by
  obtain ⟨I,_,u,v,hu,hv,hd⟩ := h
  exact ⟨I,inferInstance,u,-v,hu,by simpa [neg_dotProduct,dotProduct_neg] using hv,
    fun p q => by simp [hd,dotProduct_neg]⟩

theorem Aligned.add (hf : Aligned F m n α) (hg : Aligned G m n β) :
    Aligned (F+G) m n (α+β) := by
  obtain ⟨I,_,u,v,hu,hv,hd⟩ := hf
  obtain ⟨J,_,w,z,hw,hz,he⟩ := hg
  refine ⟨I ⊕ J,inferInstance,fun p => Sum.elim (u p) (w p),
    fun q => Sum.elim (v q) (z q),?_,?_,?_⟩
  · intro p
    simpa only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add] using
      add_le_add (hu p) (hw p)
  · intro q
    simpa only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add] using
      add_le_add (hv q) (hz q)
  intro p q
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
  exact congrArg₂ (· + ·) (hd p q) (he p q)

theorem Aligned.sum {D : Type} (A : Finset D) (f : D → U → U → ℝ)
    (e : D → ℝ) (h : ∀ j ∈ A, Aligned (f j) m n (e j)) :
    Aligned (∑ j ∈ A, f j) m n (∑ j ∈ A, e j) := by
  induction A using Finset.induction with
  | empty => simpa using (Aligned.zero (U := U) m n)
  | @insert x A hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end LogRank.Weave
