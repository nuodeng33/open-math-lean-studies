module

public import Pools.Admission

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J A : Type} [DecidableEq J] {x : A → ℕ} {top : Bool}
  {S : Finset J} {q : J → Bool → A} {a : Bool → A} {j : J} {next : ℕ → Prop} {m : ℕ}

def tally (x : A → ℕ) (q : J → Bool → A) := fun i => newSum x (q i)

def sums (x : A → ℕ) (q : J → Bool → A) (S : Finset J) := S.image (tally x q)

def parents (x : A → ℕ) (q : J → Bool → A) (S : Finset J) :=
  (S ×ˢ univ).image (x ∘ Function.uncurry q)

def Distinct (top : Bool) (x : A → ℕ) (q : J → Bool → A) (S : Finset J) :=
  Set.InjOn (tally x q) (S : Set J) ∧
    (top = true → Set.InjOn (x ∘ Function.uncurry q) (↑(S ×ˢ (univ : Finset Bool)) : Set (J × Bool)))

omit [DecidableEq J] in
lemma parents_card (x : A → ℕ) (q : J → Bool → A) (le : S.card ≤ m) :
    (parents x q S).card ≤ 2*m := by
  apply card_image_le.trans
  rw [Finset.card_product,card_univ,Fintype.card_bool]
  omega

omit [DecidableEq J] in
lemma Accepted.index (h : Accepted top x (sums x q S) (parents x q S) next a)
    (ht : top = true) : Function.Injective (x ∘ a) := by
  intro i k he
  cases i <;> cases k
  · rfl
  · exact (h.distinct ht he).elim
  · exact (h.distinct ht he.symm).elim
  rfl

lemma updated {k : J} (hj : j ∉ S) (hk : k ∈ S) :
    Function.update q j a k = q k :=
  Function.update_of_ne (by intro h;exact hj (h ▸ hk)) _ _

theorem Distinct.grow (old : Distinct top x q S) (hj : j ∉ S)
    (h : Accepted top x (sums x q S) (parents x q S) next a) :
    Distinct top x (Function.update q j a) (insert j S) := by
  constructor
  · intro i hi k hk he
    rcases mem_insert.mp hi with rfl|pi <;> rcases mem_insert.mp hk with rfl|pk
    · rfl
    · simp only [tally,Function.update_self,updated hj pk] at he
      exact (h.new (mem_image.mpr ⟨k,pk,he.symm⟩)).elim
    · simp only [tally,Function.update_self,updated hj pi] at he
      exact (h.new (mem_image.mpr ⟨i,pi,he⟩)).elim
    simp only [tally,updated hj pi,updated hj pk] at he
    exact old.1 pi pk he
  intro ht
  rintro ⟨i,s⟩ hi ⟨k,u⟩ hk he
  have hi' : i ∈ insert j S := (Finset.mem_product.mp hi).1
  have hk' : k ∈ insert j S := (Finset.mem_product.mp hk).1
  rcases mem_insert.mp hi' with rfl|pi <;> rcases mem_insert.mp hk' with rfl|pk
  · simp only [Function.comp_apply,Function.uncurry,Function.update_self] at he
    exact Prod.ext rfl (h.index ht he)
  · simp only [Function.comp_apply,Function.uncurry,Function.update_self,updated hj pk] at he
    exact (h.unused ht s (mem_image.mpr
      ⟨(k,u),Finset.mem_product.mpr ⟨pk,mem_univ _⟩,he.symm⟩)).elim
  · simp only [Function.comp_apply,Function.uncurry,Function.update_self,updated hj pi] at he
    exact (h.unused ht u (mem_image.mpr
      ⟨(i,s),Finset.mem_product.mpr ⟨pi,mem_univ _⟩,he⟩)).elim
  simp only [Function.comp_apply,Function.uncurry,updated hj pi,updated hj pk] at he
  exact old.2 ht (Finset.mem_product.mpr ⟨pi,mem_univ _⟩)
    (Finset.mem_product.mpr ⟨pk,mem_univ _⟩) he

omit [DecidableEq J] in
lemma Distinct.all [Fintype J] (h : Distinct top x q univ) :
    Function.Injective (tally x q) ∧ Allowed top (Function.uncurry q) := by
  constructor
  · exact fun _ _ he => h.1 (mem_univ _) (mem_univ _) he
  intro ht i k hq
  exact h.2 ht (Finset.mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
    (Finset.mem_product.mpr ⟨mem_univ _,mem_univ _⟩) (congrArg x hq)

end
end MultiplicationBudget.Pools
