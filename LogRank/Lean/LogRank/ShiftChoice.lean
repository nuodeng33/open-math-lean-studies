module

public import LogRank.ShiftRows

/-! An exact description by the chosen differences and one bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


open Paths ProductGrowth
variable {T : I → Y → Y}

omit [Fintype X] [Fintype Y] in
theorem constant_pair (f : X → Y → Bool) {a b : X} {y₀ : Y} (h : f a y₀ = f b y₀)
    (hs : ∀ y z, (signed f a * signed f b) y = (signed f a * signed f b) z) :
    f a = f b := by
  have h₁ : (signed f a * signed f b) y₀ = 1 := by
    cases hv : f b y₀ <;> simp [signed,h,hv]
  funext y
  have hh := (hs y y₀).trans h₁
  cases hu : f a y <;> cases hv : f b y <;> simp [signed,hu,hv] at hh ⊢ <;> norm_num at hh

/-- A single tuple of maps works for all pairs of rows simultaneously. -/
theorem pick [Nonempty I] (ht : Uniform T) (f : X → Y → Bool)
    (hr : (signed f).rank ^ 2 < 2^k) (y₀ : Y) :
    ∃ s : Fin k → I, ∀ a b, f a y₀ = f b y₀ →
      (∀ j, change (T (s j)) f a = change (T (s j)) f b) → f a = f b := by
  have : Nonempty Y := ⟨y₀⟩
  have hd : dim (rows f * rows f) < 2^k := by
    apply (dim_mul _ _).trans_lt
    rwa [dim_rows,← sq]
  obtain ⟨s,hs⟩ := separate ht hd
  refine ⟨s,?_⟩
  intro a b hab he
  apply constant_pair f hab
  apply hs _ (Submodule.mul_mem_mul (mem_rows f a) (mem_rows f b))
  · rw [← plus_ones f a]
    exact Submodule.mul_mem_mul (mem_rows f a) (mem_rows f a)
  exact fun j => equality_at _ (he j)

def profiles (f : X → Y → Bool) := Fintype.card (Set.range f)

omit [Fintype I] in
theorem encode (T : I → Y → Y) (f : X → Y → Bool) (y₀ : Y) (s : Fin k → I)
    (hs : ∀ a b, f a y₀ = f b y₀ →
      (∀ j, change (T (s j)) f a = change (T (s j)) f b) → f a = f b) :
    profiles f ≤ 2 * ∏ j, profiles (change (T (s j)) f) := by
  let lab (x : Set.range f) (j : Fin k) : Set.range (change (T (s j)) f) :=
    ⟨fun y => xor (x.val y) (x.val (T (s j) y)),by
      obtain ⟨a,ha⟩ := x.property
      exact ⟨a,by rw [← ha]; rfl⟩⟩
  let F (x : Set.range f) := (x.val y₀,lab x)
  have hi : Function.Injective F := by
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ h
    apply Subtype.ext
    apply hs a b (congrArg Prod.fst h)
    intro j
    exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) j)
  simpa only [profiles,Fintype.card_prod,Fintype.card_bool,Fintype.card_pi] using
    Fintype.card_le_of_injective F hi

end LogRank.Translates
