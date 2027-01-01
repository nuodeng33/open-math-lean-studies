import QuadricSplitLift

noncomputable section

open TensorProduct

namespace QuadricSplit

variable {k A B C D V W Z : Type*} [Field k]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module k A] [Module k B] [Module k C] [Module k D]
  [Module k V] [Module k W] [Module k Z]

/-- The two boundaries adjacent to an even base degree in the total
complex. The auxiliary primitives have odd degree. -/
structure Segment (E A : Type*) [AddCommGroup E] [AddCommGroup A]
    (k : Type*) [Field k] [Module k E] [Module k A] where
  d : E →ₗ[k] E
  δ : A →ₗ[k] A
  square : ∀ x, d (d x) = 0
  zero : ∀ y, δ (δ y) = 0
  sign : E →ₗ[k] E
  anti : ∀ x, sign (d x) = - d (sign x)
  lower : Submodule k E
  upper : Submodule k E
  lo : ∀ x ∈ lower, d x ∈ lower
  hi : ∀ x ∈ upper, d x ∈ upper
  auxLow : Submodule k A
  auxHigh : Submodule k A
  terms : Submodule k (E ⊗[k] A)
  one : ∀ x ∈ lower, ∀ y ∈ auxHigh, x ⊗ₜ[k] y ∈ terms
  two : ∀ x ∈ upper, ∀ y ∈ auxLow, x ⊗ₜ[k] y ∈ terms

variable (S : Segment V A k)

def total : V ⊗[k] A →ₗ[k] V ⊗[k] A :=
  TensorProduct.map S.d LinearMap.id + TensorProduct.map S.sign S.δ

theorem total_tmul (x : V) (t : A) :
    total S (x ⊗ₜ[k] t) = S.d x ⊗ₜ[k] t + S.sign x ⊗ₜ[k] S.δ t := by
  simp [total]

theorem total_square (a : V ⊗[k] A) : total S (total S a) = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul x t =>
    rw [total_tmul,map_add,total_tmul,total_tmul,S.square,S.zero,S.anti,
      neg_tmul,tmul_zero,zero_tmul,zero_add,add_zero,neg_add_cancel]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

def cycle (x : V) (t : A) : V ⊗[k] A :=
  x ⊗ₜ[k] S.δ t + S.d x ⊗ₜ[k] t

theorem cycle_terms {x : V} {t : A} (hx : x ∈ S.lower) (h : S.d x ∈ S.upper)
    (ht : t ∈ S.auxLow) (hu : S.δ t ∈ S.auxHigh) :
    cycle S x t ∈ S.terms :=
  S.terms.add_mem (S.one x hx _ hu) (S.two _ h t ht)

theorem cycle_origin {x : V} (he : S.sign x = x) (t : A) :
    total S (x ⊗ₜ[k] t) = cycle S x t := by
  rw [total_tmul,he,add_comm,cycle]

theorem cycle_closed {x : V} (he : S.sign x = x) (t : A) :
    total S (cycle S x t) = 0 := by
  rw [← cycle_origin S he t,total_square]

theorem exact_origin {x a y : V} {t : A} (ha : a ∈ S.lower) (hy : y ∈ S.upper)
    (he : x = S.d a + y) (hpar : S.sign y = y)
    (ht : t ∈ S.auxLow) (hu : S.δ t ∈ S.auxHigh) :
    ∃ u ∈ S.terms, total S u = cycle S x t := by
  refine ⟨y ⊗ₜ[k] t + a ⊗ₜ[k] S.δ t,S.terms.add_mem (S.two _ hy _ ht) (S.one _ ha _ hu),?_⟩
  rw [he,map_add,total_tmul,total_tmul,hpar,S.zero,tmul_zero,add_zero,cycle,
    map_add,S.square,zero_add,add_tmul]
  abel

end QuadricSplit
