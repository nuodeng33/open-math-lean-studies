module

public import LogRank.FibreMaximal

/-! Every column is determined by the same short label, the same frozen coordinates and one coordinate of its own. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {g : (Fin q → X) → B → Bool} {S : Finset B}
variable {M : Model g a} {t w : Fin k → Fin q × X}

structure Plan (g : (Fin q → X) → B → Bool) (a : ℕ) where
  frozen : Finset (Fin q)
  size : frozen.card ≤ 6*a
  color : (Fin q → X) → Bits (4*a)
  extra : B → Fin q
  determines : ∀ x y, color x = color y → (∀ i ∈ frozen, x i = y i) →
    ∀ z, x (extra z) = y (extra z) → g x z = g y z

theorem same_tally {x y : Fin q → X} (h : M.color S x = M.color S y)
    {F} (hf : F ∈ M.bank S) : tally x F = tally y F := by
  let L := tally x - tally y
  have hh : M.bank S ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact sub_eq_zero.mpr (congrFun (M.same h) ⟨z,hz⟩)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hh hf))

theorem patch {x y : Fin q → X} {F H : Fin q × X → ℝ}
    (he : tally x F = tally y F)
    (hh : ∀ i, x i ≠ y i → ∀ u, F (i,u) = H (i,u)) : tally x H = tally y H := by
  have hm : tally x H - tally y H = tally x F - tally y F := by
    simp only [tally,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : x i = y i
    · simp [hi]
    rw [hh i hi,hh i hi]
  exact sub_eq_zero.mp (hm.trans (sub_eq_zero.mpr he))

theorem plan [Fintype X] (M : Model g a) (hq : 0 < q) : Nonempty (Plan g a) := by
  obtain ⟨n,hn,⟨S,t,w,h⟩,hm⟩ := best M
  choose e F hf ht using fun z => fitted h hm z hq
  have hs : a+S.card ≤ 4*a := by have := h.size;omega
  have hcard : Fintype.card (Bits M.bits × (S → Bool)) ≤ Fintype.card (Bits (4*a)) := by
    rw [show Fintype.card (Bits (4*a)) = 2^(4*a) by simp [Bits]]
    exact (M.size_bound S).trans (Nat.pow_le_pow_right (by decide) hs)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨⟨axes t ∪ axes w,(axes_budget t w).trans (by omega),u ∘ M.color S,e,?_⟩⟩
  intro x y hx hy z hz
  have hc := u.injective hx
  apply (M.reads x y (congrArg Prod.fst hc) z).mpr
  exact patch (same_tally hc (hf z)) (fun i hi =>
    ht z _ (fun hu => hi (hy i hu)) (fun hj => hi (hj.symm ▸ hz)))

end LogRank.Fibre
