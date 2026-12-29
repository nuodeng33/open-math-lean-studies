module

public import LogRank.AxisCounting

/-! At each input column the measure of shifts missing every choice is at most two to the negative word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}
variable {x₀ : X} {R : Matrix (Input s q X) B ℝ}
variable [Fintype B]

def missesAll (x₀ : X) (a : ℕ) (g : Input s q X → B → Bool) (R : Matrix (Input s q X) B ℝ)
    (z : B) (w : Fin s → Fin q) := ∀ j, w j ∈ marked x₀ g a R z j

theorem Split.failed (h : Split g x₀ a R) (z : B) :
    (univ.filter (missesAll x₀ a g R z)).card ≤ (fan a)^s := by
  let S := univ.filter (missesAll x₀ a g R z)
  let v (w : S) (j : Fin s) : marked x₀ g a R z j :=
    ⟨w.val j,(mem_filter.mp w.property).2 j⟩
  have hv : Function.Injective v := by
    intro w w' he
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  have hh := Fintype.card_le_of_injective v hv
  rw [Fintype.card_coe,Fintype.card_pi] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∏ _j : Fin s, fan a := by
      apply Finset.prod_le_prod
      intro j _
      rw [Fintype.card_coe]
      exact h.card _ _
    _ = _ := by simp

def hit (x₀ : X) (a : ℕ) (g : Input s q X → B → Bool) (R : Matrix (Input s q X) B ℝ)
    (e : Query s q Y → B) (t : B → B) (y : Y) :=
  ∃ w : Fin s → Fin q, ∃ j : Fin s, w j ∉ marked x₀ g a R (t (e (w,y))) j

variable [Fintype I] {T : I → B → B}

theorem Split.loss (h : Split g x₀ a R) (hq : 2*fan a ≤ q)
    (ht : Common T) (e : Query s q Y → B) (y : Y) :
    2^s * (univ.filter (fun i => ¬ hit x₀ a g R e (T i) y)).card ≤ Fintype.card I := by
  have hp : 0 < fan a := by unfold fan; positivity
  let v := e ((fun _ => ⟨0,by omega⟩),y)
  apply exceptional_bound ht hq hp (fun w => e (w,y)) _ h.failed v
  intro i hi w j
  exact of_not_not fun hn => (mem_filter.mp hi).2 ⟨w,j,hn⟩

theorem Split.uniform [Fintype Y] (h : Split g x₀ a R) (hq : 2*fan a ≤ q)
    (ht : Common T) (e : Query s q Y → B) :
    ∃ E : Finset I, 2^s * E.card ≤ Fintype.card Y * Fintype.card I ∧
      ∀ i ∉ E, ∀ y, hit x₀ a g R e (T i) y := by
  let U y := univ.filter fun i => ¬ hit x₀ a g R e (T i) y
  refine ⟨univ.biUnion U,?_,fun i hi y => ?_⟩
  · apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    exact (sum_le_sum (fun y _ => h.loss hq ht e y)).trans_eq
      (by rw [sum_const,smul_eq_mul,card_univ])
  exact of_not_not (fun hn => hi (mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,hn⟩⟩))

end LogRank.Axis
