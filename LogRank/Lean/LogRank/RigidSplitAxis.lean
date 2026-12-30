module

public import LogRank.RigidSplitSupport
public import LogRank.PeriodHeight

/-! A nonzero sign column with fewer than two coefficients is
a basis column or its complement. All other columns share one small span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Split

open Finset Matrix Module LogRankConjecture
open scoped Classical

variable {X Y : Type} {f : X → Y → Bool} {s : ℕ}

def decode (f : X → Y → Bool) (c : Fin s → Y) (j : Fin s × Bool) (x : X) :=
  if j.2 then !(f x (c j.1)) else f x (c j.1)

private theorem one_slot [Nonempty X] (f : X → Y → Bool) (c : Fin s → Y)
    (y : Y) {a : Fin s → ℝ}
    (ha : synthesis ((Paths.signed f).col ∘ c) *ᵥ a = (Paths.signed f).col y)
    (h : (supp a).card < 2) :
    ∃ j : Fin s × Bool, decode f c j = Function.swap f y := by
  rw [synth_sum] at ha
  simp only [Function.comp_apply] at ha
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hz
    simp only [hz,zero_smul,sum_const_zero] at ha
    have hh := congrFun ha x
    simp [Paths.signed] at hh
    split at hh <;> norm_num at hh
  have hm : a i • (Paths.signed f).col (c i) = (Paths.signed f).col y := by
    rw [← ha,sum_eq_single i]
    · intro j _ hji
      have hz : a j = 0 := by
        by_contra hn
        exact hji ((Finset.card_le_one_iff.mp (show (supp a).card ≤ 1 by omega))
          (mem_supp.mpr hn) (mem_supp.mpr hi))
      rw [hz,zero_smul]
    simp
  have hsq := congrArg (fun v : X → ℝ => (v x)^2) hm
  change (a i * Paths.signed f x (c i))^2 = (Paths.signed f x y)^2 at hsq
  rw [mul_pow,Angle.sign_square,Angle.sign_square,mul_one] at hsq
  rcases sq_eq_one_iff.mp hsq with hv|hv
  · refine ⟨(i,false),?_⟩
    rw [hv,one_smul] at hm
    funext u
    have ht : Paths.signed f u (c i) = Paths.signed f u y := congrFun hm u
    change f u (c i) = f u y
    cases hy : f u y <;> cases hz : f u (c i) <;> norm_num [Paths.signed,hy,hz] at ht <;> rfl
  refine ⟨(i,true),?_⟩
  rw [hv,neg_one_smul] at hm
  funext u
  have ht : -Paths.signed f u (c i) = Paths.signed f u y := congrFun hm u
  change (!f u (c i)) = f u y
  cases hy : f u y <;> cases hz : f u (c i) <;> norm_num [Paths.signed,hy,hz] at ht <;> rfl

private theorem range_count {A B C : Type} {f : A → C} {g : B → C}
    [Fintype B] [Fintype (Set.range f)] (h : Set.range f ⊆ Set.range g) :
    Fintype.card (Set.range f) ≤ Fintype.card B := by
  have ht := Fintype.card_le_of_injective (Set.inclusion h) (Set.inclusion_injective h)
  exact ht.trans (Fintype.card_range_le _)

variable [Fintype X] [Fintype Y] [Nonempty X]

theorem split_columns (f : X → Y → Bool) :
    ∃ P : Y → Prop, (Paths.signed (block f P)).rank ≤ 2 * deficiency f ∧
      (commMatrix (block f P)).rank ≤ 2 * deficiency f + 1 ∧
      Fintype.card (Set.range (Function.swap (block f (fun y => ¬ P y)))) ≤
        2 * (Paths.signed f).rank := by
  obtain ⟨c,hi,hc⟩ := code_columns (Paths.signed f)
  obtain ⟨b,hb⟩ := basis_coordinates f c hc
  let P (y : Y) := 2 ≤ (supp (b y)).card
  let _ : DecidablePred P := fun _ => Classical.propDecidable _
  have hr : (Paths.signed (block f P)).rank ≤ 2 * deficiency f := by
    have hh := active_rank f c hi hc hb 2
    rw [Nat.mul_comm 2]
    rw [show (2:ℕ) - 1 = 1 from rfl,Nat.mul_one] at hh
    exact hh
  refine ⟨P,hr,(Periods.unsigned_rank _).trans (Nat.succ_le_succ hr),?_⟩
  have hs : Set.range (Function.swap (block f (fun y => ¬ P y))) ⊆ Set.range (decode f c) := by
    rintro _ ⟨y,rfl⟩
    exact one_slot f c y.val (hb y.val) (lt_of_not_ge y.property)
  refine le_trans (range_count hs) ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]

end LogRank.Layers.Split
