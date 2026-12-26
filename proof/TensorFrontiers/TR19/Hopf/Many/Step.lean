module

public import TensorFrontiers.TR19.Hopf.Many.Cells

/-! A sign cochain is closed in all degrees. Vanishing and reflection therefore require no dimension bookkeeping. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf.Many

open Borsuk Function

variable {k : ℕ} {n : Fin k → ℕ}

structure Label (n : Fin k → ℕ) where
  rule : Rule k
  test : Inputs n → Bit

def full (C : Box n) : Prop := ∀ i, C i ≠ []
def clean (C : Box n) : Prop := ∀ i, ∀ x ∈ C i, x ≠ 0
def firsts (C : Box n) : Inputs n := fun i => (C i).headD 0
def factor (m : Label n) : Co n := fun C => m.test (firsts C)

def start : Co n := fun C => if ∀ i, (C i).length = 1 then 1 else 0

theorem start_closed : diff (start : Co n) = 0 := by
  funext C
  rw [diff,faces_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [edge_apply]
  by_cases h : (C i).length = 2
  · obtain ⟨x,y,he⟩ : ∃ x y, C i = [x,y] := by
      generalize C i = l at *
      cases l with
      | nil => contradiction
      | cons x l =>
        obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (by simpa using h : l.length = 1)
        exact ⟨_,_,rfl⟩
    rw [he,cob_cons,cob_cons,cob_nil,add_zero]
    have hz : start (update C i [x]) = start (update C i [y]) := by
      have aux : (fun j => (update C i [x] j).length) =
          (fun j => (update C i [y] j).length) := by
        funext j
        by_cases hij : j = i
        · subst j; simp
        simp [update_of_ne hij]
      exact congrArg (fun z : Exps k => if ∀ j, z j = 1 then (1:Bit) else 0) aux
    change start (update C i [y]) + start (update C i [x]) = 0
    rw [hz,twice]
  apply cob_faces
  intro l _ hl
  apply ite_eq_right
  intro ht
  have hn := ht i
  rw [update_self] at hn
  omega

def prod : List (Label n) → Co n
  | [] => start
  | m :: ms => diff (factor m * prod ms)

variable {C D : Box n} {m : Label n} {ms : List (Label n)}

theorem prod_closed (ms : List (Label n)) : diff (prod ms) = 0 := by
  cases ms with
  | nil => exact start_closed
  | cons m ms => exact square_zero _ _

theorem Sub.full (h : Sub D C) (hD : full D) : full C := by
  intro i hi
  have hp := h i
  rw [hi] at hp
  exact hD i (List.sublist_nil.mp hp)

theorem prod_empty (ms : List (Label n)) (he : ¬ full C) : prod ms C = 0 := by
  induction ms generalizing C with
  | nil =>
    change start C = 0
    apply ite_eq_right
    intro ht
    apply he
    intro i hi
    simpa [hi] using ht i
  | cons m ms ih =>
    apply diff_zero
    intro D hd
    rw [Pi.mul_apply,ih (mt hd.full he),mul_zero]

def fixed (m : Label n) (C : Box n) (b : Bit) :=
  ∀ x : Inputs n, (∀ i, x i ∈ C i) → m.test x = b

theorem prod_zero {b : Bit} (h : fixed m C b) (hm : m ∈ ms) : prod ms C = 0 := by
  induction ms generalizing C with
  | nil => simp at hm
  | cons t ms ih =>
    rw [prod]
    rcases List.mem_cons.mp hm with rfl|ht
    · rw [diff_congr (g := fun D => b * prod ms D) ?_,diff_mul,prod_closed]
      · exact mul_zero b
      intro D hd
      rw [Pi.mul_apply]
      by_cases hp : full D
      · rw [show factor m D = b from h _ (fun i => (hd i).subset
          (by unfold firsts; cases he : D i with
              | nil => exact (hp i he).elim
              | cons x xs => exact List.mem_cons_self))]
      rw [prod_empty ms hp,mul_zero,mul_zero]
    apply diff_zero
    intro D hd
    rw [Pi.mul_apply,ih (fun x hx => h x (fun i => (hd i).subset (hx i))) ht,mul_zero]

def Law (i : Fin k) (m : Label n) : Prop :=
  ∀ x : Inputs n, (∀ j, x j ≠ 0) → m.test x + m.test (flip i x) = bit (m.rule i)

theorem move_firsts (i : Fin k) (C : Box n) : firsts (move i C) = flip i (firsts C) := by
  funext j
  by_cases he : j = i
  · subst j
    simp only [firsts,move,update_self,flip,↓reduceIte]
    cases C i <;> simp
  simp [firsts,move,flip,he]

theorem reflected_term {i : Fin k} (h : clean C) (hm : Law i m)
    (he : prod ms (move i C) = prod ms C) :
    (factor m * prod ms) C + (factor m * prod ms) (move i C) = bit (m.rule i) * prod ms C := by
  simp only [Pi.mul_apply,he,← add_mul]
  by_cases hp : full C
  · unfold factor
    rw [move_firsts,hm]
    intro j
    apply h j
    unfold firsts
    cases he' : C j with
    | nil => exact (hp j he').elim
    | cons x xs => exact List.mem_cons_self
  rw [prod_empty ms hp,mul_zero,mul_zero]

theorem reflected {i : Fin k} (ha : ∀ m ∈ ms, Law i m) (h : clean C) :
    prod ms (move i C) = prod ms C := by
  induction ms generalizing C with
  | nil =>
    have he : ∀ j, (move i C j).length = (C j).length := by
      intro j
      by_cases hij : j = i
      · subst j; simp [move]
      simp [move,update_of_ne hij]
    simp [prod,start,he]
  | cons m ms ih =>
    have he : diff ((factor m * prod ms) + pullback i (factor m * prod ms)) C =
        diff (fun D => bit (m.rule i) * prod ms D) C := by
      apply diff_congr
      intro D hd
      have hD : clean D := fun j x hx => h j x ((hd j).subset hx)
      exact reflected_term hD (ha m List.mem_cons_self)
        (ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)) hD)
    rw [map_add,← pull_diff,Pi.add_apply,diff_mul,prod_closed] at he
    simp only [Pi.zero_apply,mul_zero] at he
    change diff (factor m * prod ms) C + diff (factor m * prod ms) (move i C) = 0 at he
    rw [prod]
    grind

end TensorFrontiers.TR19.Hopf.Many
