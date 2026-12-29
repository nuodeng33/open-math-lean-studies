module

public import LogRank.FibreUse

/-! A position escaping the endpoint's exclusions can be selected for each target column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {H : B → Fin s → Finset (Fin q)} {T : I → B → B}
  {S : Finset I} {e : Query s q Y → B} {t : B → B}

def useful (H : B → Fin s → Finset (Fin q)) (e : Query s q Y → B) (t : B → B) (y : Y) :=
  ∃ (w : Fin s → Fin q) (j : Fin s), w j ∉ H (t (e (w,y))) j

def forbidden (H : B → Fin s → Finset (Fin q)) (z : B) (w : Fin s → Fin q) :=
  ∀ j, w j ∈ H z j

theorem word_count (hh : ∀ z j, (H z j).card ≤ d) (z : B) :
    (univ.filter (forbidden H z)).card ≤ d^s := by
  let U := univ.filter (forbidden H z)
  let v (w : U) (j : Fin s) : H z j := ⟨w.val j,(mem_filter.mp w.property).2 j⟩
  have hi : Function.Injective v := fun _ _ he => Subtype.ext
    (funext fun j => congrArg Subtype.val (congrFun he j))
  have hp := Fintype.card_le_of_injective v hi
  rw [Fintype.card_coe,Fintype.card_pi] at hp
  refine hp.trans ?_
  simpa only [Fintype.card_coe,prod_const,card_univ,Fintype.card_fin] using
    Finset.prod_le_prod (s := univ) (fun j _ => hh z j)

variable [Fintype I] [Fintype B]

theorem majority (hq : 2*d ≤ q) (hp : 0 < d) (hh : ∀ z j, (H z j).card ≤ d)
    (ht : Common T) (hd : 2*Fintype.card I ≤ 2^s * S.card)
    (e : Query s q Y → B) (y : Y) :
    S.card ≤ 2*(S.filter fun i => useful H e (T i) y).card := by
  let V := S.filter fun i => ¬ useful H e (T i) y
  let v := e ((fun _ => ⟨0,by omega⟩),y)
  have he : 2^s * V.card ≤ Fintype.card I := by
    apply exceptional_bound ht hq hp (fun w => e (w,y)) _ (word_count hh) v
    intro i hi w j
    exact of_not_not fun hn => (mem_filter.mp hi).2 ⟨w,j,hn⟩
  have hu : 2*V.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ he).trans hd
  have : (S.filter fun i => useful H e (T i) y).card + V.card = S.card :=
    card_filter_add_card_filter_not _
  omega

theorem directions (hs : S.Nonempty) (hq : 2*d ≤ q) (hp : 0 < d)
    (hh : ∀ z j, (H z j).card ≤ d) (ht : Common T)
    (hd : 2*Fintype.card I ≤ 2^s * S.card)
    (e : Query s q Y → B) (b : Z → Y) :
    Extracts (fun U => ∃ i ∈ S, ∀ z ∈ U, useful H e (T i) (b z)) 2 := by
  intro A
  obtain ⟨i,hi,h⟩ := many hs (fun i z => useful H e (T i) (b z))
    (fun z => majority hq hp hh ht hd e _) A
  exact ⟨_,filter_subset _ _,h,i,hi,fun _ hz => (mem_filter.mp hz).2⟩

end LogRank.Fibre
