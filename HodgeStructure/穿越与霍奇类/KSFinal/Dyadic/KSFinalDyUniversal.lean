import KSFinalDyThree

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

variable {m h d : ℕ} {s c : ℤ} {P : ℤ[X]}

variable {J : Type} [Fintype J] [DecidableEq J]
    (W : J→ℤ[X]) (j : J) (hw : W j=1)
include hw

theorem classes (s c : ℤ) (hm : 0<m) (hd : 0<d) (hh : m^d∣h)
    (T U : Tree J d) (ht : legal W (X^h-C (s^h)) s m c T)
    (hu : legal W (X^h-C (s^h)) s m c U) :
    T-U ∈ available W (X^h-C (s^h)) s m d c ↔
      (m:ℤ) ∣ (gather W T none).eval s-(gather W U none).eval s := by
  rw [screen_iff W j hw hm hd (jet s c hm hh) (legal_sub W ht hu),
    map_sub,Pi.sub_apply,eval_sub]

theorem represent (d m : ℕ) (s c : ℤ) (P : ℤ[X]) (z : ℤ) :
    ∃ T : Tree J d, legal W P s m c T ∧ (gather W T none).eval s=z := by
  refine ⟨fun _ => plant j (C z),flat_legal W _,?_⟩
  rw [gather_eval,charge_plant W j hw,eval_C]

theorem separate (s c : ℤ) (hm : 1<m) (hd : 0<d) (hh : m^d∣h) :
    let T : Tree J d := fun _ => plant j 1
    legal W (X^h-C (s^h)) s m c T ∧ T∉available W (X^h-C (s^h)) s m d c := by
  let T : Tree J d := fun _ => plant j 1
  have ht : legal W (X^h-C (s^h)) s m c T := flat_legal W _
  refine ⟨ht,fun h0 => ?_⟩
  have he := (screen_iff W j hw (Nat.zero_lt_of_lt hm) hd
    (jet s c (Nat.zero_lt_of_lt hm) hh) ht).mp h0
  rw [gather_eval,show T none=plant j 1 from rfl,charge_plant W j hw,eval_one,Int.natCast_dvd] at he
  exact (not_le_of_gt hm) (Nat.le_of_dvd Nat.one_pos he)

theorem plus (c : ℤ) (hm : 0<m) (hd : 0<d) (hh : m^d∣h)
    (T : Tree J d) (ht : legal W (X^h-1) 1 m c T) :
    T∈available W (X^h-1) 1 m d c ↔ (m:ℤ) ∣ (gather W T none).eval 1 := by
  have he : hidden m d (taylor (center 1 m c) (X^h-1)) := by
    simpa only [one_pow,C_1] using jet 1 c hm hh
  exact screen_iff W j hw hm hd he ht

theorem minus (c : ℤ) (hm : 0<m) (hd : 0<d) (hh : m^d∣h) (ho : Odd h)
    (T : Tree J d) (ht : X^h+1 ∣ CycleRead.score m c (gather W T)) :
    T∈available W (X^h+1) (-1) m d c ↔ (m:ℤ) ∣ (gather W T none).eval (-1) := by
  have he : hidden m d (taylor (center (-1) m c) (X^h+1)) := by
    simpa only [ho.neg_one_pow,map_neg,C_1,sub_neg_eq_add] using jet (-1) c hm hh
  exact screen_iff W j hw hm hd he ht

end Dyadic
end
end KSFinal
