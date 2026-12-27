module

public import RankCompetition.NR01.CapInterior
public import RankCompetition.NR01.CapColors

/-!
The threshold masks for every name can be computed from the incidences of the ten individual labels. The precomputed incidence vector is checked bit for bit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

variable {j d : ℕ} {ns : List ℕ}

theorem limitMarked {g : ℕ → Bool} (h : hit j (marked ns g)) : j < ns.length := by
  induction ns generalizing j with
  | nil => exact (unhit_zero h).elim
  | cons x xs ih =>
    rw [List.length_cons]
    cases j with
    | zero => omega
    | succ j =>
      have he : ((if g x then 1 else 0) : ℕ).testBit (j+1) = false := by
        split
        · exact Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp (by omega))
        simp
      change hit (j+1) ((marked xs g <<< 1) ||| (if g x then 1 else 0)) at h
      rw [hit,Nat.testBit_or,he,Nat.testBit_shiftLeft,decide_eq_true (by omega : 1 ≤ j+1),
        Bool.true_and,Bool.or_false,Nat.add_sub_cancel] at h
      exact Nat.succ_lt_succ (ih h)

theorem histogram {x u : ℕ} (hx : ns[j]? = some x) (hd : painted ns d) :
    (((keys u).map (paint d)).filter fun v => v.testBit j).length =
      (keys (x &&& u)).length := by
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  rw [keys,List.filter_filter,keys]
  apply List.filter_congr
  intro k hk
  have he := beq_iff_eq.mp (List.all_eq_true.mp hd k hk)
  have ht := mark_at hx (fun y => y.testBit k)
  change ((paint d k).testBit j && u.testBit k) = _
  rw [he,Nat.testBit_and]
  exact congrArg (fun v => v && u.testBit k) (Bool.eq_iff_iff.mpr ht)

theorem pigment_eq (hd : painted ns d) (u k : ℕ) :
    pigment ns.length d u k = avoids ns u k := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  let m := (1 <<< ns.length) - 1
  have hm : hit j m ↔ j < ns.length := by
    rw [hit,show m = 2^ns.length - 1 by simp [m,Nat.shiftLeft_eq],Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
  change hit j (minus m (tally m k ((keys u).map (paint d)))) ↔ hit j (avoids ns u k)
  by_cases h : j < ns.length
  · have hx : ns[j]? = some ns[j] := List.getElem?_eq_getElem h
    rw [hit_minus (hm.mpr h),tally_spec (hm.mpr h),histogram hx hd,avoids,
      mark_at hx,decide_eq_true_eq,not_le]
  have he := Bool.eq_false_iff.mpr (mt hm.mp h)
  exact iff_of_false (by simp [hit,minus,Nat.testBit_xor,Nat.testBit_and,he])
    (fun hz => h (limitMarked hz))

end RankCompetition.NR01.Odd.Ten.Verify
