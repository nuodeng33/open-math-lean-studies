import SymSixWitness

namespace SymCost
open Finset

theorem copies_binary (a : ℕ) : WithRows Binary (4*a) (10*a) (10*a) := by
  induction a with
  | zero =>
    have hl : Closed ∅ := ⟨by simp,by simp⟩
    exact with_labels (J:=∅) (t:=0) hl rfl (empty_subset _) rfl (by simp)
      (fun _ _ => sign_bin _) (by simp)
  | succ a ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact with_sum ih binary_four

theorem binary_five : WithRows Binary 5 16 13 := by
  have hs : rows_five ⊆ oddLevels := by
    simp only [rows_five,insert_subset_iff,singleton_subset_iff,oddLevels,
      flanks,mem_union,cloud_iff]
    decide
  exact with_labels (t:=0) closed_odd (by rw [odd_size]) hs (by decide)
    (by decide) (fun _ _ => sign_bin _) (by simp)

theorem seven_rows : WithRows Binary 3 10 7 := by
  have hs : rows_three ⊆ cloud 6 3 := by
    simp only [rows_three,insert_subset_iff,singleton_subset_iff,cloud_iff]
    decide
  exact with_labels (t:=0) closed_centre (by rw [cloud_size];decide) hs
    (by decide) (by decide) (fun _ _ => sign_bin _) (by simp)

theorem many_binary (a : ℕ) (ha : 2≤a) :
    RestrictedSharp (4*a+3) (10*a+10) (10*a+7) := by
  obtain ⟨w,hw,hb⟩ := seed_with (with_sum (copies_binary a) seven_rows)
  refine ⟨⟨w,hw,hb,?_⟩,fun hw h => common_three hw.stable (by omega)⟩
  intro L he _ _
  exact ⟨10*L-3,by omega,later_hit _ (by omega)⟩

theorem two_binary (a : ℕ) :
    RestrictedSharp (4*a+2) (10*a+6) (10*a+6) := by
  obtain ⟨α,f,x,hx⟩ := binary_two
  have h : WithRows Binary 2 6 6 := ⟨α,f,x,fun i => (hx i).1⟩
  obtain ⟨w,hw,hb⟩ := seed_with (with_sum (copies_binary a) h)
  exact ⟨⟨w,hw,hb,fun L he => by omega⟩,fun hw _ => common_two hw.stable⟩

theorem five_binary (a : ℕ) :
    RestrictedSharp (4*a+5) (10*a+16) (10*a+13) := by
  obtain ⟨w,hw,hb⟩ := seed_with (with_sum (copies_binary a) binary_five)
  exact ⟨⟨w,hw,hb,fun L he => by omega⟩,
    fun hw he => (repeated_prices a).2.2.2.2 hw.stable he⟩

theorem all_prices (a : ℕ) (ha : 2≤a) :
    RestrictedSharp (4*a) (10*a) (10*a) ∧
    RestrictedSharp (4*a+1) (10*a+6) (10*a+3) ∧
    RestrictedSharp (4*a+2) (10*a+6) (10*a+6) ∧
    RestrictedSharp (4*a+3) (10*a+10) (10*a+7) := by
  refine ⟨⟨sat_restricted a,fun hw _ => common_zero hw.stable⟩,?_,
    two_binary a,many_binary a ha⟩
  rw [show 4*a+1=4*(a-1)+5 by omega,show 10*a+6=10*(a-1)+16 by omega,
    show 10*a+3=10*(a-1)+13 by omega]
  exact five_binary _

theorem initial_prices :
    RestrictedSharp 1 8 5 ∧ RestrictedSharp 2 6 6 ∧ RestrictedSharp 3 14 11 ∧
    RestrictedSharp 4 10 10 ∧ RestrictedSharp 5 16 13 ∧ RestrictedSharp 6 16 16 ∧
    RestrictedSharp 7 20 19 ∧ Sharp 3 10 7 ∧ Sharp 7 20 17 := by
  obtain ⟨h1,h3,h4,h7,h3',h7'⟩ := six_switch
  exact ⟨h1,two_binary 0,h3,h4,five_binary 0,two_binary 1,h7,h3',h7'⟩

end SymCost
