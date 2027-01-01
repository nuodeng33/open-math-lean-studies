import PcWeights

namespace FermatPrice

open Finset

variable {ι : Type*} [Fintype ι]

structure RootTable (v : ι → Fin 5 → ℕ) (n : ι → ℕ) (s : ℕ) : Prop where
  pos : 0 < s
  capacity : ∀ j, packed v n j ≤ s
  mass : ∑ i, n i = s
  active : ∀ i, ∃ j, 0 < v i j
  sep : ∀ z : ι → ℕ, (∀ i, z i ≤ n i) → 0 < ∑ i, z i →
    ∃ j, packed v z j < ∑ i, z i

theorem impossible {a w : Fin 5 → ℕ} {d : ℕ} (pd : 0 < d)
    (total : 114 ∣ ∑ j, a j) (cost : ∑ j, w j = d)
    (ok : ∀ y : Fin 5 → ℕ, (∃ j, 0 < y j) → 114 ∣ dot a y → d ≤ dot w y)
    {v : ι → Fin 5 → ℕ} {n : ι → ℕ} {s : ℕ}
    (root : RootTable v n s) (orth : ∀ i, 114 ∣ dot a (v i)) : False := by
  have sep := root.sep n (fun _ => le_rfl) (root.mass ▸ root.pos)
  rw [root.mass] at sep
  have t := supplement a w v n total ok root.active orth root.mass root.capacity sep
  rw [cost,Nat.succ_mul] at t
  omega

theorem four_excluded {v : ι → Fin 5 → ℕ} {n : ι → ℕ} {s : ℕ}
    (root : RootTable v n s) :
    ¬(∀ i, 114 ∣ dot oneA (v i)) ∧ ¬(∀ i, 114 ∣ dot twoA (v i)) ∧
    ¬(∀ i, 114 ∣ dot threeA (v i)) ∧ ¬(∀ i, 114 ∣ dot fourA (v i)) := by
  obtain ⟨a,b,c,d,_⟩ := totals
  exact ⟨impossible (by decide) (by decide +kernel) a one_price root,
         impossible (by decide) (by decide +kernel) b two_price root,
         impossible (by decide) (by decide +kernel) c three_price root,
         impossible (by decide) (by decide +kernel) d four_price root⟩

theorem key_required {v : ι → Fin 5 → ℕ} {n : ι → ℕ} {s e N : ℕ}
    (root : RootTable v n s) (orth : ∀ i, 114 ∣ dot keyA (v i))
    (e2 : e ≤ 2) (amount : s.factorial = N * e.factorial * ∏ i, (n i).factorial) :
    24 ≤ s ∧ 5*7*11*13*17*23 ∣ N := by
  obtain ⟨_,_,_,_,b,a⟩ := totals
  have main (p : ℕ) (pp : p.Prime) (lo : 2 < p) (hi : p ≤ 24) :
      24 ≤ s ∧ p ∣ N := by
    have t := mandatory keyA keyW v n (d:=1368) (D:=24) (k:=1) (m:=114)
      (by decide) root.pos (by rw [a]; decide) (by rw [b])
      key_price root.active orth root.capacity root.mass root.sep
      pp (by rw [pow_one]; exact hi) (e2.trans_lt lo) amount
    simpa only [pow_one] using t
  obtain ⟨h,d5⟩ := main 5 (by decide) (by decide) (by decide)
  refine ⟨h,?_⟩
  have next (a p : ℕ) (co : Nat.Coprime a p) (pp : p.Prime) (lo : 2 < p) (hi : p ≤ 24)
      (left : a ∣ N) : a*p ∣ N :=
    co.mul_dvd_of_dvd_of_dvd left (main p pp lo hi).2
  repeat' first | exact d5 | refine next _ _ (by decide) (by decide) (by decide) (by decide) ?_

end FermatPrice
