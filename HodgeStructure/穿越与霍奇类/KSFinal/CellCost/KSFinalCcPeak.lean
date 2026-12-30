import KSFinalCcBoundary

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem storage (S : Word) (e j : ℕ) (hj : j<2^e) :
    2*|measure e j S|≤reserve e S := by
  have hh := (growth S e j hj).2
  have hs := start_each S e j hj
  induction e generalizing j with
  | zero =>
    rw [prior,abs_zero] at hh
    rw [reserve, show 0+1=1 by rfl,Finset.sum_range_one]
    linarith
  | succ e ih =>
    have hm := Nat.mod_lt j (show 0<2^e by positivity)
    have hp := ih _ hm (growth S e _ hm).2 (start_each S e _ hm)
    rw [prior] at hh
    rw [reserve,Finset.sum_range_succ]
    unfold reserve at hp
    linarith

theorem reserve_mono (S : Word) {e : ℕ} (he : e≤a) : reserve e S≤reserve a S :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ he)) (fun i _ _ => start_nonneg S i)

theorem peak {S : Word} (hl : ∀ x∈S, live a x) (h : Makes a S) (k : Key a) :
    cost a S + 2*|flux k S|≤S.card := by
  have hs := (storage S _ _ k.2.isLt).trans (reserve_mono S k.1.isLt.le)
  have ht := telescope a S
  rw [last_width h,add_zero] at ht
  rw [flux_eq]
  exact (add_le_add (le_refl _) hs).trans (ht.ge.trans (due_le hl))

theorem cost_sum (a : ℕ) (S : Word) :
    cost a S=∑ k : Key a, |flux k S| := by
  rw [Fintype.sum_sigma]
  rw [cost,← Fin.sum_univ_eq_sum_range (width S) a]
  apply Finset.sum_congr rfl
  intro e _
  exact (Fin.sum_univ_eq_sum_range (fun j => |measure e.val j S|) _).symm

theorem cost_profile (a : ℕ) (S : Word) :
    cost a S=(∑ k, profile a S k:ℕ) := by
  rw [cost_sum]
  simp [profile]

theorem cost_nonneg (a : ℕ) (S : Word) : 0≤cost a S := by
  rw [cost_profile]
  positivity

end CellCost
end
end KSFinal
