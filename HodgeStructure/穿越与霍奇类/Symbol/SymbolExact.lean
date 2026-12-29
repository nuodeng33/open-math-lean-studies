import SymbolRanks

noncomputable section
open Polynomial
namespace PeriodSymbols
variable {K : Type*} [Field K] {A B : K} {m : ℕ}
open Module Finset
attribute [local instance] finiteS
variable {W : K[X]} {R : ℕ → Submodule K K[X]}

theorem complete (sys : System A B W m R) (h : Smooth A B) (hm : 3 ≤ m)
    (hW : Third A B m W) (hq : spans R m) {j : ℕ} (hj : j ≤ m-2) :
    R (m+j) = idealRow A B W m j := by
  let : FiniteDimensional K (R (m+j)) := Submodule.finiteDimensional_of_le (sys.inside _)
  symm
  apply Submodule.eq_of_le_of_finrank_le (included sys j)
  have ht : finrank K (R (m+j)) ≤ m+j+1 := by
    rw [← dim_small K (m+j)]
    exact Submodule.finrank_mono (sys.inside _)
  have hw := formula sys h (by omega) hW hq (m+j)
  unfold gain profile at hw
  unfold idealRow
  rw [dim_comb h (by omega) hW hj]
  split at hw <;> omega

theorem early (sys : System A B W m R) (h : Smooth A B) (hm : 3 ≤ m)
    (hW : Third A B m W) (hq : spans R m) {n : ℕ} (hn : n < m) : R n = ⊥ := by
  let : FiniteDimensional K (R n) := Submodule.finiteDimensional_of_le (sys.inside _)
  have hw := formula sys h (by omega) hW hq n
  rw [profile,ite_eq_left hn,gain] at hw
  symm
  exact Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)

theorem exact_joint (sys : System A B W m R) (h : Smooth A B) (hm : 3 ≤ m)
    (hW : Third A B m W) (hq : spans R m) :
    loss B W ∈ small K (m-1) ∧ loss B W ∉ R (m-1) ∧
    ∀ z : K[X], z ∈ R m ∧ X*z ∈ R m ↔ ∃ c : K, z = C c*loss B W := by
  have hv := visible h hm hW
  have hd := complete sys h hm hW hq (j:=0) (by omega)
  rw [add_zero] at hd
  refine ⟨bounded.mpr hv.1.le,?_,?_⟩
  · rw [early sys h hm hW hq (by omega),Submodule.mem_bot]
    exact hv.2
  intro z
  rw [hd,single,single,vanish_both h hm hW]

theorem final_order (sys : System A B W m R) (h : Smooth A B) (hm : 3 ≤ m)
    (hW : Third A B m W) (hq : spans R m) (n : ℕ) :
    (m*(m-1)+1 ≤ ∑ i ∈ range (n+1), gain R i) ↔ 2*m-3 ≤ n := by
  constructor
  · intro hn
    by_contra! ht
    have hh := sum_le_sum_of_subset (f:=gain R) (range_mono (show n+1 ≤ 2*m-3 by omega))
    have last := total m (by omega)
    rw [show 2*m-2 = 2*m-3+1 by omega,sum_range_succ] at last
    have h1 : profile m (2*m-3) = 1 := by unfold profile; split <;> omega
    rw [h1,← sum_congr (s₂:=range (2*m-3)) rfl
      (fun i _ => formula sys h (by omega) hW hq i)] at last
    have hn' : m*(m-1)+1 ≤ (range (2*m-3)).sum (gain R) := hn.trans hh
    omega
  · intro hn
    exact (cutoff sys h (by omega) hW hq).trans (sum_le_sum_of_subset (range_mono (by omega)))

theorem two_parameter_K3 {Q : ℕ → Submodule K K[X]} (sys : System A B W 5 Q)
    (h : Smooth A B) (hW : Third A B 5 W) (hq : spans Q 5) :
    (∀ n, (21 ≤ ∑ i ∈ range (n+1), gain Q i) ↔ 7 ≤ n) ∧
    gain Q 4 = 5 ∧ gain Q 5 = 3 ∧ gain Q 6 = 2 ∧ gain Q 7 = 1 ∧
    loss B W ∉ Q 4 ∧
    ∀ z, z ∈ Q 5 ∧ X*z ∈ Q 5 ↔ ∃ c : K, z = C c*loss B W := by
  refine ⟨final_order sys h (by decide) hW hq,?_,?_,?_,?_,
    (exact_joint sys h (by decide) hW hq).2⟩ <;>
      rw [formula sys h (by decide) hW hq] <;> decide

end PeriodSymbols
end