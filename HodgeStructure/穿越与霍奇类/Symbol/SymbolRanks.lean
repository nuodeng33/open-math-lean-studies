import SymbolBound
import Mathlib.Tactic.Linarith

noncomputable section
open Polynomial
namespace PeriodSymbols
variable {K : Type*} [Field K] {A B : K} {m : ℕ}
open Module Finset

theorem rise (n : ℕ) : 2 * (∑ i ∈ range n, (i+1)) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

theorem fall (n j : ℕ) (hj : j ≤ n) :
    2 * (∑ i ∈ range j, (n-i)) + j*j = j*(2*n+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := ih (by omega)
    rw [sum_range_succ]
    have hs : (n-j)+j = n := by omega
    nlinarith

theorem total (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ range (2*m-2), profile m i = m*(m-1)+1 := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  rw [show 2*(n+2)-2=(n+2)+n by omega,sum_range_add]
  have h1 : ∑ i ∈ range (n+2), profile (n+2) i =
      ∑ i ∈ range (n+2), (i+1) := by
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have h2 : ∑ i ∈ range n, profile (n+2) (n+2+i) =
      ∑ i ∈ range n, (n-i) := by
    apply sum_congr rfl
    intro i _
    unfold profile
    split <;> omega
  rw [h1,h2,show n+2-1 = n+1 by omega]
  nlinarith [rise (n+2),fall n n le_rfl]

theorem consumed {f g : ℕ → ℕ} {d : ℕ} (hf : ∀ i, f i ≤ g i)
    (ht : ∑ i ∈ range d, g i ≤ ∑ i ∈ range d, f i)
    (hz : ∀ i, d ≤ i → g i = 0) (n : ℕ) : f n = g n := by
  apply le_antisymm (hf n)
  by_cases he : n < d
  · by_contra! hn
    have hh := sum_lt_sum (s:=range d) (f:=f) (g:=g) (fun i _ => hf i)
      ⟨n,mem_range.mpr he,hn⟩
    omega
  rw [hz _ (by omega)]
  omega

variable {W : K[X]} {R : ℕ → Submodule K K[X]}

/-- All independent directions are eventually attained, without a prescribed order. -/
def spans (R : ℕ → Submodule K K[X]) (m : ℕ) :=
  ∃ n : ℕ, m*(m-1)+1 ≤ ∑ i ∈ range n, gain R i

theorem cutoff (sys : System A B W m R) (h : Smooth A B) (hm : 2 ≤ m)
    (hW : Third A B m W) (hq : spans R m) :
    m*(m-1)+1 ≤ ∑ i ∈ range (2*m-2), gain R i := by
  obtain ⟨n,hn⟩ := hq
  by_cases he : n ≤ 2*m-2
  · exact hn.trans (sum_le_sum_of_subset (range_mono he))
  obtain ⟨j,hj⟩ : ∃ j, n = (2*m-2)+j := ⟨n-(2*m-2),by omega⟩
  rw [hj,sum_range_add] at hn
  have hz : ∑ i ∈ range j, gain R (2*m-2+i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [gain,all_full sys h hm hW _ (by omega),dim_small,Nat.sub_self]
  rwa [hz,add_zero] at hn

theorem formula (sys : System A B W m R) (h : Smooth A B) (hm : 2 ≤ m)
    (hW : Third A B m W) (hq : spans R m) (i : ℕ) : gain R i = profile m i :=
  consumed (upper sys h hm hW) ((total m hm).le.trans (cutoff sys h hm hW hq))
    (fun _ _ => by unfold profile; split <;> omega) i

end PeriodSymbols
end