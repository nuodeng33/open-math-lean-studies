import PacketGraph
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact degree budget for a general finite presentation. -/
namespace SparseHiggs
open Finset
variable {ι : Type*} [Fintype ι]

def cap (x : ι → ℕ) (a : ℕ) (i : ι) : ℕ := x i / a

def packet (a : ℕ) (u : ι → ℕ) (i : ι) : ℕ := u i * a

theorem packetWt (a : ℕ) (u : ι → ℕ) : wt (packet a u) = wt u * a := by
  simp only [packet, wt, Finset.sum_mul]

theorem capBound (x : ι → ℕ) {a : ℕ} (ha : 0 < a) :
    wt x ≤ (wt (cap x a) + Fintype.card ι) * a := by
  have aux (i : ι) : x i ≤ packet a (cap x a) i + a := by
    unfold packet cap
    have h := Nat.mod_add_div (x i) a
    rw [Nat.mul_comm a] at h
    have h' := Nat.mod_lt (x i) ha
    omega
  rw [Nat.add_mul, ← packetWt]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ aux i)
  simpa [wt, Finset.sum_add_distrib] using hh

theorem slack {x : ι → ℕ} {a c s t : ℕ} (hc : c < a)
    (hd : wt x + c = t * a) (hs : s + Fintype.card ι < t) :
    s + 1 ≤ wt (cap x a) := by
  have bound := capBound x (Nat.zero_lt_of_lt hc)
  by_contra! ht
  have h : wt (cap x a) + Fintype.card ι + 1 ≤ t := by omega
  have hmul := Nat.mul_le_mul_right a h
  rw [Nat.add_mul _ 1, Nat.one_mul] at hmul
  omega

theorem surplus {q n p : ℕ} (h : Fintype.card ι < (n-1)*q) (hn : 1 ≤ n)
    (hp : n ≤ p) : q + Fintype.card ι < p*q ∧
      2*q + Fintype.card ι < (p+1)*q := by
  have h0 := Nat.mul_le_mul_right q hp
  have h1 := Nat.sub_add_cancel hn
  have h2 := congrArg (fun z : ℕ ↦ z*q) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  rw [Nat.add_mul p 1, Nat.one_mul]
  omega

variable [DecidableEq ι]
theorem divide {a c q n p : ℕ} (h : Fintype.card ι < (n-1)*q) (hn : 1 ≤ n)
    (hp : n ≤ p) (hc : c < a) (x : ι → ℕ) (hd : wt x + c = p*q*a) :
    ∃ u v : ι → ℕ, wt u = q ∧ wt v + c = (p-1)*q*a ∧
      ∀ i, x i = packet a u i + v i := by
  have ha := Nat.zero_lt_of_lt hc
  have hb := slack hc hd (surplus h hn hp).1
  obtain ⟨u,hu,hu'⟩ := chooseFit (cap x a) q (by omega)
  have hm (i : ι) : packet a u i ≤ x i := (Nat.le_div_iff_mul_le ha).mp (hu' i)
  refine ⟨u,fun i ↦ x i - packet a u i,hu,?_,fun i ↦ (Nat.add_sub_of_le (hm i)).symm⟩
  have hw := residual hm
  rw [packetWt, hu] at hw
  have hp1 : p-1+1=p := by omega
  have hprod := congrArg (fun z : ℕ ↦ z*q*a) hp1
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hprod
  omega

end SparseHiggs
