module

public import LogRank.RigidLinkBase

/-! A binomial bound at one positive level controls the ratio at
that level and every higher level. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Rigid

open Finset

variable {n k L d : ℕ} {F : Finset (Finset (Fin n))}

theorem link_rate (hf : Layers.lower F) (hk : 1 ≤ k) (h : layerCount F k ≤ L.choose k) :
    (k+1) * layerCount F (k+1) ≤ (L-k) * layerCount F k := by
  induction k generalizing L F with
  | zero => omega
  | succ j ih =>
    have hlink (x : Fin n) :
        (j+1) * layerCount (link F x) (j+1) ≤ (L-(j+1)) * layerCount (link F x) j := by
      have hu := (link_bound hf x j).trans h
      cases L with
      | zero =>
        rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos j)] at hu
        rw [show layerCount (link F x) (j+1) = 0 by omega,Nat.mul_zero]
        exact Nat.zero_le _
      | succ m =>
        rw [Nat.succ_sub_succ_eq_sub]
        rw [Nat.choose_succ_succ'] at hu
        rcases lt_or_ge (layerCount (link F x) j) (m.choose j) with hsmall|hlarge
        · by_cases hj : 1 ≤ j
          · exact ih (lower_link hf x) hj hsmall.le
          have hz : j = 0 := by omega
          subst j
          have hempty : layerCount (link F x) 0 = 0 := by simpa using hsmall
          rw [empty_next (lower_link hf x) hempty,Nat.mul_zero]
          exact Nat.zero_le _
        have hb : layerCount (link F x) (j+1) ≤ m.choose (j+1) := by omega
        calc
          _ ≤ (j+1) * m.choose (j+1) := Nat.mul_le_mul_left _ hb
          _ = (m-j) * m.choose j := by
            rw [Nat.mul_comm,Nat.choose_succ_right_eq,Nat.mul_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ hlarge
    have hh := sum_le_sum (s := univ) (fun x _ => hlink x)
    rw [← Finset.mul_sum,← Finset.mul_sum,link_sum,link_sum,
      Nat.mul_left_comm (L-(j+1))] at hh
    exact Nat.le_of_mul_le_mul_left hh (Nat.succ_pos j)

theorem link_next (hf : Layers.lower F) (hk : 1 ≤ k) (h : layerCount F k ≤ L.choose k) :
    layerCount F (k+1) ≤ L.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  apply (link_rate hf hk h).trans
  rw [Nat.mul_comm (k+1),Nat.choose_succ_right_eq,Nat.mul_comm (L-k)]
  exact Nat.mul_le_mul_right _ h

theorem link_count (hf : Layers.lower F) (hk : 1 ≤ k) (h : layerCount F k ≤ L.choose k)
    (hd : k ≤ d) : layerCount F d ≤ L.choose d := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ _ hj ih => exact link_next hf (hk.trans hj) ih

theorem link_from (hf : Layers.lower F) (hk : 1 ≤ k) (h : layerCount F k ≤ L.choose k)
    (hd : k ≤ d) : (d+1) * layerCount F (d+1) ≤ (L-d) * layerCount F d :=
  link_rate hf (hk.trans hd) (link_count hf hk h hd)

theorem link_from_two (hf : Layers.lower F) (h : layerCount F 2 ≤ L.choose 2)
    (hd : 2 ≤ d) : (d+1) * layerCount F (d+1) ≤ (L-d) * layerCount F d :=
  link_from hf (by decide) h hd

end LogRank.Rigid
