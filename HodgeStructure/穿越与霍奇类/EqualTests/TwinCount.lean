import TwinCard
import TwinTables

namespace LocalArity
open Polynomial
noncomputable section
variable {p q k d n : ℕ}

theorem layer_base (p q k : ℕ) (b : Bool) :
    pair (axis q) (raw (axis q) (p:ℤ[X]) k b) =
      pair (axis q) ((p:ℤ[X])^(k+1)) := by
  cases b
  · rfl
  · have he := rotate (axis q) ((p:ℤ[X])^(k+1)) (-(p:ℤ[X])^k)
    unfold raw
    simp only [ite_true]
    rw [show (p:ℤ[X])^k*((p:ℤ[X])-axis q) =
      (p:ℤ[X])^(k+1) + axis q * (-(p:ℤ[X])^k) by ring]
    exact he

theorem two_sizes (hp : p.Prime) (hq : 0 < q) (k : ℕ) (b : Bool) :
    Nat.card (ℤ[X] ⧸ pair (axis q^(k+1)) (raw (axis q) (p:ℤ[X]) k b)) =
      p^(q * (k+1)^2) := by
  have hx := (independent hp hq).1
  have hm : IsRelPrime (axis q) (raw (axis q) (p:ℤ[X]) k b) := by
    intro t ht hu
    exact raw_rel hp hq k b (dvd_pow ht (Nat.succ_ne_zero k)) hu
  have hn : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
  have ht := mod_card hn hq
  rw [Nat.cast_pow] at ht
  rw [layers_card hx hm,layer_base,ht,←pow_mul,←pow_mul]
  congr 1
  ring

theorem same_size (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d*(k+1)+2*k ≤ n) (b : Bool) (c : ℤ[X]) :
    let K := relations (scheme p q k d b c) (law (q*p^n))
    Nat.card (shifted K ⧸ spent K) = p^(q*(k+1)^2) := by
  intro K
  obtain ⟨e,_⟩ := defect K
  rw [Nat.card_congr e.toEquiv]
  dsimp only [K]
  rw [both_content hp hq ho hd hc]
  exact two_sizes hp hq k b

end
end LocalArity
