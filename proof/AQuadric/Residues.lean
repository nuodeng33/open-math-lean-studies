module

public import AQuadric.Four

/-! A-QUADRIC-INFINITY. The residue coordinates at the three powers of the quartic divisor. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)
    {q : 𝕜[X]} {n : ℕ}

lemma mod_short (p : 𝕜[X]) (hm : q.Monic) (hd : q.natDegree = n) (hn : 0 < n) :
    (p %ₘ q).natDegree < n :=
  (natDegree_modByMonic_lt p hm (by intro he;rw [he,natDegree_one] at hd;omega)).trans_eq hd

lemma divide_next (p : 𝕜[X]) (hm : q.Monic) (hd : q.natDegree = n) (hn : 0 < n) :
    p /ₘ (q*d.four) = (p /ₘ q) /ₘ d.four ∧
    (p %ₘ (q*d.four)).coeff (n+3) = ((p /ₘ q) %ₘ d.four).coeff 3 := by
  let r := p %ₘ q
  let s := (p /ₘ q) %ₘ d.four
  have hr : r.natDegree < n := mod_short p hm hd hn
  have hs : s.natDegree < 4 := mod_short _ d.four_top.1 d.four_top.2 (by decide)
  have he : (q*s+r).natDegree < (q*d.four).natDegree := by
    rw [hm.natDegree_mul d.four_top.1,hd,d.four_top.2]
    apply (natDegree_add_le ..).trans_lt
    exact max_lt (natDegree_mul_le.trans_lt (by omega)) (by omega)
  have hat : q*s+r + (q*d.four)*(p /ₘ q /ₘ d.four) = p := by
    unfold s r
    rw [modByMonic_eq_sub_mul_div,modByMonic_eq_sub_mul_div]
    ring
  obtain ⟨hq,hr'⟩ := div_modByMonic_unique _ _ (hm.mul d.four_top.1) ⟨hat,degree_lt_degree he⟩
  refine ⟨hq,?_⟩
  rw [hr',coeff_add,coeff_eq_zero_of_natDegree_lt (show r.natDegree < n+3 by omega),
    add_zero,coeff_mul_add_eq_of_natDegree_le hd.le (show s.natDegree ≤ 3 by omega),
    show q.coeff n = 1 from hd ▸ hm.coeff_natDegree,one_mul]

theorem powers :
    d.target /ₘ d.four^2 = d.ZQ ∧
    (d.target %ₘ d.four).coeff 3 = d.M ∧
    (d.target %ₘ d.four^2).coeff 7 = d.B ∧
    (d.target %ₘ d.four^3).coeff 11 = d.T := by
  have h₂ := d.divide_next d.target d.four_top.1 d.four_top.2 (by decide)
  have h₃ := d.divide_next d.target (d.four_top.1.pow 2) (n := 8)
    (by rw [natDegree_pow,d.four_top.2]) (by decide)
  have hz : d.target /ₘ d.four^2 = d.ZQ := by rw [sq];exact h₂.1
  rw [hz] at h₃
  exact ⟨hz,d.DQ_residue,by rw [sq];exact h₂.2.trans d.ZQ_residue,
    by rw [pow_succ];exact h₃.2.trans d.OQ_residue⟩

end Input

end
end MultiplicationBudget.AQuadric
