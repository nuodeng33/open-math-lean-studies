import KSFinalCcCrown

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S : Word}

theorem nonzero (hc : 0<cost a S) : ∃ k : Key a, flux k S≠0 := by
  by_contra! h
  rw [cost_sum] at hc
  simp [h] at hc

theorem ceiling (hl : ∀ x∈S, live a x) (h : Makes a S) (hc : 0<cost a S) :
    cost a S+2≤S.card := by
  obtain ⟨k,hk⟩ := nonzero hc
  have hh := peak hl h k
  have ha := abs_pos.mpr hk
  omega

theorem lower_card (hl : ∀ x∈S, live a x) (h : Makes a S) :
    (2^a+1)*cost a S≤(2^a-1)*(S.card:ℤ) := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => peak hl h k)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,← cost_sum] at hs
  have hn : (Fintype.card (Key a) : ℤ)+1=2^a := by exact_mod_cast number a
  rw [← hn]
  linarith

theorem four_bound (hl : ∀ x∈S, live a x) (h : Makes a S) (hn : S.card=4) :
    cost a S≤2 ∧ ∀ k : Key a, |flux k S|≤1 := by
  by_cases hc : 0<cost a S
  · have hb := ceiling hl h hc
    constructor
    · omega
    intro k
    have hh := peak hl h k
    omega
  constructor
  · omega
  intro k
  have hh : |flux k S|≤cost a S := by
    rw [cost_sum]
    exact Finset.single_le_sum (f:=fun i => |flux i S|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
  omega

end CellCost
end
end KSFinal
