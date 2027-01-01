import FlipCountAssemble

namespace FlipCount

open Finset Polynomial

variable {ι : Type*} [DecidableEq ι]

theorem pairing {s t : Finset ι} {j : ℕ} (ht : t ∈ powersetCard j s)
    (k : ℕ) : (∑ u ∈ powersetCard k s, (-1:ℤ)^(u ∩ t).card) =
      ((1+X)^(s.card-j) * (1-X)^j : ℤ[X]).coeff k := by
  obtain ⟨hs,htc⟩ := mem_powersetCard.mp ht
  rw [← by_size,by_sign hs,htc]

theorem total (s : Finset ι) (j k : ℕ) :
    (∑ t ∈ powersetCard j s, ∑ u ∈ powersetCard k s, (-1:ℤ)^(u ∩ t).card) =
      ((powersetCard j s).card:ℤ) * ((1+X)^(s.card-j)*(1-X)^j : ℤ[X]).coeff k := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun t ht => pairing ht k)

theorem exchange (s : Finset ι) (j k : ℕ) :
    ((powersetCard j s).card:ℤ) * ((1+X)^(s.card-j)*(1-X)^j : ℤ[X]).coeff k =
      ((powersetCard k s).card:ℤ) * ((1+X)^(s.card-k)*(1-X)^k : ℤ[X]).coeff j := by
  rw [← total,← total,sum_comm]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun t _ => ?_))
  rw [inter_comm]

end FlipCount
