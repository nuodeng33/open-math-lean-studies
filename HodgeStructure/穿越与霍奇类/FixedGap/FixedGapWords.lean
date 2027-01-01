import FixedGapActs

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

variable {G : Matrix α α K} {H : Matrix β β K} {r : K} (P : Pair G H r)
variable {J : Matrix α ι K} {E : Matrix ι α K} {l : K} (S : Space J E (diff P) l)

include S in
theorem eigendata : Nonempty (Spectrum (Jᵀ * G * J) l r) := by
  obtain ⟨a,b⟩ := stable_pair P
  exact ⟨⟨E*(left P*J),E*(right P*J),
    smaller_adj S a b (cross_adj P).1,smaller_adj S b a (cross_adj P).2,
    smaller_tot P S,smaller_prod S b (cross_prod P).1,smaller_prod S a (cross_prod P).2⟩⟩

end FixedGap
