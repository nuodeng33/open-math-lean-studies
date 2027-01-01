import EllipticGateSelect

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)
variable [CharZero K]
variable (A : Submodule K H) (ident : ∀ i, full s i = A)
include ident

theorem inside (i : I) : A ≤ reading s i := by
  rw [← ident i]
  exact fun h hh => ((pair_iff s i h).mp hh).1

theorem splits (J : Finset I) (h : I → H) (hr : ∀ j ∈ J, h j ∈ reading s j) :
    ∑ j ∈ J, h j ∈ A ↔ ∀ i ∈ J, h i ∈ A := by
  refine ⟨?_,fun hA => A.sum_mem hA⟩
  intro hs i hi
  rw [← ident i] at hs ⊢
  exact no_exchange s J h hr hs i hi

theorem erase_one (i : I) {h : H} (hh : h ∈ reading s i) (hL : s.L i h = 0) :
    h ∈ A := by
  rw [← ident i]
  exact pure s i hh hL

end EllipticGate
