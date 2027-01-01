import EllipticGateErase

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)
variable [CharZero K]

theorem pure (i : I) {h : H} (hh : h ∈ reading s i)
    (hL : s.L i h = 0) : h ∈ full s i := by
  apply complete s i
  simpa [hL] using (graph s i h).mp hh

theorem pair_iff (i : I) (h : H) :
    h ∈ full s i ↔ h ∈ reading s i ∧ s.L i h = 0 := by
  constructor
  · intro hh
    have hp : (h,0) ∈ s.lo i := hh.1
    exact ⟨(seen s i h).mpr ⟨0,hp⟩,by simpa using own s i hp⟩
  · exact fun hh => pure s i hh.1 hh.2

theorem kernel_eq (i : I) :
    reading s i ⊓ LinearMap.ker (s.L i) = full s i := by
  ext h
  exact (pair_iff s i h).symm

theorem total_zero {i : I} {h : H} (hh : h ∈ full s i) (j : I) :
    s.L j h = 0 := by
  obtain ⟨hm,hL⟩ := (pair_iff s i h).mp hh
  by_cases hij : i = j
  · exact hij ▸ hL
  · exact foreign s hij hm

end EllipticGate
