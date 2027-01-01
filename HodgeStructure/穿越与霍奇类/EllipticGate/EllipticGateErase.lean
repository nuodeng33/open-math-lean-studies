import EllipticGateForce

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)

theorem twice (i : I) {h : H} (hb : (h,0) ∈ s.lo i) :
    s.R i h + s.R i h = 0 := by
  simpa [upper] using congrArg Prod.snd (s.stop i _ (s.step i _ hb))

variable [CharZero K]

theorem erase (i : I) {h : H} (hb : (h,0) ∈ s.lo i) :
    s.R i h = 0 := by
  have ht : (2 : K) • s.R i h = 0 := by
    rw [two_smul,twice s i hb]
  exact (smul_eq_zero.mp ht).resolve_left two_ne_zero

def full (i : I) : Submodule K H :=
  (s.lo i).comap (LinearMap.inl K H H) ⊓
  (s.hi i).comap (LinearMap.inr K H H)

theorem complete (i : I) {h : H} (hb : (h,0) ∈ s.lo i) :
    h ∈ full s i := by
  refine ⟨hb, ?_⟩
  change (0,h) ∈ s.hi i
  simpa [upper,erase s i hb] using s.step i (h,0) hb

end EllipticGate
