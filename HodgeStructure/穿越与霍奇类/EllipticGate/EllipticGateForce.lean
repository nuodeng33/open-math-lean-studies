import EllipticGateSystem

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)

theorem own (i : I) {h g : H} (hb : (h,g) ∈ s.lo i) :
    s.L i h + g = 0 := by
  simpa [lower] using congrArg Prod.fst (s.vanish i i (h,g) hb)

theorem reconstruct (i : I) {h g : H} (hb : (h,g) ∈ s.lo i) :
    g = -s.L i h := by
  exact eq_neg_of_add_eq_zero_right (own s i hb)

theorem graph (i : I) (h : H) :
    h ∈ reading s i ↔ (h, -s.L i h) ∈ s.lo i := by
  rw [seen]
  constructor
  · rintro ⟨g, hb⟩
    rwa [← reconstruct s i hb]
  · exact fun hh => ⟨_,hh⟩

theorem foreign {i j : I} (hij : i ≠ j) {h : H} (hh : h ∈ reading s i) :
    s.L j h = 0 := by
  obtain ⟨g,hg⟩ := (seen s i h).mp hh
  simpa [lower,hij] using congrArg Prod.fst (s.vanish i j (h,g) hg)

end EllipticGate
