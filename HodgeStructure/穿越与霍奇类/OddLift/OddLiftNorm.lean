import OddLiftBase

namespace OddLift

open Matrix Module TensorProduct

variable {L S : Type*} [Field L] [CommRing S] [Algebra L S]

theorem norm_identity {a : L} {b : S} (hb : b^2 = algebraMap L S a) :
    (Algebra.norm L b)^2 = a^finrank L S := by
  rw [← map_pow,hb,Algebra.norm_algebraMap]

theorem odd_norm {a : L} (h : Odd (finrank L S))
    (hr : Root (algebraMap L S a)) : Root a := by
  obtain ⟨b,hb⟩ := hr
  exact at_odd h (norm_identity hb)

theorem map_root {R : Type*} [CommRing R] (f : R →+* S)
    {a : R} (h : Root a) : Root (f a) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨f b,by rw [← map_pow,hb]⟩

theorem norm_iff {a : L} (h : Odd (finrank L S)) :
    Root (algebraMap L S a) ↔ Root a :=
  ⟨odd_norm h,map_root _⟩

end OddLift
