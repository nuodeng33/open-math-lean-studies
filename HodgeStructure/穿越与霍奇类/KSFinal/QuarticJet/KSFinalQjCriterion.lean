import KSFinalQjNil

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

/-- A line in the graph chart, reducing to the given central line.
Nilpotence is automatic for coefficients reducing to zero on a local Artin base. -/
def Lift (H : ℕ) (u b c d e : R) : Prop :=
  IsNilpotent b ∧ IsNilpotent c ∧ IsNilpotent d ∧ IsNilpotent e ∧
    restricted H u b c d e = 0

theorem unique_lift (hf : Lift H u b c d e) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ u ^ H = 0 := by
  obtain ⟨nb,nc,_,ne,h⟩ := hf
  obtain ⟨hb,hc,hm,hd,he⟩ := read_line h
  have bz := nil_cubic nb hb
  have ez := nil_cubic ne he
  subst b e
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at hc hd
  obtain ⟨cz,dz⟩ := nil_pair nc hc hd
  subst c d
  simpa using hm

theorem same_line (h : u ^ H = 0) : Lift H u 0 0 0 0 := by
  have hn : IsNilpotent (0 : R) := ⟨1,pow_one _⟩
  exact ⟨hn,hn,hn,hn,vanish_line (by simp [Coefficients,h])⟩

theorem exact_order (H : ℕ) (u : R) :
    (∃ b c d e, Lift H u b c d e) ↔ u ^ H = 0 :=
  ⟨fun ⟨_,_,_,_,h⟩ => (unique_lift h).2.2.2.2,
    fun h => ⟨0,0,0,0,same_line h⟩⟩

end QuarticJet
end
end KSFinal
