import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Maps

namespace MF25.ReflectionSquareModule

variable {R T : Type*} [CommRing R] [CommRing T] {ι : Type*}

/-- No finiteness assumption on the directions or on the original relations. -/
theorem kill_directions (S : Set R) (Z : ι → R)
    (hspan : ∀ i, Z i ∈ Ideal.span (S ∪ {r | ∃ i j, r = Z i * Z j}))
    (φ : R →+* T) (hs : ∀ r ∈ S, φ r = 0) (hprod : ∀ i j, φ (Z i) * φ (Z j) = 0) :
    ∀ i, φ (Z i) = 0 := by
  have hle : Ideal.span (S ∪ {r | ∃ i j, r = Z i * Z j}) ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    intro r hr
    apply RingHom.mem_ker.mpr
    rcases hr with hr | ⟨i, j, rfl⟩
    · exact hs r hr
    · rw [map_mul, hprod]
  exact fun i => RingHom.mem_ker.mp (hle (hspan i))

/-- Coefficients of a + b ε, with ε² = 0. -/
def DualNumber (k : Type*) := k × k

namespace DualNumber

variable {k : Type*} [Field k]

instance : AddCommGroup (DualNumber k) := inferInstanceAs (AddCommGroup (k × k))
instance : One (DualNumber k) := ⟨(1, 0)⟩
instance : Mul (DualNumber k) :=
  ⟨fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)⟩

omit [Field k] in
private theorem ext {a b : DualNumber k} (h : a.1 = b.1) (h' : a.2 = b.2) :
    a = b := Prod.ext h h'

private theorem mul_fst (a b : DualNumber k) : (a * b).1 = a.1 * b.1 := rfl
private theorem mul_snd (a b : DualNumber k) : (a * b).2 = a.1 * b.2 + a.2 * b.1 := rfl
private theorem add_fst (a b : DualNumber k) : (a + b).1 = a.1 + b.1 := rfl
private theorem add_snd (a b : DualNumber k) : (a + b).2 = a.2 + b.2 := rfl
private theorem one_fst : (1 : DualNumber k).1 = 1 := rfl
private theorem one_snd : (1 : DualNumber k).2 = 0 := rfl

instance : CommRing (DualNumber k) where
  mul_assoc := by intros; apply ext <;> simp only [mul_fst, mul_snd] <;> ring
  mul_comm := by intros; apply ext <;> simp only [mul_fst, mul_snd] <;> ring
  one_mul := by intros; apply ext <;> simp [mul_fst, mul_snd, one_fst, one_snd]
  mul_one := by intros; apply ext <;> simp [mul_fst, mul_snd, one_fst, one_snd]
  zero_mul := by intros; apply ext <;> simp [mul_fst, mul_snd]
  mul_zero := by intros; apply ext <;> simp [mul_fst, mul_snd]
  left_distrib := by intros; apply ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  right_distrib := by intros; apply ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring

def infinitesimal (a : k) : DualNumber k := (0, a)

theorem pure_mul (a b : k) : infinitesimal a * infinitesimal b = 0 := by
  change ((0 : k) * 0, (0 : k) * b + a * 0) = ((0 : k), (0 : k))
  simp

end DualNumber

theorem dual_vanishing {k : Type*} [Field k] (S : Set R) (Z : ι → R)
    (hspan : ∀ i, Z i ∈ Ideal.span (S ∪ {r | ∃ i j, r = Z i * Z j}))
    (φ : R →+* DualNumber k) (hs : ∀ r ∈ S, φ r = 0)
    (v : ι → k) (hz : ∀ i, φ (Z i) = DualNumber.infinitesimal (v i)) : ∀ i, v i = 0 := by
  have h := kill_directions S Z hspan φ hs (by
    intro i j
    rw [hz, hz, DualNumber.pure_mul])
  intro i
  exact congrArg (fun a : DualNumber k => a.2) ((hz i).symm.trans (h i))

#print axioms kill_directions
#print axioms DualNumber.pure_mul
#print axioms dual_vanishing

end MF25.ReflectionSquareModule
