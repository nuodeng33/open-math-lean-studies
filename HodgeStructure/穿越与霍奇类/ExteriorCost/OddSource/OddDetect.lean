import OddLattice
import OddScalar

namespace OddSource

/-- One sliced complementary eigenvalue per block and all eigenvalues of the
    trace-free part, with multiplicity. No diagonalizability claim is encoded. -/
structure Slices (ι : Type*) where
  d : ι → ℕ
  pos : ∀ i, 0 < d i
  a : (i : ι) → Fin (d i) → ℂ
  b : ι → ℂ
  trace : ∀ i, ∑ j, a i j = 0
  weights : ∀ i j, a i j + b i = 0 ∨ a i j + b i = 1

namespace Slices

variable {ι : Type*} (s : Slices ι)

noncomputable def z (i : ι) : ℂˣ := (phase (s.b i))⁻¹

theorem slice (i : ι) : (∀ j, phase (s.a i j) = s.z i) ∧
    s.z i ^ s.d i = 1 ∧ (s.z i = 1 ↔ ∀ j, s.a i j = 0) := by
  have : Nonempty (Fin (s.d i)) := ⟨⟨0, s.pos i⟩⟩
  simpa only [Fintype.card_fin, z] using blockScalar (s.trace i) (s.weights i)

theorem detect (hz : s.z = 1) : ∀ i j, s.a i j = 0 := by
  intro i
  exact (s.slice i).2.2.mp (congrFun hz i)

theorem full [Fintype ι] (rows : Set (ι → ℤ)) (hr : reads rows s.z)
    (hw : Submodule.span ℤ rows = ⊤) : ∀ i j, s.a i j = 0 :=
  s.detect (fullRead hr hw)

theorem coprime [Fintype ι] [DecidableEq ι] (rows : Set (ι → ℤ)) (hr : reads rows s.z)
    (hw : ∀ i, ∃ c : ℕ, c.Coprime (s.d i) ∧ Pi.single i (c : ℤ) ∈ Submodule.span ℤ rows) :
    ∀ i j, s.a i j = 0 := by
  apply s.detect
  funext i
  obtain ⟨c, hc, hd⟩ := hw i
  exact coprimeRead hr i hc hd (s.slice i).2.1

theorem odd {G : Type*} [Group G] [Finite G] [Finite ι] [MulAction G ι]
    [MulAction.IsPretransitive G ι] {a : ℕ} (hd : Nat.card ι = 2 ^ a)
    {w : List ι} (hw : Odd w.length) (hz : ∀ i, s.z i ^ 2 = 1)
    (hread : ∀ g : G, (w.map fun i => s.z (g • i)).prod = 1) :
    ∀ i j, s.a i j = 0 :=
  s.detect (oddDetect hd hw s.z hz hread)

end Slices

end OddSource
