import IsoChernSupport
import IsoMukaiCycle

/-! Two differences also give the mixed correspondence on the same
threefold product. This construction only uses the filtration up to
codimension two. It does not require torsion-freeness in degree two. -/
noncomputable section
namespace IsoChern

namespace Triple

def axis13 (r : ℚ) := pack 0 0 0 0 0 r 0 0
def axis23 (r : ℚ) := pack 0 0 0 r 0 0 0 0

theorem pack_sub (a b c d e f g h a' b' c' d' e' f' g' h' : ℚ) :
    pack a b c d e f g h - pack a' b' c' d' e' f' g' h' =
      pack (a-a') (b-b') (c-c') (d-d') (e-e') (f-f') (g-g') (h-h') := rfl

theorem axis13_neg (r : ℚ) : -axis13 r = axis13 (-r) := by
  change pack (-0) (-0) (-0) (-0) (-0) (-r) (-0) (-0) = _
  simp only [neg_zero, axis13]

theorem axis23_neg (r : ℚ) : -axis23 r = axis23 (-r) := by
  change pack (-0) (-0) (-0) (-r) (-0) (-0) (-0) (-0) = _
  simp only [neg_zero, axis23]

theorem cut13 (v : Triple) :
    grade 2 v - clearX (grade 2 v) - clearZ (grade 2 v - clearX (grade 2 v)) =
      axis13 (xz (grade 2 v)) := by
  change pack 0 0 0 (yz v) 0 (xz v) (xy v) 0 - pack 0 0 0 (yz v) 0 0 0 0 -
    pack (0-0) 0 (0-0) 0 (0-0) 0 (xy v - 0) 0 = axis13 (xz v)
  simp only [pack_sub, sub_self, sub_zero, axis13]

theorem cut23 (v : Triple) :
    grade 2 v - clearY (grade 2 v) - clearZ (grade 2 v - clearY (grade 2 v)) =
      axis23 (yz (grade 2 v)) := by
  change pack 0 0 0 (yz v) 0 (xz v) (xy v) 0 - pack 0 0 0 0 0 (xz v) 0 0 -
    pack (0-0) 0 (0-0) 0 (0-0) 0 (xy v - 0) 0 = axis23 (yz v)
  simp only [pack_sub, sub_self, sub_zero, axis23]

end Triple

namespace Space
open AlgebraicGeometry IsoSupport
variable {I K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
  {X : Scheme} {κ : X.Modules → K} {S : Space K B}
  (D : Comparison κ S.ch) {e : I → S.Eval}

theorem two (full : ∀ k, k ∈ F κ 0) (p₁ : PrincipalStep κ 1)
    (det : Function.Injective (divisors D e)) {u : K}
    (h0 : S.ch 0 u = 0) (h1 : S.r (S.ch 1 u) = S.ch 1 u) :
    ∃ z : Cycle X 2, D.rat 2 (classOf X 2 z) = S.ch 2 (u - S.c u) := by
  have e0 : S.ch 0 (u - S.c u) = 0 := by
    rw [map_sub, S.fc, h0, map_zero, sub_self]
  have e1 : S.ch 1 (u - S.c u) = 0 := by
    rw [map_sub, S.fc, h1, sub_self]
  have h := D.ascend 0 (by decide) (principal_zero κ) (free_zero X) (full _) e0
  obtain ⟨z,_,hz⟩ := D.head 2
    (D.ascend 1 (by decide) p₁ (no_divisor_torsion D e det) h e1)
  exact ⟨z,hz⟩

namespace Twist.Copies
open IsoMukai
variable {R T : Type*} [AddCommGroup R] [Module ℤ R] [CommRing T]
  {W : S.Twist T} (C : W.Copies)
  {e : Index R → S.Eval} {t : ∀ i, W.Realization (e i)}
  {b : R →ₗ[ℤ] R →ₗ[ℤ] ℤ} {P : Kernel R} {s d : ℤ} {j : Bool}

theorem phi13 (full : ∀ k, k ∈ IsoSupport.F κ 0) (p₁ : PrincipalStep κ 1)
    (det : Function.Injective (divisors D e)) (h : Induces b s d j P) (p : C.Pullback t P) :
    ∃ z : Cycle X 2, ∀ i, (e i).ev (D.rat 2 (classOf X 2 z)) =
      Triple.axis13 (phi b s i.1 i.2.2 : ℚ) := by
  have pic := Realization.picard t (detect D e full det)
  obtain ⟨z,hz⟩ := two D full p₁ det C.pair.rankU (pic.left C.F)
  have he (i : Index R) : (e i).ev (D.rat 2 (classOf X 2 z)) =
      Triple.axis13 ((IsoMukai.sign ℤ j : ℚ) * phi b s i.1 i.2.2) := by
    have hf : (e i).jet13 C.F = IsoMukai.F P i.1 i.2.2 := by
      rw [C.jet13_F (t i), p.left i, restrict_ch]
      rfl
    have hm : Triple.xz ((e i).ev (S.ch 2 C.F)) =
        (IsoMukai.sign ℤ j : ℚ) * phi b s i.1 i.2.2 :=
      (congrArg Jet.mixed hf).trans (IsoMukai.F22_phi h i.1 i.2.2)
    rw [hz, ← hm]
    change (e i).ev (S.ch 2 (C.F - S.a C.F - S.c (C.F - S.a C.F))) = _
    rw [map_sub (S.ch 2), S.fc, map_sub (S.ch 2), S.fa, map_sub (e i).ev, (e i).last,
      map_sub (e i).ev, (e i).left, (t i).compare]
    exact Triple.cut13 _
  cases j
  · refine ⟨-z, fun i => ?_⟩
    rw [map_neg, map_neg, map_neg, he, Triple.axis13_neg]
    simp [IsoMukai.sign]
  · exact ⟨z, fun i => by simpa [IsoMukai.sign] using he i⟩

theorem phi23 (full : ∀ k, k ∈ IsoSupport.F κ 0) (p₁ : PrincipalStep κ 1)
    (det : Function.Injective (divisors D e)) (h : Induces b s d j P) (p : C.Pullback t P) :
    ∃ z : Cycle X 2, ∀ i, (e i).ev (D.rat 2 (classOf X 2 z)) =
      Triple.axis23 (phi b s i.2.1 i.2.2 : ℚ) := by
  have pic := Realization.picard t (detect D e full det)
  obtain ⟨z,hz⟩ := two D full p₁ det C.pair.rankV (pic.right C.G)
  have he (i : Index R) : (e i).ev (D.rat 2 (classOf X 2 z)) =
      Triple.axis23 ((IsoMukai.sign ℤ j : ℚ) * phi b s i.2.1 i.2.2) := by
    have hf : (e i).jet23 C.G = IsoMukai.F P i.2.1 i.2.2 := by
      rw [C.jet23_G (t i), p.right i, restrict_ch]
      rfl
    have hm : Triple.yz ((e i).ev (S.ch 2 C.G)) =
        (IsoMukai.sign ℤ j : ℚ) * phi b s i.2.1 i.2.2 :=
      (congrArg Jet.mixed hf).trans (IsoMukai.F22_phi h i.2.1 i.2.2)
    rw [hz, ← hm]
    change (e i).ev (S.ch 2 (C.G - S.b C.G - S.c (C.G - S.b C.G))) = _
    rw [map_sub (S.ch 2), S.fc, map_sub (S.ch 2), S.fb, map_sub (e i).ev, (e i).last,
      map_sub (e i).ev, (e i).right, (t i).compare]
    exact Triple.cut23 _
  cases j
  · refine ⟨-z, fun i => ?_⟩
    rw [map_neg, map_neg, map_neg, he, Triple.axis23_neg]
    simp [IsoMukai.sign]
  · exact ⟨z, fun i => by simpa [IsoMukai.sign] using he i⟩

end Twist.Copies
end Space
end IsoChern
