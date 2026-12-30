import IsoChern
import IsoMukaiKernel

/-! Match the coordinate tests of both ordinary factors to the single
Fourier–Mukai kernel. All three test vectors range over the given lattice. -/
noncomputable section
namespace IsoChern
open IsoMukai

abbrev Index (R : Type*) := H ℤ R × H ℤ R × H ℤ R

variable {R : Type*} [AddCommGroup R] [Module ℤ R]

def series (b : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) : Cross.Series (Index R) :=
  ⟨fun i => row b i.1 i.2.2, fun i => row b i.2.1 i.2.2, fun i => star i.2.2⟩

namespace Triple

def rk (v : Triple) := v.fst.fst.fst
def z (v : Triple) := v.fst.fst.snd
def xy (v : Triple) := v.snd.snd.fst

def jet13 (v : Triple) : Jet := ⟨rk v, x v, z v, xz v⟩
def jet23 (v : Triple) : Jet := ⟨rk v, y v, z v, yz v⟩

end Triple

namespace Space
variable {K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
  {S : Space K B} {m : ℤ}

def Eval.jet13 (e : S.Eval) (u : K) : Jet :=
  ⟨Triple.rk (e.ev (S.ch 0 u)), Triple.x (e.ev (S.ch 1 u)),
    Triple.z (e.ev (S.ch 1 u)), Triple.xz (e.ev (S.ch 2 u))⟩

def Eval.jet23 (e : S.Eval) (u : K) : Jet :=
  ⟨Triple.rk (e.ev (S.ch 0 u)), Triple.y (e.ev (S.ch 1 u)),
    Triple.z (e.ev (S.ch 1 u)), Triple.yz (e.ev (S.ch 2 u))⟩

namespace Pair
variable (D : S.Pair m)
variable {s d : ℤ} {j : Bool} {P : Kernel R}
  {b : R →ₗ[ℤ] R →ₗ[ℤ] ℤ} {e : Index R → S.Eval}

theorem factors (hP : Induces b s d j P) (hm : (m : ℚ) = P pt pt)
    (l : ∀ i, (e i).jet13 D.F = IsoMukai.F P i.1 i.2.2)
    (r : ∀ i, (e i).jet23 D.G = IsoMukai.F P i.2.1 i.2.2) :
    D.Factors s d j (series b) (fun i => qB P i.2.2) e where
  rk := hm.trans (ch00 hP)
  left i := (congrArg Jet.left (l i)).trans (IsoMukai.F20 hP i.1 i.2.2)
  right i := (congrArg Jet.left (r i)).trans (IsoMukai.F20 hP i.2.1 i.2.2)
  mixedL i := (congrArg Jet.mixed (l i)).trans (IsoMukai.F22 hP i.1 i.2.2)
  mixedR i := (congrArg Jet.mixed (r i)).trans (IsoMukai.F22 hP i.2.1 i.2.2)

end Pair
end Space
end IsoChern
