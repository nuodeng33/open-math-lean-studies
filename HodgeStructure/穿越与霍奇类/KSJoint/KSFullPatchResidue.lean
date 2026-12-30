import KSFullPatchStraight

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm

def firstSheet (b : Bool) (k : Fin 6) := Atlas.levelSet (vertex b (single (KSLocal.Chart.crossing k).1))
def secondSheet (b : Bool) (k : Fin 6) := Atlas.levelSet (vertex b (single (KSLocal.Chart.crossing k).2))

def zeroOn (b : Bool) (k : Fin 6) (p : D) (F : V → ℂ) (s : Set D) :=
  ∀ᶠ z in 𝓝 0, sectionAt b k p z ∈ s → F z = 0

theorem zeroCoords (i j : I) (e : i ≠ j) (x : V) :
    clip i (clip j x) i = 0 ∧ clip i (clip j x) j = 0 :=
  ⟨clipAt _ _,(off (Ne.symm e) _).trans (clipAt _ _)⟩

theorem atom {F : V → ℂ} (a : good F) (i j : I) (e : i ≠ j) (b : Bool)
    (k : Fin 6) (p : D) (s : Set D)
    (w : ∀ᶠ z in 𝓝 0, sectionAt b k p z ∈ s ↔ z i = 0 ∧ z j = 0) :
    KSKoszul.ideal (X i,X j) (mk a) ↔ zeroOn b k p F s := by
  let m := (clip i).comp (clip j)
  have d : rho i j (mk a) = mk (comp a m) := rfl
  rw [ker _ _ (Ne.symm e),d,←mk_zero,equal]
  constructor
  · intro g
    filter_upwards [g,w] with z y r h
    obtain ⟨x,t⟩ := r.mp h
    change F (clip i (clip j z))=0 at y
    rwa [clipFree t,clipFree x] at y
  intro g
  filter_upwards [(limit m).eventually w,(limit m).eventually g] with z t q
  exact q (t.mpr (zeroCoords i j e z))

theorem firstIdeal (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k)
    {F : V → ℂ} (a : good F) :
    KSKoszul.ideal f (mk a) ↔ zeroOn b k p F (firstSheet b k) :=
  atom a 2 3 (by decide) _ _ _ _ ((normalForm b k p h).mono fun _ u => u.1)

theorem secondIdeal (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k)
    {F : V → ℂ} (a : good F) :
    KSKoszul.ideal g (mk a) ↔ zeroOn b k p F (secondSheet b k) :=
  atom a 0 1 (by decide) _ _ _ _ ((normalForm b k p h).mono fun _ u => u.2)

theorem allFour (z : V) :
    spectators z 2 = 0 ∧ spectators z 3 = 0 ∧ spectators z 0 = 0 ∧ spectators z 1 = 0 := by
  rw [localCoordinates]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem bothIdeal (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k)
    {F : V → ℂ} (a : good F) :
    KSKoszul.combined f g (mk a) ↔ zeroOn b k p F (firstSheet b k ∩ secondSheet b k) := by
  rw [←support.kernel,localNormal,←mk_zero,equal]
  constructor
  · intro e
    filter_upwards [e,normalForm b k p h] with z hz u m
    obtain ⟨f₂,f₃⟩ := u.1.mp m.1
    obtain ⟨g₀,g₁⟩ := u.2.mp m.2
    change F (clip 0 (clip 1 (clip 2 (clip 3 z))))=0 at hz
    rwa [clipFree f₃,clipFree f₂,clipFree g₁,clipFree g₀] at hz
  intro e
  filter_upwards [(limit spectators).eventually (normalForm b k p h),
    (limit spectators).eventually e] with z u q
  obtain ⟨a,b,c,d⟩ := allFour z
  exact q ⟨u.1.mpr ⟨a,b⟩,u.2.mpr ⟨c,d⟩⟩

end
end KSPatch