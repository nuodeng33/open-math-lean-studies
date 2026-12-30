import KSFullTagLeaves

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas

def full (p : KSGrid.Node) : Set (Base Eight) := levelSet (pair p.1 p.2)

def actual (p : KSGrid.Node) :=
  {U : Set (Base Eight) // ∃ x ∈ full p, connectedComponentIn (full p) x = U}

def base (p : KSGrid.Node) (r : KSGrid.Component p) : Ambient Eight :=
  chart (root p r) (root p r)

theorem baseEq (p : KSGrid.Node) (r : KSGrid.Component p) :
    project (base p r) = root p r := returns (central _)

theorem baseValid (p : KSGrid.Node) (r : KSGrid.Component p) :
    levelAt (pair p.1 p.2) (base p r) := by
  rw [allLevels p,baseEq]
  exact ⟨r,contains p r⟩

theorem baseSheet (p : KSGrid.Node) (r : KSGrid.Component p) :
    KSHeight.carrier (pair p.1 p.2) (base p r) = sheet p r :=
  atBase p r _ (by rw [baseEq];exact contains p r)

def index (p : KSGrid.Node) (r : KSGrid.Component p) : actual p :=
  ⟨sheet p r,project (base p r),
    (onLevel _ _).mpr (baseValid p r),baseSheet p r⟩

theorem indexInj (p : KSGrid.Node) : Function.Injective (index p) :=
  fun _ _ h => exclusive p (congrArg Subtype.val h)

theorem exhausts (p : KSGrid.Node) (x : Base Eight) :
    x ∈ full p ↔ ∃ r, x ∈ sheet p r := by
  have e := allLevels p (chart x x)
  rw [returns (central x)] at e
  exact e

theorem indexOnto (p : KSGrid.Node) : Function.Surjective (index p) := by
  rintro ⟨U,x,h,rfl⟩
  obtain ⟨r,k⟩ := (exhausts p x).mp h
  refine ⟨r,Subtype.ext ?_⟩
  have q := atBase p r (chart x x) (by rw [returns (central _)];exact k)
  rw [KSHeight.carrier,returns (central _)] at q
  exact q.symm

def atlas (p : KSGrid.Node) : KSGrid.Component p ≃ actual p :=
  Equiv.ofBijective (index p) ⟨indexInj p,indexOnto p⟩

def whole : (Σ p, KSGrid.Component p) ≃ (Σ p, actual p) := Equiv.sigmaCongrRight atlas

theorem branchSize (p : KSGrid.Node) :
    Nat.card (actual p) = KSGrid.branchSize p.1 p.2 := by
  rw [←Nat.card_congr (atlas p),Nat.card_eq_fintype_card]
  exact KSGrid.geometryCounts _ _

theorem number : Nat.card (Σ p, actual p) = 71651844 := by
  rw [←Nat.card_congr whole,Nat.card_eq_fintype_card,KSGrid.branchCount]

theorem uniqueTag (p : KSGrid.Node) (x : Base Eight) (h : x ∈ full p) :
    ∃! r, x ∈ sheet p r := by
  obtain ⟨r,k⟩ := (exhausts p x).mp h
  exact ⟨r,k,fun q e => unique p q r _ e k⟩

end
end KSTag