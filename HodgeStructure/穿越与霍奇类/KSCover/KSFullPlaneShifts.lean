import KSFullLinkCore

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter
open KSDeck (Γ V I)

abbrev Δ := Γ × Γ

def labels (a : Δ) : Four → Period := ![a.1.1,a.1.2,a.2.1,a.2.2]

def pack (v : Four → Period) : Δ := ((v 0,v 1),(v 2,v 3))

theorem unpack (a : Δ) : pack (labels a) = a := rfl
theorem release (v : Four → Period) : labels (pack v) = v := by
  funext i
  fin_cases i <;> rfl

theorem plus (a b : Δ) : labels (a+b) = labels a + labels b := by
  funext i
  fin_cases i <;> rfl

def offset (a : Δ) := KSPatch.unpack (embed (labels a))

theorem offsetAdd (a b : Δ) : offset (a+b) = offset a + offset b := by
  rw [offset,offset,offset,plus,embedAdd]
  funext i
  fin_cases i <;> rfl

theorem offsetZero : offset 0 = 0 :=
  left_eq_add.mp ((congrArg offset (add_zero (0:Δ))).symm.trans (offsetAdd 0 0))

def shift (a : Δ) (z : V) := z+offset a

theorem shiftZero (z : V) : shift 0 z = z := by rw [shift,offsetZero,add_zero]

theorem shiftPlus (a b : Δ) (z : V) : shift (a+b) z = shift b (shift a z) := by
  rw [shift,offsetAdd,←add_assoc]; rfl

theorem shiftAnalytic (a : Δ) : ContDiff ℂ ω (shift a) :=
   contDiff_id.add contDiff_const

theorem tangential (a : Γ) (z : V) : shift (0,a) z = KSDeck.shift a z := by
  have u : offset (0,a) = KSDeck.offset a := by
    funext i
    fin_cases i <;> simp [offset,KSPatch.unpack,embed,labels,displacement,KSDeck.offset]
  rw [shift,u];rfl

def sector (m : Γ) (z : V) := shift (m,0) z

def reset (m : Γ) (z : V) := shift (-m,0) z

theorem resetSector (m : Γ) (z : V) : reset m (sector m z) = z := by
  rw [reset,sector,←shiftPlus,show (m,(0:Γ))+(-m,0)=0 by simp,shiftZero]

theorem sectorReset (m : Γ) (z : V) : sector m (reset m z) = z := by
  rw [reset,sector,←shiftPlus,show (-m,(0:Γ))+(m,0)=0 by simp,shiftZero]

theorem transport (a : Δ) (m : Γ) (z : V) :
    shift a (sector m z) = sector (m+a.1) (KSDeck.shift a.2 z) := by
  rw [sector,sector,←tangential,←shiftPlus,←shiftPlus]
  congr 1
  exact Prod.ext (zero_add _).symm ((zero_add _).trans (add_zero _).symm)

theorem translates (a : Δ) (z : V) :
    KSPatch.arrange (shift a z) = KSPatch.arrange z + embed (labels a) := by
  have h : KSPatch.arrange (offset a) = embed (labels a) := KSPatch.packageUnpack _
  rw [shift,←h]
  funext i
  fin_cases i <;> rfl

end
end KSPlane