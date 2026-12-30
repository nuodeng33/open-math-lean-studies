import KSFinalHlRestriction

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

/-- Internal vertices along the two arms of a branch through the root. -/
def leftEnd (r e : ℕ) : Key (r+2) :=
  ⟨⟨r+1-e,by omega⟩,⟨0,by positivity⟩⟩

def rightEnd (r e : ℕ) (hl : r+1<e) (hh : e≤2*r+1) : Key (r+2) :=
  ⟨⟨e-(r+1),by omega⟩,⟨1,one_lt_pow₀ (n:=e-(r+1)) (by decide) (by omega)⟩⟩

def road (r e : ℕ) : Key (r+2) :=
  if hl : r+1<e then
    if hh : e≤2*r+1 then rightEnd r e hl hh else leftEnd r 0
  else leftEnd r e

def pathIndex {r : ℕ} (i : Key (r+2)) :=
  if i.2.val%2=0 then r+1-i.1.val else r+1+i.1.val

theorem path_index (r e : ℕ) (hh : e≤2*r+1) : pathIndex (road r e)=e := by
  by_cases hl : r+1<e
  · rw [road,dite_eq_left hl,dite_eq_left hh]
    change (if (1:ℕ)%2=0 then r+1-(e-(r+1)) else r+1+(e-(r+1)))=e
    norm_num
    omega
  rw [road,dite_eq_right hl]
  simp [pathIndex,leftEnd]
  omega

theorem road_up (r e : ℕ) (h : e<r+1) : Up (road r (e+1)) (road r e) := by
  have h1 : ¬r+1<e := by omega
  have h2 : ¬r+1<e+1 := by omega
  rw [road,dite_eq_right h2,road,dite_eq_right h1]
  simp [Up,leftEnd]
  omega

theorem road_down (r e : ℕ) (hl : r+1≤e) (hh : e≤2*r) : Up (road r e) (road r (e+1)) := by
  have h1 : r+1<e+1 := by omega
  have h2 : e+1≤2*r+1 := by omega
  by_cases he : r+1<e
  · have hp : (1:ℕ)<2^(e-(r+1)) := one_lt_pow₀ (by decide) (by omega)
    rw [road,dite_eq_left he,dite_eq_left (show e≤2*r+1 by omega),road,
      dite_eq_left h1,dite_eq_left h2]
    simp [Up,rightEnd,Nat.mod_eq_of_lt hp]
    omega
  have ht : e=r+1 := by omega
  subst e
  rw [road,dite_eq_right he,road,dite_eq_left h1,dite_eq_left h2]
  simp [rightEnd,leftEnd,Up,Nat.mod_one]

theorem road_link (r e : ℕ) (he : e<2*r+1) :
    Up (road r e) (road r (e+1)) ∨ Up (road r (e+1)) (road r e) := by
  rcases lt_or_ge e (r+1) with h|h
  · exact .inr (road_up r e h)
  exact .inl (road_down r e h (by omega))

end Helly
end
end KSFinal
