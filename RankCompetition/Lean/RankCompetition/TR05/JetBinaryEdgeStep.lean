module

public import RankCompetition.TR05.JetSingleStep
public import RankCompetition.TR05.JetCount

/-!
A binary factor leaves room for all the ordinary centers on the boundary.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.BinaryEdge

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block RankCompetition.TR05.Confluence

variable {d r a b c : ℕ} {n : Fin d → ℕ}

theorem singleton (p : Full n) (S : Finset (Fin d)) : Ordinary (chart p S) 1 := by
  refine ⟨0,?_⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v h
  rw [Growth.assemble_apply,Fintype.sum_unique,tangent_apply] at h
  obtain ⟨hx,hy⟩ := (chart p S).tangent_kernel _ _ _ h
  funext i
  rw [Subsingleton.elim i default]
  exact Prod.ext hx hy

theorem ordinary (p : Full n) (y z w : Fin d) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) (hy : 2 ≤ n y) (hw : n w = 2) (hle : n y ≤ n z) :
    Ordinary (chart p {z,y,w}) (n y) := by
  refine ordinary_step p (i:=z) (S:={y,w}) (by simp [Ne.symm hyz,hzw])
    (by omega) (by simpa using hle) (singleton p _) ?_
  simp [hyw,hw]
  omega

theorem room (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : 2 ≤ r) (he : c+1=a+b)
    (hd : r*(a+(c-1+(b-1)+(2-1))) ≤ a*(c*(b*2))) :
    whole r a+1 ≤ b ∧ r+(whole r a+1)*(c-1+(b-1)+(2-1)-1)+1 ≤ c*(b*2) := by
  let h := c-1+(b-1)+(2-1)
  have hh : a+h=2*c := by unfold h; omega
  change r*(a+h) ≤ _ at hd
  rw [hh,show a*(c*(b*2))=a*b*(2*c) by ring] at hd
  have h₀ : r ≤ a*b := Nat.le_of_mul_le_mul_right hd (by omega)
  have h₁ : whole r a+1 ≤ b := Nat.lt_of_mul_lt_mul_right
    ((last_count (by omega : 0 < a) hr).1.trans_le (h₀.trans_eq (Nat.mul_comm ..)))
  refine ⟨h₁,?_⟩
  have hs : a+(h-1)+1=2*c := by unfold h; omega
  have hp := congrArg (fun t => b*t) hs
  change r+(whole r a+1)*(h-1)+1 ≤ _
  nlinarith only [h₀,Nat.mul_le_mul_right (h-1) h₁,hb,hp]

end RankCompetition.TR05.Jet.BinaryEdge
