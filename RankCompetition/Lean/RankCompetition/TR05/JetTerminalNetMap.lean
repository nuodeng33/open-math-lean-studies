module

public import RankCompetition.TR05.JetTerminalNetView
public import RankCompetition.TR05.JetTerminalTrack
public import RankCompetition.TR05.JetTerminalCorners

/-!
Transport the auxiliary columns into their respective spatial grids.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net

variable (F : Finset I) (z : Seed A B)

def send (N : ℕ) : Board (↥F) A N →ₗ[ℝ] I → Grid A B where
  toFun x j := if h : j∈F then carry z N (x ⟨j,h⟩) else 0
  map_add' := by
    intro x y
    funext j
    by_cases h : j∈F <;> simp [h]
  map_smul' := by
    intro c x
    funext j
    by_cases h : j∈F <;> simp [h]

def broadcast : Grid A B →ₗ[ℝ] I → Grid A B where
  toFun x j := if j∈F then x else 0
  map_add' := by intro x y; funext j; by_cases h : j∈F <;> simp [h]
  map_smul' := by intro c x; funext j; by_cases h : j∈F <;> simp [h]

theorem send_all (x : Aux A N) :
    send F z N (fun _ => x) = broadcast F (carry z N x) := by
  funext l
  by_cases hl : l ∈ F <;> simp [send,broadcast,hl]

theorem send_one (s : ↥F) (x : Aux A N) :
    send F z N (Pi.single s x) = place s.val (carry z N x) := by
  funext l
  by_cases hl : l=s.val
  · subst l
    simp [send,s.property,place]
  by_cases ht : l∈F
  · have hn : (⟨l,ht⟩ : ↥F) ≠ s := fun e => hl (congrArg Subtype.val e)
    simp [send,ht,place,hn,hl]
  simp [send,ht,place,hl]

theorem send_list {p : ℕ} (hp : p<N) :
    carry z N (list N z p) = bandSum (mainCell z) p := by
  funext c
  simp only [carry,LinearMap.coe_mk,AddHom.coe_mk,list,bandSum,Finset.sum_apply,mainCell,outer]
  let f (m : ℕ) := (if m ≤ p then upto (dx z) (p-m) c.1 else 0) * upto (dy z) m c.2
  change (∑ m : Fin N, f m.val) = _
  rw [Fin.sum_univ_eq_sum_range f N]
  conv_rhs => rw [← Finset.sum_range_reflect]
  rw [← sum_subset (s₁:=range (p+1)) (s₂:=range N) (range_mono hp)
    (f:=f) (by intro m _ hm; simp only [mem_range] at hm; simp [f,show ¬m≤p by omega])]
  apply sum_congr rfl
  intro m hm
  have := mem_range.mp hm
  simp [f,show m≤p by omega,show p-(p-m)=m by omega]

end Net

end Terminal

end RankCompetition.TR05.Jet
