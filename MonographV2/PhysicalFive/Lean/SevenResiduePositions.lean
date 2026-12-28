import SevenResidueCubic

/-! All three finite marks reduce in a single place. Distinctness is checked
by the first divided difference, including its value on the diagonal. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open BoxCheck.Four Set SevenActual
noncomputable section
set_option maxHeartbeats 900000

theorem finite_disjoint {y x t : ℝ} (hp : Phi y = 0) (hx : finiteTest y x = 0)
    (ht : finiteTest y t = 0) (hne : x ≠ t)
    {u : K} (hr : FRed x u) (hs : FRed t u) (hu : u ∈ ({3,204,231} : Finset K)) : False := by
  have h : (x-t)*(pos1 y+pos2 y*(x+t)+pos3 y*(x^2+x*t+t^2)) = 0 := by
    unfold finiteTest at hx ht
    linear_combination hx-ht
  have e := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have he := ((red_pos1 hp).add ((red_pos2 hp).mul (hr.add hs))).add
    ((red_pos3 hp).mul (((hr.pow 2).add (hr.mul hs)).add (hs.pow 2)))
  apply he.nonzero _ e
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> decide +kernel

def residues : Finset K := {281,97,113}
def scales : Finset K := {70,137,214}

theorem red_position {y x : ℝ} (hp : Phi y = 0) (hx : finiteTest y x⁻¹ = 0) :
    ∃ a ∈ residues, FRed x a := by
  obtain ⟨u,hu,he⟩ := red_finite hp hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  have h {b : K} (hn : u ≠ 0) (heq : (1:K) = b*u) : FRed x b := by
    have h' := he.inv hn
    rw [inv_inv,← one_div,(div_eq_iff hn).mpr heq] at h'
    exact h'
  rcases hu with rfl|rfl|rfl
  · exact ⟨281,by decide,h (by decide) (by decide)⟩
  · exact ⟨97,by decide,h (by decide) (by decide)⟩
  exact ⟨113,by decide,h (by decide) (by decide)⟩

theorem residue_ne_zero {u : K} (h : u ∈ residues) : u ≠ 0 := by
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem residue_reciprocal {u : K} (h : u ∈ residues) :
    u⁻¹ ∈ ({3,204,231} : Finset K) := by
  have ne := residue_ne_zero h
  rw [← one_div]
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at h ⊢
  rw [div_eq_iff ne,div_eq_iff ne,div_eq_iff ne]
  rcases h with rfl|rfl|rfl <;> decide

theorem all_positions (z : Roots) (r : AtRoot z) :
    ∃ k ∈ scales, FRed (cubeScale z.x0) k ∧
      ∃ u : Fin 3 → K, Function.Injective u ∧
        ∀ i, u i ∈ residues ∧ FRed (finitePos z i) (u i) := by
  obtain ⟨k,hk,hr⟩ := red_cube r.hy r.hp
  choose u hu hv using fun i => red_position r.hp (finite_test z r i)
  refine ⟨k,hk,hr,u,?_,fun i => ⟨hu i,hv i⟩⟩
  intro i j h
  by_contra ne
  have h₁ := (hv i).inv (residue_ne_zero (hu i))
  have h₂ := (hv j).inv (residue_ne_zero (hu j))
  rw [h] at h₁
  exact finite_disjoint r.hp (finite_test z r i) (finite_test z r j)
    (fun he => ne (finite_pos_distinct z (inv_injective he))) h₁ h₂ (residue_reciprocal (hu j))

#print axioms finite_disjoint
#print axioms all_positions
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
