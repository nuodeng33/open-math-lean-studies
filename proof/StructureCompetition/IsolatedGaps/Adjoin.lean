module

public import StructureCompetition.IsolatedGaps.Scale

/-! Every one-gate extension has the prescribed normal form, and every such choice is realized. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Form (P : Prefix) (B : Reg) (Y Z : ℝ[X]) :=
  ∃ u ∈ B, ∃ v ∈ P.U, ∃ w ∈ B, Z = (Y+u)*(P.T+v)+w

variable {P : Prefix} {B S : Reg} {p q Y Z : ℝ[X]} {h : ℕ}

lemma Base.block (r : Base P B h) (hy : MonicBlock h Y) (hp : p ∈ B) :
    MonicBlock h (Y+p) := by
  have hh := r.steps
  have := r.bound _ hp
  exact add_short hy (by omega)

lemma Base.paired (r : Base P B h) (hy : MonicBlock h Y)
    (hp : p ∈ B) (hq : q ∈ P.U) : MonicBlock (h+3) ((Y+p)*(P.T+q)) :=
  multiply (by have := r.steps;omega) (by decide) (r.block hy hp)
    (add_block P.topBlock (P.head_aligned hq) (by decide))

theorem Base.absorb (r : Base P B h) (hy : MonicBlock h Y)
    (hp : p ∈ B) (hq : q ∈ P.U)
    (hz : Z ∈ augment (augment B Y) ((Y+p)*(P.T+q))) (ht : Z.coeff (4*(h+3)) = 1) :
    Form P B Y Z := by
  have he := top_difference (r.space_bound hy) (by omega : 4*h < 4*(h+3))
    hz ht (r.paired hy hp hq).2
  obtain ⟨w,hw,t,et⟩ := mem_augment.mp he
  have hc : C t ∈ P.U := by
    simpa using mul_C_mem t ((early_le_U P) early_one)
  refine ⟨p,hp,q+C t,P.U.add_mem hq hc,w-t • p,B.sub_mem hw (B.smul_mem _ hp),?_⟩
  rw [smul_eq_C_mul] at et ⊢
  linear_combination -et

theorem Base.from_gate (r : Base P B h) (hy : MonicBlock h Y)
    (hp : p ∈ augment B Y) (hq : q ∈ augment B Y)
    (hz : Z ∈ augment (augment B Y) (p*q)) (hd : Z.natDegree = 4*(h+3))
    (ht : Z.coeff (4*(h+3)) = 1) : Form P B Y Z := by
  have he := high_output (r.space_bound hy) hz (by omega)
  rcases r.pairs hy hp hq (he.symm.trans hd) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨u,hu,v,hv,eq⟩ := r.factor hy hp hq h₁ h₂
    rw [eq] at hz
    exact r.absorb hy hu hv hz ht
  obtain ⟨u,hu,v,hv,eq⟩ := r.factor hy hq hp h₁ h₂
  rw [mul_comm p q,eq] at hz
  exact r.absorb hy hu hv hz ht

lemma last_one {V : Reg} (hs : Program V 1 S) :
    ∃ p ∈ V, ∃ q ∈ V, S = augment V (p*q) := by
  cases hs with
  | gate h hp hq =>
    cases h
    exact ⟨_,hp,_,hq,rfl⟩

theorem Base.extension (r : Base P B h) (hy : MonicBlock h Y)
    (hs : Program (augment B Y) 1 S) (hz : Z ∈ S)
    (hd : Z.natDegree = 4*(h+3)) (ht : Z.coeff (4*(h+3)) = 1) :
    Form P B Y Z ∧ S = augment (augment B Y) Z := by
  obtain ⟨p,hp,q,hq,rfl⟩ := last_one hs
  exact ⟨r.from_gate hy hp hq hz hd ht,readout_state (r.space_bound hy) hz (by omega)⟩

theorem Form.realize (hf : Form P B Y Z) (hi : P.V ≤ B) :
    Program (augment B Y) 1 (augment (augment B Y) Z) := by
  obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := hf
  have h₁ : Y+u ∈ augment B Y := (augment B Y).add_mem (new_mem _ _) (old_mem hu)
  have h₂ : P.T+v ∈ augment B Y := old_mem (hi (P.V.add_mem (T_mem P) (U_le_V P hv)))
  rw [augment_eq (V := augment B Y) (p := (Y+u)*(P.T+v)+w) (q := (Y+u)*(P.T+v))
    (by rw [add_sub_cancel_left];exact old_mem hw)]
  exact Program.start.gate h₁ h₂

end

end StructureCompetition.IsolatedGaps
