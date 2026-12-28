module
public import KhanBounds.NormalizeCore
public import Mathlib.Tactic

@[expose] public section
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section
variable {K : Type} [Field K]

theorem lower_mem_of_monic_extension {V : Space K} {q p : K[X]}
    (hdeg : ∀ v∈V,v.natDegree<q.natDegree) (hp : p∈adjoin V q)
    (hd : p.natDegree<q.natDegree) : p∈V := by
  obtain ⟨v,hv,c,rfl⟩ := split_mem hp
  by_cases hc : c=0
  · simpa [hc] using hv
  · have hs : (c • q).natDegree=q.natDegree := natDegree_smul q hc
    have hp := natDegree_add_eq_right_of_natDegree_lt ((hdeg v hv).trans_eq hs.symm)
    omega

theorem monic_head_of_extension {V : Space K} {q p : K[X]}
    (hdeg : ∀ v∈V,v.natDegree<q.natDegree) (hp : p∈adjoin V q)
    (hq : q.Monic) (hmon : p.Monic) (hd : p.natDegree=q.natDegree) :
    ∃ v∈V,p=q+v := by
  obtain ⟨v,hv,c,rfl⟩ := split_mem hp
  have hc : c≠0 := by intro he; simp [he] at hd; exact (hdeg v hv).ne hd
  have hs : (c • q).natDegree=q.natDegree := natDegree_smul q hc
  have hlt : v.natDegree<(c • q).natDegree := (hdeg v hv).trans_eq hs.symm
  have hLC := leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)
  rw [hmon.leadingCoeff,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,hq.leadingCoeff,mul_one] at hLC
  have hc1 : c=1 := hLC.symm
  exact ⟨v,hv,by rw [hc1,one_smul,add_comm]⟩

theorem all_pivot_degrees_below {V : Space K} {D : Finset ℕ} (hV : Pivots V D)
    {n : ℕ} (hn : 0<n) (hD : ∀ j∈D,j<n) : ∀ v∈V,v.natDegree<n := by
  intro v hv
  by_cases hz : v=0
  · simpa [hz] using hn
  · exact hD _ (hV.mem hv hz)

/-- Exact last readout absorption: the two free readout directions B and D
are absorbed into constants of the original two factors, with the leftover
in W. α≠0 is necessary and is preserved. -/
theorem flag_absorb_terminal_readout {W : Space K} (h1 : (1:K[X])∈W)
    (B D G J L : K[X]) (hG : G∈W) (hJ : J∈W) (hL : L∈W)
    (α ρ γ δ : K) (ha : α≠0) :
    ∃ G'∈W,∃ J'∈W,∃ L'∈W,
      C α*((B+C ρ*D+G)*(D+J))+C γ*B+C δ*D+L =
        C α*((B+C ρ*D+G')*(D+J'))+L' := by
  let v := γ/α
  let u := (δ-γ*ρ)/α
  have hv : α*v=γ := by dsimp [v]; field_simp [ha]
  have hu : α*u=δ-γ*ρ := by dsimp [u]; field_simp [ha]
  have hconst (c:K) : C c∈W := by simpa [smul_eq_C_mul] using W.smul_mem c h1
  have hscale (c:K) {p:K[X]} (hp:p∈W) : C c*p∈W := by rw [←smul_eq_C_mul];exact W.smul_mem c hp
  let G' := G+C u
  let J' := J+C v
  let L' := L-C (α*v)*G-C (α*u)*J-C (α*u*v)
  refine ⟨G',W.add_mem hG (hconst u),J',W.add_mem hJ (hconst v),L',
    W.sub_mem (W.sub_mem (W.sub_mem hL (hscale (α*v) hG)) (hscale (α*u) hJ)) (hconst (α*u*v)),?_⟩
  have hvC : C α*C v = C γ := by rw [←map_mul,hv]
  have huC : C α*C u = C δ-C γ*C ρ := by rw [←map_mul,hu,map_sub,map_mul]
  dsimp [G',J',L']
  simp only [map_mul]
  linear_combination -(B+C ρ*D)*hvC - D*huC


#print axioms lower_mem_of_monic_extension
#print axioms monic_head_of_extension
#print axioms all_pivot_degrees_below
#print axioms flag_absorb_terminal_readout
end
end MF25.SevenFlag
