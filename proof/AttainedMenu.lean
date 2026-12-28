module
public import FiniteMenus
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
noncomputable section
/-- The original maximum in (P) is achieved for every nonempty menu, including
nonoptimal menus; the signed supporting vector yields an actual input and weights. -/
theorem attained_menu_loss {s : ℕ} (hs:0<s) (T:Finset (Word s)) (ht:T.Nonempty) :
    IsGreatest (cubeValues T ht) (sSup (cubeValues T ht)) := by
  obtain ⟨z,hunit,eq⟩ := (signed_support_minimum hs T ht).1
  let w (i:Fin s):=|z i|
  let σ (i:Fin s):=decide (0≤z i)
  have hrec : (fun i=>w i * signBit (σ i)) = z := by
    funext i
    by_cases hi:0≤z i
    · simp [w,σ,signBit,hi,abs_of_nonneg hi]
    · simp [w,σ,signBit,hi,abs_of_neg (lt_of_not_ge hi)]
  have hsum : ∑i,w i=1 := hunit
  obtain ⟨τ,hτ,he⟩:=exists_mem_eq_inf' ht (disagreement w σ)
  have hc := loss_complement w σ τ
  rw [hrec,hsum] at hc
  have htmax := le_sup' (s:=T) (f:=cutValue z) hτ
  change T.sup' ht (cutValue z) = 1-2*sSup (cubeValues T ht) at eq
  rw [eq] at htmax
  have hmem : T.inf' ht (disagreement w σ)∈cubeValues T ht :=
    ⟨σ,w,fun _ => abs_nonneg _,hsum,rfl⟩
  have hbound := le_csSup (cubeValues_bdd _ _) hmem
  have heq : sSup (cubeValues T ht)=T.inf' ht (disagreement w σ) := by linarith
  exact ⟨heq.symm ▸ hmem,fun _ hx=>le_csSup (cubeValues_bdd _ _) hx⟩
end
end StructureCompetition.Angular.WeightedCube
