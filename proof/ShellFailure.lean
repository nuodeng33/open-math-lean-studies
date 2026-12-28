module
public import ShellGeometry
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped BigOperators Classical
variable {s r m : ℕ}
noncomputable section
def localRow (q : Finset (RowIndex m s)) (t : namedRows q → shell s r) :
    (j : RowIndex m s) → j∈q → ((Fin s → ℝ) →ₗ[ℝ] ℝ)
  | .inl j,hj => srcRow (t ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).val
  | .inr j,_ => boxRow j

theorem localRow_of_sample (X : Fin m → shell s r) (q : Finset (RowIndex m s))
    (j : RowIndex m s) (hj : j∈q) :
    localRow q (fun i=>X i.val) j hj=fullRows X j := by cases j <;> rfl

def rowWitness (q : Finset (RowIndex m s)) (t : namedRows q → shell s r) : Option (ShellNormal s) :=
  if h : ∃a : ShellNormal s, ∀ j (hj : j∈q),localRow q t j hj a.val=rowBound j
  then some h.choose else none

def failedSamples (s r m : ℕ) : Finset (Fin m → shell s r) :=
  Finset.univ.filter fun X => (fun _ : Fin s => (r:ℝ)/s) ∉ shellHull X

theorem fail_covered (hs : 0<s) (hm : 0<m) :
    failedSamples s r m ⊆ (((Finset.univ : Finset (RowIndex m s)).powersetCard (s-1)).biUnion
      fun q => certAccepts q (rowWitness (r:=r) q)) := by
  classical
  intro X hX
  have hx : (fun _: Fin s => (r:ℝ)/s) ∉ shellHull X := (mem_filter.mp hX).2
  obtain ⟨a,q,hq,ha,hactive,hu⟩:=hullFailure_active hs hm X hx
  let t : namedRows q → shell s r := fun i=>X i.val
  have hex : ∃v:ShellNormal s,∀j (hj:j∈q), localRow q t j hj v.val=rowBound j :=
    ⟨a,by intro j hj; rw [localRow_of_sample];exact hactive j hj⟩
  have heq : hex.choose.val=a.val := by
    apply hu
    · rw [zeroRow_apply]; exact hex.choose.property.1
    · intro j hj;rw [←localRow_of_sample X q j hj];exact hex.choose_spec j hj
  refine mem_biUnion.mpr ⟨q,mem_powersetCard.mpr ⟨subset_univ _,hq⟩,?_⟩
  apply mem_filter.mpr ⟨mem_univ X,?_⟩
  intro j
  change X j.val ∈ (rowWitness q t).elim ∅ (shellAccepts (r:=r))
  rw [rowWitness,dite_eq_left hex]
  change X j.val ∈ (shell s r).attach.filter (fun S=> (∑i∈S.val,hex.choose.val i) ≤0)
  rw [heq]
  exact mem_filter.mpr ⟨mem_attach _ _,((shellPoly_criteria X a.val).mp ha).2.1 j.val⟩

/-- Original (6): probability under independent uniform size-r shell sampling.
The full product count is divided by its actual cardinality; both inequalities
include the prescribed J, M, the binomial factor, and strict exp(-10s). -/
theorem simultaneous_shell_bound {s r : ℕ} (hr : 0<r) (hrs : 2*r≤s) :
    let δ:=shellDelta s r
    let m:=shellJ δ*s
    let bound:=((m+2*s).choose (s-1):ℝ)*(1-δ)^(m-s+1)
    ((failedSamples s r m).card:ℝ)/((shell s r).card:ℝ)^m ≤ bound ∧ bound< Real.exp (-10*s) := by
  classical
  let δ:=shellDelta s r
  let m:=shellJ δ*s
  have hs : 0<s := by omega
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hδ : 0<δ := by dsimp [δ,shellDelta];positivity
  have hd : δ<1 := by
    dsimp [δ,shellDelta];apply (div_lt_iff₀ (by positivity)).mpr
    have h: (2:ℝ)*r≤s := by exact_mod_cast hrs
    linarith
  have hA : 1<8/δ := (lt_div_iff₀ hδ).mpr (by linarith)
  have hJ : 0<shellJ δ := Nat.ceil_pos.mpr (mul_pos (by linarith) (Real.log_pos hA))
  have hm : s≤m := Nat.le_mul_of_pos_left _ hJ
  constructor
  · have hu := shell_certificate_union (m:=m) hr hrs (fun q=> rowWitness (r:=r) q)
    change ((failedSamples s r m).card:ℝ)/((shell s r).card:ℝ)^m ≤ _
    rw [←show m-(s-1)=m-s+1 by omega]
    apply le_trans _ hu
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (fail_covered (r:=r) hs (hs.trans_le hm))
  · exact shell_failure_constant hr hrs
end
end StructureCompetition.Angular.WeightedCube
