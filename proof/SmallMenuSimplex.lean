module
public import MessageDedup
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Set Finset Real
noncomputable section
def simplexWord {s : ℕ} : Option (Fin s) → Word s
  | none => fun _=>false
  | some j => fun i=>decide (i≠j)
def simplexMenu (s : ℕ) : Finset (Word s) := univ.image (@simplexWord s)
theorem simplexWord_inj {s : ℕ} (hs : 2≤s) : Function.Injective (@simplexWord s) := by
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  have neq (i : Fin s) : simplexWord none ≠ simplexWord (some i) := by
    obtain ⟨j,hj⟩:=exists_ne i
    intro h
    simpa [simplexWord,hj] using congrFun h j
  intro a b h
  cases a with
  | none => cases b with
    | none => rfl
    | some i => exact False.elim (neq i h)
  | some i => cases b with
    | none => exact False.elim (neq i h.symm)
    | some j =>
      by_contra! hn
      have ij : i≠j := fun e=>hn (congrArg some e)
      simpa [simplexWord,ij] using congrFun h i

theorem simplex_menu_card {s : ℕ} (hs : 2≤s) : (simplexMenu s).card=s+1 := by
  unfold simplexMenu
  rw [card_image_of_injective _ (simplexWord_inj hs)]
  simp

theorem simplex_contains_box {s : ℕ} (hs : 3≤s) :
    cubeBox s (1/(4*(s:ℝ))) ⊆ menuHull (simplexMenu s) := by
  classical
  intro x hx
  let c:ℝ := 1/(4*(s:ℝ))
  let S:=∑i,x i
  let b := ((s:ℝ)-2-S)/(2*((s:ℝ)-1))
  let q (i : Fin s) := (1-x i)/2-b
  let weights : Option (Fin s) → ℝ := fun u=>u.elim b q
  have hs' : (3:ℝ)≤s := by exact_mod_cast hs
  have hspos : (0:ℝ)<s := by linarith
  have cp : 0<c := by dsimp [c];positivity
  have cs : (s:ℝ)*c=1/4 := by dsimp [c];field_simp
  have den : 0<2*((s:ℝ)-1) := by linarith
  have be : b*(2*((s:ℝ)-1))=(s:ℝ)-2-S := div_mul_cancel₀ _ den.ne'
  have hu (i:Fin s) : x i≤c := (abs_le.mp (hx i)).2
  have hl (i:Fin s) : -c≤x i := (abs_le.mp (hx i)).1
  have su : S≤1/4 := by
    have h:=sum_le_sum (s:=(univ:Finset (Fin s))) (fun i _=>hu i)
    simpa [S,cs] using h
  have sl : -(1/4)≤S := by
    have h:=sum_le_sum (s:=(univ:Finset (Fin s))) (fun i _=>hl i)
    simpa [S,cs] using h
  have bp : 0≤b := div_nonneg (by linarith) den.le
  have qp (i:Fin s) : 0≤q i := by
    have hi:=mul_le_mul_of_nonneg_left (hu i) (show 0≤(s:ℝ)-1 by linarith)
    have g : b ≤ (1-x i)/2 := (div_le_iff₀ den).mpr (by nlinarith only [hi,sl,cs,cp])
    dsimp [q];linarith
  have wpos (u:Option (Fin s)) : 0≤weights u := by cases u with | none =>exact bp | some i=>exact qp i
  have qsum : ∑i,q i=1-b := by
    simp only [q,Finset.sum_sub_distrib,←Finset.sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change ((s:ℝ)-S)/2-s*b=1-b
    nlinarith only [be]
  have total : ∑u,weights u=1 := by
    rw [Fintype.sum_option]
    change b+(∑i,q i)=1
    linarith only [qsum]
  let p (u:Option (Fin s)) := vertex (simplexWord u)
  have elem (u:Option (Fin s)) : p u∈menuHull (simplexMenu s) :=
    subset_convexHull ℝ _ ⟨_,mem_image_of_mem _ (mem_univ u),rfl⟩
  have comb := (convex_convexHull ℝ _).sum_mem (w:=weights) (t:=univ) (fun u _=>wpos u) total (fun u _=>elem u)
  have exactx : (∑u, weights u • p u)=x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_option]
    change b*signBit false + (∑j,q j*signBit (decide (i≠j)))=x i
    have h (j:Fin s) : q j*signBit (decide (i≠j))= q j-(if j=i then 2*q i else 0) := by
      by_cases e : j=i
      · subst j;simp [signBit];ring
      · simp [signBit,e,Ne.symm e]
    rw [Finset.sum_congr rfl (fun j _=>h j),sum_sub_distrib,qsum]
    simp [signBit]
    dsimp only [q];ring
  rwa [exactx] at comb

theorem simplex_beats_half {s : ℕ} (hs : 3≤s) :
    ∃ ht : (simplexMenu s).Nonempty, (simplexMenu s).card=s+1 ∧ sSup (cubeValues (simplexMenu s) ht)<1/2 := by
  have ht : (simplexMenu s).Nonempty := univ_nonempty.image _
  let D := (1-1/(4*(s:ℝ)))/2
  have hsreal : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hpos : 0<1/(4*(s:ℝ)) := by positivity
  have hh : D<1/2 := by dsimp [D];linarith
  refine ⟨ht,simplex_menu_card (by omega),lt_of_le_of_lt ((convex_hull_criterion (by omega) _ ht hh.le).mpr ?_) hh⟩
  have hc : 1-2*D=1/(4*(s:ℝ)) := by dsimp [D];ring
  rw [hc];exact simplex_contains_box hs
#print axioms simplex_beats_half
end
end StructureCompetition.Angular.WeightedCube
