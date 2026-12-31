import SymSixColours

namespace SymCost
open Finset

abbrev PermSix := Equiv.Perm (Fin 6)

def crossing (σ : PermSix) := (σ 0).val+(σ 1).val+(σ 2).val-3

theorem six_permutation_sum (σ : PermSix) :
    (σ 0).val+(σ 1).val+(σ 2).val+(σ 3).val+(σ 4).val+(σ 5).val=15 := by
  have he := Equiv.sum_comp σ (fun i => i.val)
  simp [Fin.sum_univ_succ] at he
  omega

theorem cross_floor (σ : PermSix) :
    3 ≤ (σ 0).val+(σ 1).val+(σ 2).val := by
  have ha := σ.injective.ne (by decide : (0:Fin 6)≠1)
  have hb := σ.injective.ne (by decide : (0:Fin 6)≠2)
  have hc := σ.injective.ne (by decide : (1:Fin 6)≠2)
  omega

theorem when_straight (σ : PermSix) (h : crossing σ=0) :
    ∃ p q : ThreePerm, p.indices=((σ 0).val,(σ 1).val,(σ 2).val) ∧
      q.indices=((σ 3).val-3,(σ 4).val-3,(σ 5).val-3) := by
  have ha := σ.injective.ne (by decide : (0:Fin 6)≠1)
  have hb := σ.injective.ne (by decide : (0:Fin 6)≠2)
  have hc := σ.injective.ne (by decide : (1:Fin 6)≠2)
  have hd := σ.injective.ne (by decide : (3:Fin 6)≠4)
  have he := σ.injective.ne (by decide : (3:Fin 6)≠5)
  have hf := σ.injective.ne (by decide : (4:Fin 6)≠5)
  have hw := cross_floor σ
  have hu := six_permutation_sum σ
  unfold crossing at h
  have hm : 3 ≤ (σ 3).val ∧ 3 ≤ (σ 4).val ∧ 3 ≤ (σ 5).val := by omega
  obtain ⟨p,hp⟩ := ThreePerm.complete (a:=(σ 0).val) (b:=(σ 1).val) (c:=(σ 2).val)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q,hq⟩ := ThreePerm.complete (a:=(σ 3).val-3) (b:=(σ 4).val-3)
    (c:=(σ 5).val-3) (by omega) (by omega) (by omega) (by omega)
  exact ⟨p,q,hp,hq⟩

theorem when_crossed (σ : PermSix) (h : crossing σ=1)
    (hi : ∀ i : Fin 6, i.val<3 → i.val ≤ (σ i).val ∧ (σ i).val ≤ i.val+1)
    (hj : ∀ i : Fin 6, 3 ≤ i.val → (σ i).val ≤ i.val ∧ i.val ≤ (σ i).val+1) :
    σ=Equiv.swap (2:Fin 6) 3 := by
  have a := hi 0 (by decide)
  have b := hi 1 (by decide)
  have c := hi 2 (by decide)
  have d := hj 3 (by decide)
  have e := hj 4 (by decide)
  have f := hj 5 (by decide)
  have hu := six_permutation_sum σ
  have h₁ := σ.injective.ne (by decide : (0:Fin 6)≠1)
  have h₂ := σ.injective.ne (by decide : (1:Fin 6)≠2)
  have h₃ := σ.injective.ne (by decide : (3:Fin 6)≠4)
  have h₄ := σ.injective.ne (by decide : (4:Fin 6)≠5)
  unfold crossing at h
  have hh : σ 0=0 ∧ σ 1=1 ∧ σ 2=3 ∧ σ 3=2 ∧ σ 4=4 ∧ σ 5=5 := by omega
  ext i
  have hm : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2,Equiv.swap_apply_def]

/-- p and u count omitted positive weights of grades three and one.
    v and q count included negative weights of grades one and three. -/
def Defect (L k p u v q d : ℕ) :=
   10*L+v+q=k+p+u ∧ 3*p+u+v+3*q+2*d=3

variable {L k p u v q d : ℕ}

theorem defect_window (h : Defect L k p u v q d) :
    10*L ≤ k+3 ∧ k ≤ 10*L+3 ∧ k%2=1 := by unfold Defect at h;omega

theorem omissions_three (h : Defect L k p u v q d) (h₁ : k+3=10*L) :
    p=0 ∧ u=3 ∧ v=0 ∧ q=0 ∧ d=0 := by unfold Defect at h;omega

theorem omissions_one (h : Defect L k p u v q d) (h₁ : k+1=10*L) :
    (p=1 ∧ u=0 ∧ v=0 ∧ q=0 ∧ d=0) ∨
    (p=0 ∧ u=2 ∧ v=1 ∧ q=0 ∧ d=0) ∨
    (p=0 ∧ u=1 ∧ v=0 ∧ q=0 ∧ d=1) := by unfold Defect at h;omega

end SymCost
