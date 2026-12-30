module

public import LogRank.DyadInverse

/-! Entropy rules for one or two revealed labels and for an additive
image of two dependent variables. All logarithms are natural. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

theorem atom_le_one (p : Law A) (x : A) : p.val x ≤ 1 :=
  (single_le_sum (fun a _ => nn p a) (mem_univ x)).trans_eq (total p)

theorem entropy_nonneg (p : Law A) : 0 ≤ H p := by
  rw [H_eq,← E_const p 0]
  exact E_le fun a _ => neg_nonneg.mpr (log_nonpos (nn p a) (atom_le_one p a))

theorem info_nonneg (p : Law A) (X : A → B) : 0 ≤ info p X :=
  entropy_nonneg _

theorem info_const (p : Law A) (b : B) : info p (fun _ => b) = 0 := by
  rw [info_E]
  have h : (law p (fun _ => b)).val b = 1 := by simp [law,total]
  simp only [h,log_one,neg_zero,E_const]

theorem given_const (p : Law A) (X : A → C) (b : B) :
    given p X (fun _ => b) = info p X := by
  rw [given,info_const,sub_zero]
  exact info_same p fun _ _ => by simp

theorem info_zero (p : Law A) (X : A → B) (h : info p X = 0)
    {a b : A} (ha : 0 < p.val a) (hb : 0 < p.val b) : X a = X b := by
  have ht (x : A) : 0 ≤ -log ((law p X).val (X x)) :=
    neg_nonneg.mpr (log_nonpos (nn _ _) (atom_le_one _ _))
  rw [info_E] at h
  have he := E_tight (f := fun _ => 0) (g := fun x => -log ((law p X).val (X x)))
    (fun x _ => ht x) ((E_const p _).trans h.symm) a ha
  have hv : (law p X).val (X a) = 1 := by
    rw [← Real.exp_log (law_pos _ _ ha),show log ((law p X).val (X a)) = 0 by
      linarith only [he],Real.exp_zero]
  by_contra hn
  have hl : (law p X).val (X a) + (law p X).val (X b) ≤ 1 := by
    rw [← sum_pair hn]
    exact (sum_le_univ_sum_of_nonneg (nn (law p X))).trans_eq (total _)
  linarith only [hl,hv,law_pos p X hb]

theorem given_twice (p : Law A) (X : A → B) (Y : A → C) (Z : A → D) :
    E (law p X) (fun x => given (fiber p X x) Z Y) =
      given p Z (fun a => (X a,Y a)) := by
  simp only [given,joint,E_sub,conditional]
  have he : joint p X (fun a => (Y a,Z a)) =
      joint p (fun a => (X a,Y a)) Z :=
    info_same p fun _ _ => by simp [and_assoc]
  unfold joint at he
  rw [he]
  ring

variable [AddCommGroup G]

theorem project_bound (p : Law A) (X Y : A → G) (U : AddSubgroup G) :
    info p (fun a => project U (Y a)) + info p X + given p Y X ≤
      info p (fun a => X a + Y a) + info p (fun a => project U (X a)) + info p Y := by
  let L := fun a => (X a+Y a,project U (X a))
  let Z := fun a => project U (Y a)
  have hm : given p Y L ≤ given p Y Z := by
    apply condition_more
    intro a b h
    obtain ⟨hs,he⟩ := Prod.mk.inj h
    have ht := congrArg (project U) hs
    rw [map_add,map_add,he] at ht
    exact add_left_cancel ht
  have h₁ : joint p L Y = joint p X Y := by
    apply info_same
    intro a b
    simp only [L,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hs,_⟩,hy⟩
      rw [hy] at hs
      exact ⟨add_right_cancel hs,hy⟩
    rintro ⟨hx,hy⟩
    simp only [hx,hy,and_self]
  have h₂ : joint p Z Y = info p Y := by
    apply info_same
    intro a b
    exact ⟨fun h => (Prod.mk.inj h).2,fun h => by simp [Z,h]⟩
  have h₃ : info p L ≤ info p (fun a => X a+Y a) + info p (fun a => project U (X a)) :=
    joint_le _ _ _
  change info p Z + info p X + _ ≤ _
  unfold given at hm ⊢
  linarith only [hm,h₁,h₂,h₃]

end LogRank.Dyad
