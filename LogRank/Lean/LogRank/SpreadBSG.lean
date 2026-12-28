module

public import LogRank.SpreadGlued

/-! The conditional entropic Balog–Szemerédi–Gowers estimate. Compare Green, Additive Combinatorics, Appendix B. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

theorem diag_info (p : Law A) (F : A → I) (u v : A → G) :
    given p u (diagSum F u v) = given p (fun a => (u a,v a)) F -
      given p (fun a => u a+v a) F ∧
    given p v (diagSum F u v) = given p (fun a => (u a,v a)) F -
      given p (fun a => u a+v a) F := by
  have ha : joint p (diagSum F u v) u = joint p F (fun a => (u a,v a)) := by
    apply info_same
    intro a b
    simp only [diagSum,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h,k⟩,e⟩
      rw [e] at k
      exact ⟨h,e,add_left_cancel k⟩
    rintro ⟨h,e,t⟩
    exact ⟨⟨h,congrArg₂ (·+·) e t⟩,e⟩
  have hb : joint p (diagSum F u v) v = joint p F (fun a => (u a,v a)) := by
    apply info_same
    intro a b
    simp only [diagSum,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h,k⟩,e⟩
      rw [e] at k
      exact ⟨h,add_right_cancel k,e⟩
    rintro ⟨h,e,t⟩
    exact ⟨⟨h,congrArg₂ (·+·) e t⟩,t⟩
  have he : info p (diagSum F u v) = joint p F (fun a => u a+v a) := rfl
  unfold given
  rw [ha,hb,he,sub_sub_sub_cancel_right]
  exact ⟨rfl,rfl⟩

def bill (p : Law A) (F : A → I) (u v : A → G) :=
  let Z := diagSum F u v
  E (law p Z) fun z => R (post p Z u z) (post p Z v z)

theorem bsg (ht : Binary G) (p : Law A) (F : A → I) (u v : A → G) :
    bill p F u v ≤ 4 * (given p u F + given p v F + given p (fun a => u a+v a) F) -
      6 * given p (fun a => (u a,v a)) F := by
  let Z := diagSum F u v
  let m := coupled p F u v
  let s (z : Trip I G) := z.2.1+z.2.2
  let z (a : Trip I G) := a.1.1
  have hl : bill p F u v = 2 * given m s Prod.fst - given p u Z - given p v Z := by
    simp only [bill,R,E_sub,E_mul,copy_plus,post_entropy]
    rfl
  have hc : given m s Prod.fst ≤ given m s z :=
    condition_more m s fun _ _ h => congrArg Prod.fst h
  have hg : joint m z s + H m + 2 * info p F ≤ 2 * (joint p F u + joint p F v) :=
    glued ht p F u v
  have hm : H m = info p Z + (given p u Z + given p v Z) :=
    copy_entropy p Z u v
  have hz : info m z = info p F := base_info p F u v
  have he : info p Z = joint p F (fun a => u a+v a) := rfl
  have hq := diag_info p F u v
  change given p u Z = _ ∧ given p v Z = _ at hq
  unfold given at hl hc hm hq ⊢
  linarith only [hl,hc,hg,hm,hz,he,hq.1,hq.2]

end LogRank.Spread
