module

public import LogRank.SpreadIndependent

/-! Triangle and monotonicity estimates for the entropic distance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

theorem triangle (ht : Binary G) (p q r : Law G) : R p r ≤ R p q + R q r := by
  let m := pair (pair p r) q
  let s (z : (G × G) × G) := z.1.1 + z.1.2
  let a (z : (G × G) × G) := z.1.1 + z.2
  let b (z : (G × G) × G) := z.1.2 + z.2
  have ha : info m a = H (plus p q) := by
    have h := plus_laws (pair p r) q Prod.fst (fun z => z)
    rw [law_id,show law (pair p r) Prod.fst = p from law_fst p (fun _ => r)] at h
    exact congrArg H h
  have hb : info m b = H (plus r q) := by
    have h := plus_laws (pair p r) q Prod.snd (fun z => z)
    have hr : law (pair p r) Prod.snd = r := (law_right p r (fun z => z)).trans (law_id r)
    rw [hr,law_id] at h
    exact congrArg H h
  have hs : info m s = H (plus p r) :=
    congrArg H (law_left (pair p r) q (fun z => z.1+z.2))
  have hm : H q ≤ given m a s := by
    refine le_trans ?_ (condition_more m (J := Prod.fst) a
      (fun _ _ h => congrArg (fun z : G × G => z.1+z.2) h))
    exact ((given_pad (pair p r) q Prod.fst (fun z => z)).trans (info_id q)).ge
  have he (z : (G × G) × G) : a z + b z = s z := by
    unfold a b s
    rw [add_add_add_comm,ht,add_zero]
  have hi : joint m s a ≤ joint m a b := by
    apply info_mono
    intro x y h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    exact Prod.ext (by rw [← he,← he,hx,hy]) hx
  have hj := hi.trans (joint_le m a b)
  rw [ha,hb,plus_comm r q] at hj
  rw [given,hs] at hm
  unfold R
  linarith only [hm,hj]

theorem sum_drop (p q r : Law G) :
    H (plus (plus p q) r) + H q ≤ H (plus p q) + H (plus q r) := by
  let m := pair (pair p q) r
  let t (z : (G × G) × G) := z.1.1 + z.1.2 + z.2
  let a (z : (G × G) × G) := z.1.1
  let b (z : (G × G) × G) := z.2
  have ht : info m t = H (plus (plus p q) r) := by
    have h := plus_laws (pair p q) r (fun z => z.1+z.2) (fun z => z)
    rw [law_id] at h
    exact congrArg H h
  have hi : joint m t (fun z => (a z,b z)) = H m := by
    apply H_inj
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ h
    simp only [t,a,b,Prod.mk.injEq] at h
    obtain ⟨hs,rfl,rfl⟩ := h
    rw [add_left_cancel (add_right_cancel hs)]
  have ha : joint m t a ≤ H (plus q r) + H p := by
    have hs : joint m t a ≤ joint m (fun z => z.1.2 + z.2) a := by
      apply info_mono
      intro x y h
      obtain ⟨hx,hy⟩ := Prod.mk.inj h
      exact Prod.ext (by unfold t; rw [add_assoc,add_assoc]; exact congrArg₂ (· + ·) hy hx) hy
    apply hs.trans
    have hw := joint_le m (fun z => z.1.2+z.2) a
    have hg : law (pair p q) Prod.snd = q := (law_right p q (fun z => z)).trans (law_id q)
    unfold info m a at hw
    rw [plus_laws (pair p q) r Prod.snd (fun z => z),hg,law_id,law_left (pair p q) r Prod.fst,
      show law (pair p q) Prod.fst = p from law_fst p (fun _ => q)] at hw
    exact hw
  have hb : joint m t b ≤ H (plus p q) + H r := by
    have hs : joint m t b ≤ joint m (fun z => z.1.1+z.1.2) b := by
      apply info_mono
      intro x y h
      obtain ⟨hx,hy⟩ := Prod.mk.inj h
      exact Prod.ext (congrArg₂ (· + ·) hx hy) hy
    apply hs.trans
    exact (info_pair (pair p q) r (fun z => z.1+z.2) (fun z => z)).trans
      (congrArg (H (plus p q) + ·) (info_id r)) |>.le
  have hu := submodular m t a b
  rw [ht,hi,show H m = H p + H q + H r by unfold m; rw [H_pair,H_pair]] at hu
  linarith only [hu,ha,hb]

end LogRank.Spread
