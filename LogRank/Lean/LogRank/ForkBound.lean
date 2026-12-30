module

public import LogRank.ForkBase
public import LogRank.ForkBasics

/-! Entropy lost in a sum is concave in the first law. Approximate the
other summand by a law of zero self-distance before averaging. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open scoped Classical
open LogRank.Spread

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

theorem loss_mix (X : Source G I) (v : Law G) :
    E X.law (fun i => Fork.loss (X.val i) v) ≤ Fork.loss X.avg v := by
  let d := draw X.law X.val
  let m := pair d v
  let t (z : (I × G) × G) := z.1.2 + z.2
  let i (z : (I × G) × G) := z.1.1
  let x (z : (I × G) × G) := z.1.2
  have ht : info m t = H (plus X.avg v) := by
    have h := plus_laws d v Prod.snd (fun z => z)
    rw [show law d Prod.snd = X.avg from law_snd X.law X.val,law_id] at h
    exact congrArg H h
  have hix : joint m t (fun z => (i z,x z)) = H m := by
    apply H_inj
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩ h
    simp only [t,i,x,Prod.mk.injEq] at h
    obtain ⟨hs,rfl,rfl⟩ := h
    rw [add_left_cancel hs]
  have hi : joint m t i = H X.law + E X.law (fun a => H (plus (X.val a) v)) := by
    have he : law m (fun z => (i z,t z)) =
        draw X.law (fun a => plus (X.val a) v) := by
      apply law_ext
      intro w
      simp only [m,d,i,t,E_law,E_pair,E_draw,E_plus]
    rw [joint_comm,joint,info,he,H_draw]
  have hx : joint m t x = H X.avg + H v := by
    have he : law m (fun z => (t z,x z)) =
        law (pair X.avg v) (fun z => (z.1 + z.2,z.1)) := by
      apply law_ext
      intro w
      simp only [m,d,t,x,Source.avg,E_law,E_pair,E_draw,E_mix]
    rw [joint,info,he]
    exact joint_sum X.avg v
  have hu := submodular m t i x
  rw [ht,hix,hi,hx,show H m = H X.law + E X.law (fun a => H (X.val a)) + H v by
    unfold m d; rw [H_pair,H_draw]] at hu
  simp only [Fork.loss,E_sub,E_add,E_const]
  linarith only [hu]

private theorem change_law (u p q : Law G) :
    Fork.loss u p ≤ Fork.loss u q + (H (plus p q) - H q) := by
  have h := H_plus_left (plus u q) p
  rw [plus_assoc,plus_comm q p,← plus_assoc] at h
  unfold Fork.loss
  linarith only [h,sum_drop u p q]

private theorem one_law (ht : Binary G) (X : Source G I) (b a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ v : Law G, R v v = 0 → a*(Fork.loss X.avg v-b) ≤ H v-b) (p : Law G) :
    a*(E X.law (fun i => Fork.loss (X.val i) p)-b) ≤ H p-b + 257*a*R p p := by
  obtain ⟨q,hq,hd⟩ := Spread.inverse ht p
  have h := E_le (p := X.law) (f := fun i => Fork.loss (X.val i) p)
    (g := fun i => Fork.loss (X.val i) q + (H (plus p q)-H q))
    (fun i _ => change_law (X.val i) p q)
  rw [E_add,E_const] at h
  have h₀ := zero_le_one.trans ha
  have hp := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (H_plus_left p q))
  have hm := mul_le_mul_of_nonneg_left (h.trans (add_le_add_left (loss_mix X q) _)) h₀
  have hd' := mul_le_mul_of_nonneg_left hd h₀
  rw [R] at hd'
  linarith only [hm,hs q hq,hd',hp,H_plus_right p q]

theorem inverse_bound_sharp (ht : Binary G) (X : Source G I) (b a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ v : Law G, R v v = 0 → a*(Fork.loss X.avg v-b) ≤ H v-b) :
    a*(X.d-b) ≤ X.h-b + 257*a*X.self := by
  have h := E_le (p := X.law)
    (f := fun j => a*(E X.law (fun i => Fork.loss (X.val i) (X.val j))-b))
    (g := fun j => H (X.val j)-b + 257*a*R (X.val j) (X.val j))
    (fun j _ => one_law ht X b a ha hs (X.val j))
  rw [E_mul,E_sub,E_const,E_add,E_sub,E_const,E_mul,E_swap] at h
  rw [X.d_eq]
  exact h

theorem inverse_bound (ht : Binary G) (X : Source G I) (b a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ v : Law G, R v v = 0 → a*(Fork.loss X.avg v-b) ≤ H v-b) :
    a*(X.d-b) ≤ X.h-b + (257*a+257)*X.self := by
  have hn : 0 ≤ X.self := by
    rw [← E_const X.law 0]
    exact E_le fun i _ => R_nonneg (X.val i) (X.val i)
  linarith only [inverse_bound_sharp ht X b a ha hs,hn]

end LogRank.Fork
