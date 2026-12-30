module

public import LogRank.ForkBase

/-! Given both pair sums, the two diagonal variables differ by a fixed
translation. Their Ruzsa distance is the self-distance of the sum
of the two independent conditional first summands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork.Source

open scoped Classical
open LogRank.Spread
variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

private theorem translate_right (p : Law G) (v : G) :
    R p (Spread.law p (v + ·)) = R p p := by
  have hs : plus p (Spread.law p (v + ·)) = Spread.law (plus p p) (v + ·) := by
    apply law_ext
    intro f
    simp only [E_law,E_plus,add_left_comm v]
  rw [R,hs,H_inj _ (add_right_injective _),H_inj _ (add_right_injective _)]
  rfl

private theorem fiber_relabel {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A) (F : A → B) (f : B → C) (hf : Function.Injective f) (b : B)
    (hb : 0 < (Spread.law p F).val b) :
    fiber p (fun a => f (F a)) (f b) = fiber p F b := by
  have hl : (Spread.law p (fun a => f (F a))).val (f b) = (Spread.law p F).val b := by
    rw [← law_comp,law_inj hf]
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ hb.ne'
  conv_lhs => rw [← hl,fiber_mul]
  rw [fiber_mul,hf.eq_iff]

def other (z : Four G) := firstSum z + across z

def edgeCost (a b c d : Law G) : ℝ :=
  E (pair (plus a b) (plus c d)) fun z =>
    R (plus (edge a b z.1) (edge c d z.2)) (plus (edge a b z.1) (edge c d z.2))

theorem edgeCost_eq (ht : Binary G) (a b c d : Law G) :
    edgeCost a b c d = bill (trial a b c d) whole across other := by
  let p := trial a b c d
  let f (z : G × G) := (z.1+z.2,z.1)
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simp only [f,Prod.mk.injEq] at h ⊢
    obtain ⟨hxy,rfl⟩ := h
    exact ⟨rfl,add_left_cancel hxy⟩
  have he : diagSum whole across other = fun z : Four G => f (halves z) := by
    funext z
    simp only [diagSum,other,f,halves,whole,add_left_comm (across z),ht (across z),add_zero]
  have hl : Spread.law p halves = pair (plus a b) (plus c d) :=
    law_pair (pair a b) (pair c d) (fun z => z.1+z.2) (fun z => z.1+z.2)
  simp only [edgeCost,bill,he]
  rw [← law_comp (trial a b c d) halves f,E_law]
  change E _ _ = E (Spread.law p halves) _
  rw [hl]
  apply E_eq
  intro z hz
  have hpos : 0 < (Spread.law p halves).val z := hl.symm ▸ hz
  unfold post
  rw [fiber_relabel (trial a b c d) halves f hf z hpos]
  have hv : Spread.law (fiber p halves z) other =
      Spread.law (Spread.law (fiber p halves z) across) (z.1 + ·) := by
    rw [law_comp]
    apply law_ext
    intro g
    rw [E_law,E_law]
    apply E_eq
    intro x hx
    have hy : firstSum x = z.1 := congrArg Prod.fst (fiber_at hpos hx).1
    rw [other,hy]
  rw [hv,translate_right]
  have hpair := pair_fiber (pair a b) (pair c d) (fun z => z.1+z.2)
    (fun z => z.1+z.2) (z := z) hz
  change fiber p halves z = _ at hpair
  rw [hpair]
  have heq := plus_laws (fiber (pair a b) (fun z => z.1+z.2) z.1)
    (fiber (pair c d) (fun z => z.1+z.2) z.2) Prod.fst Prod.fst
  rw [show across = (fun x : Four G => x.1.1+x.2.1) from rfl,heq]
  rfl

end LogRank.Fork.Source
