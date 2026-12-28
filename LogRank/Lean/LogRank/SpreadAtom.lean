module

public import LogRank.SpreadSupport

/-! Selecting a large support on a translate of a flat set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem law_witness {p : Law A} {f : A → B} {b : B} (h : 0 < (law p f).val b) :
    ∃ a, 0 < p.val a ∧ f a = b := by
  by_contra! hn
  apply h.not_ge
  apply sum_nonpos
  intro a _
  split
  next he => exact le_of_not_gt fun ha => hn a ha he
  exact le_rfl

variable [AddCommGroup G]

def piece (p q : Law G) (t : G) := (supp p).filter fun x => x + t ∈ supp q

@[simp] theorem mem_piece {p q : Law G} {x t : G} :
    x ∈ piece p q t ↔ x ∈ supp p ∧ x+t ∈ supp q := mem_filter

theorem edge_supported (ht : Binary G) {p q : Law G} {t : G}
    (h : 0 < (plus p q).val t) : supp (edge p q t) ⊆ piece p q t := by
  intro x hx
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := law_witness (f := Prod.fst)
    (p := fiber (pair p q) (fun z => z.1+z.2) t) (mem_supp.mp hx)
  obtain ⟨he,hp⟩ := fiber_at (p := pair p q) (F := fun z => z.1+z.2) h ha
  have h₁ := pos_of_mul_pos_left (show 0 < p.val a * q.val b from hp) (nn q b)
  have h₂ := pos_of_mul_pos_right (show 0 < p.val a * q.val b from hp) (nn p a)
  change a+b = t at he
  exact mem_piece.mpr ⟨mem_supp.mpr h₁,by rw [(flip_eq ht).mp he]; exact mem_supp.mpr h₂⟩

theorem large_atom (ht : Binary G) (p q : Law G) :
    ∃ t, 0 < (plus p q).val t ∧ (piece p q t).Nonempty ∧
      1 ≤ exp (R p q) * (plus p q).val t * (piece p q t).card := by
  let m := plus p q
  obtain ⟨t,hpos,h⟩ := E_attain m (fun t => H (edge p q t) + log (m.val t))
  have hc : E m (fun t => log (m.val t)) = -H m := by
    simp [E,H,Moment.entropy]
  have hs := edge_supported ht (p := p) (q := q) hpos
  have hne := (supp_ne _).mono hs
  refine ⟨t,hpos,hne,?_⟩
  rw [E_add,hc] at h
  have hlog : 0 ≤ R p q + log (m.val t) + log ((piece p q t).card:ℝ) := by
    have he : E m (fun t => H (edge p q t)) = H p + H q - H m := edge_entropy _ _
    change 0 ≤ 2 * H m - H p - H q + _ + _
    linarith only [h,he,entropy_supp _ hs]
  have hk := Real.exp_le_exp.mpr hlog
  rw [exp_zero,exp_add,exp_add,exp_log hpos,exp_log (by
    exact_mod_cast card_pos.mpr hne : 0 < ((piece p q t).card:ℝ))] at hk
  exact hk

end LogRank.Spread
