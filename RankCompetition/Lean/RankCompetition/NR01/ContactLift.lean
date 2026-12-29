module

public import RankCompetition.NR01.ContactCharges
public import RankCompetition.NR01.ShadowSplitCount
public import RankCompetition.NR01.ShadowHidden

/-! A pressure bound charged to unselected and singular lift vertices.
This bound works with the actual lift before a generic perturbation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Module
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {V : Submodule ℝ (Fin r → ℝ)}

def rows (p : Pair n r) (i : Fin n) := p.U i.rev

def requests (U : Fin n → Fin r → ℝ) : Finset (Fin n × Bool) :=
  univ.filter fun a => ∃ k, request U a.1 a.2 k

def corner (e : Fin n) (d : Bool) := if d then e+1+1 else e-1

theorem corner_injective (d : Bool) : Function.Injective (fun e : Fin n => corner e d) := by
  intro i j h
  cases d
  · exact sub_left_inj.mp h
  exact add_right_cancel (add_right_cancel h)

theorem corner_zero (hn : 3 ≤ n) (e : Fin n) (d : Bool) :
    slack n (go e d) (corner e d) = 0 ∧ slack n (go (go e d) d) (corner e d) = 0 := by
  cases d
  · exact ⟨(zero_at hn).mpr (.inl rfl),(zero_at hn).mpr (.inr (sub_add_cancel _ _).symm)⟩
  exact ⟨(zero_at hn).mpr (.inr rfl),(zero_at hn).mpr (.inl rfl)⟩

omit [NeZero n] in
theorem row_nonnegative (p : Pair n r) (i : Fin n) (k : Fin r) : 0 ≤ rows p i k := p.u_nn _ _

omit [NeZero n] in
theorem eval (p : Pair n r) (x : Fin r → ℝ) (i : Fin n) :
    reading (rows p) x i = p.image x i.rev := by
  rw [p.image_apply]
  rfl

variable {f : Fin n ↪ Points (normal p V) p.base}

theorem on_mark (hf : Selected p V f) (j : Fin n) :
    reading (rows p) (f j).val = fun i => slack n i j := by
  funext i
  rw [eval,hf j,Gon.column,← Gon.rev_entry,Fin.rev_rev]

theorem on_lift (hn : 7 ≤ n) (h : Side p V) (x : Points (normal p V) p.base) :
    Profile (reading (rows p) x.val) := by
  obtain ⟨hm,hm',hx⟩ := (h.feasible (by omega) _).mp x.property.1
  refine ⟨hn,fun i => sum_nonneg fun k _ => mul_nonneg (p.u_nn _ _) (hx k),?_⟩
  intro i
  have he := trace_hull (by omega : 3 ≤ n) i (z:=p.image x.val) (h.hi hm)
  change Gon.mass n (p.image x.val) = 1 at hm'
  rw [hm',mul_one] at he
  rw [eval,eval,eval,mass,radius]
  linarith

theorem forced_zero (hf : Selected p V f) {i j : Fin n} {k : Fin r}
    (hz : slack n i j = 0) (hk : 0 < rows p i k) : k ∈ active (f j).val := by
  have he : ∑ l, rows p i l * (f j).val l = 0 :=
    (congrFun (on_mark hf j) i).trans hz
  have hx := (sum_eq_zero_iff_of_nonneg
    (fun l (_ : l ∈ (univ : Finset (Fin r))) =>
      mul_nonneg (row_nonnegative p i l) ((f j).property.1.2 l))).mp he k (mem_univ _)
  exact mem_active.mpr ((mul_eq_zero.mp hx).resolve_left hk.ne')

theorem charged (hn : 7 ≤ n) (h : Side p V) (hf : Selected p V f)
    {e : Fin n} {d : Bool} {k : Fin r} (hr : request (rows p) e d k)
    (hb : BasisSet (normal p V) (active (f (corner e d)).val)) :
    ∃ x : Points (normal p V) p.base, x ∉ univ.image f ∧ charge (rows p) x.val e d := by
  have h₃ : 3 ≤ n := by omega
  obtain ⟨ha,ha'⟩ := corner_zero h₃ e d
  have ⟨_,hk,hk',_⟩ := hr
  obtain ⟨x,hx,he⟩ := one_pivot (h.no_ray h₃) hb (forced_zero hf ha hk)
  have h0 : 0 < x.val k :=
    (x.property.1.2 _).lt_of_ne (fun ee => hx (mem_active.mpr ee.symm))
  have hs (i) (hi : slack n i (corner e d) = 0) (hl : 0 < rows p i k) :
      signal (rows p) x.val i k := by
    refine ⟨hl,h0,?_⟩
    intro l hl' hpos
    by_contra ne
    exact hpos.ne' (mem_active.mp (he (mem_erase.mpr ⟨ne,forced_zero hf hi hl'⟩)))
  have ht : charge (rows p) x.val e d :=
    ⟨k,hr,hs _ ha hk,hs _ ha' ((mul_nonneg ((zero_le_one : (0:ℝ) ≤ 1).trans
      (radius_ge hn)) hk.le).trans_lt hk')⟩
  refine ⟨x,?_,ht⟩
  intro hw
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  exact ht.hidden (row_nonnegative p) ((f j).property.1.2) (on_lift hn h _) j (on_mark hf j)

theorem request_bound (hn : 7 ≤ n) (h : Side p V) :
    (requests (rows p)).card ≤
      3 * (Fintype.card (Points (normal p V) p.base) - n) +
      2 * (singular (normal p V) p.base).card := by
  obtain ⟨f,hf⟩ := h.selected (by omega)
  let T := requests (rows p)
  let x (a : Fin n × Bool) := f (corner a.1 a.2)
  let I := singular (normal p V) p.base
  let A := T.filter fun a => x a ∈ I
  let B := T.filter fun a => x a ∉ I
  let W := (univ.image f)ᶜ
  have hb : B.card ≤ 3 * W.card := by
    refine total_charges (U:=rows p) (X:=fun z : Points (normal p V) p.base => z.val)
      (row_nonnegative p) (fun z _ => z.property.1.2) (fun z _ => on_lift hn h z) ?_
    intro a ha
    obtain ⟨ht,hx⟩ := mem_filter.mp ha
    obtain ⟨k,hk⟩ := (mem_filter.mp ht).2
    have hh : BasisSet (normal p V) (active (x a).val) :=
      by_contra fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
    obtain ⟨z,hz,he⟩ := charged hn h hf hk hh
    exact ⟨z,mem_compl.mpr hz,he⟩
  have ha : A.card ≤ 2 * I.card := by
    let g (a : Fin n × Bool) := (x a,a.2)
    have hi : Function.Injective g := by
      rintro ⟨i,d⟩ ⟨j,c⟩ he
      have hc : d = c := congrArg Prod.snd he
      subst c
      have hh := f.injective (congrArg Prod.fst he : f (corner i d) = f (corner j d))
      exact congrArg (fun z => (z,d)) (corner_injective d hh)
    have hs : A.image g ⊆ I ×ˢ (univ : Finset Bool) := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨(mem_filter.mp ha).2,mem_univ _⟩
    have hh := card_le_card hs
    rw [card_image_of_injective A hi,card_product,card_univ,Fintype.card_bool,mul_comm] at hh
    exact hh
  have hw : W.card = Fintype.card (Points (normal p V) p.base) - n := by
    rw [show W = (univ.image f)ᶜ from rfl,card_compl,card_image_of_injective _ f.injective,
      card_univ,Fintype.card_fin]
  rw [hw] at hb
  have he : A.card + B.card = T.card := card_filter_add_card_filter_not (s:=T) (fun a => x a ∈ I)
  change T.card ≤ _ + 2 * I.card
  omega

end RankCompetition.NR01.ContactTrace
