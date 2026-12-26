module

public import RankCompetition.NR01.TransferDense

/-! A family above three quarters of the binary rank bound.
A linear test vanishing on enough of one coordinate hyperplane
is determined everywhere by its value at a single outside point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts.Cube

variable {I V : Type*} [Fintype I] {F : V → I → ℝ} {W U : Finset V}

structure Large (F : V → I → ℝ) (W : Finset V) : Prop where
  nn : ∀ x ∈ W, ∀ i, 0 ≤ F x i
  nz : ∀ x ∈ W, F x ≠ 0
  split : splittable F W
  count : 3 * 2 ^ dim F W < 8 * W.card

def hit (F : V → I → ℝ) (W : Finset V) (i : I) := W.filter fun x => F x i ≠ 0

variable {i j : I}

omit [Fintype I] in
lemma mem_hit {x : V} : x ∈ hit F W i ↔ x ∈ W ∧ F x i ≠ 0 := mem_filter

omit [Fintype I] in
lemma hit_live (h : live F W i) : (hit F W i).Nonempty := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨_,mem_hit.mpr ⟨hx,h⟩⟩

omit [Fintype I] in
lemma Large.ne (h : Large F W) : W.Nonempty := by
  have := h.count
  exact card_pos.mp (by omega)

lemma Large.half (h : Large F W) (hu : U ⊆ W) (hd : dim F U < dim F W) :
    4*U.card ≤ 2^dim F W := by
  have hb := binary (h.split.sub hu) (fun _ hx => h.nz _ (hu hx))
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [pow_succ] at ht
  omega

lemma Large.wide (h : Large F W) (hi : live F W i) :
    2^dim F W < 8*(hit F W i).card := by
  have hl := h.half (U := emptyAt F W i) (filter_subset _ _) hi.less
  have hq : (emptyAt F W i).card + (hit F W i).card = W.card :=
    card_filter_add_card_filter_not (fun x => F x i = 0)
  have := h.count
  omega

lemma zero_less (g : Module.Dual ℝ (I → ℝ))
    (hg : ∃ x ∈ W, g (F x) ≠ 0) :
    dim F (W.filter fun x => g (F x) = 0) < dim F W := by
  obtain ⟨x,hx,hg⟩ := hg
  have hu : hull F (W.filter fun x => g (F x) = 0) ≤ g.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (mem_filter.mp hy).2
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (fun _ hz => (mem_filter.mp hz).1)))
    (fun hh => hg (hu (hh (mem_hull hx))))

lemma Large.pin (h : Large F W) (hi : live F W i)
    (hu : U ⊆ emptyAt F W i) (hw : 2^dim F W < 8*U.card)
    (g : Module.Dual ℝ (I → ℝ)) (hg : ∀ x ∈ U, g (F x) = 0) :
    ∃ c : ℝ, ∀ x ∈ W, g (F x) = c * F x i := by
  obtain ⟨x,hx,hi⟩ := hi
  let c := g (F x) / F x i
  let t := g - c • LinearMap.proj i
  have he (z) : t (F z) = g (F z) - c * F z i := rfl
  refine ⟨c,?_⟩
  by_contra! hc
  obtain ⟨z,hz,hc⟩ := hc
  let A := W.filter fun y => t (F y) = 0
  have ha : dim F A < dim F W :=
    zero_less t ⟨z,hz,by rw [he];exact sub_ne_zero.mpr hc⟩
  have hi' : live F A i :=
    ⟨x, mem_filter.mpr ⟨hx,by rw [he,show c*F x i = g (F x) from div_mul_cancel₀ _ hi,sub_self]⟩,hi⟩
  have hs : U ⊆ emptyAt F A i := by
    intro y hy
    obtain ⟨hy',hr⟩ := mem_filter.mp (hu hy)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy',by rw [he,hg _ hy,hr,mul_zero,sub_zero]⟩,hr⟩
  have hd := (dim_mono F hs).trans_lt hi'.less
  have hl := h.split.sub (hu.trans (filter_subset _ _))
  have hh := binary hl (fun _ hy => h.nz _ (mem_filter.mp (hu hy)).1)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show dim F U + 2 ≤ dim F W by omega)
  rw [pow_add] at hp
  omega

end RankCompetition.NR01.Transfer.SpanCuts.Cube
