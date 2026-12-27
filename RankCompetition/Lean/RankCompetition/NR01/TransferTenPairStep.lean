module

public import RankCompetition.NR01.TransferTenPass

/-! A double birth completes a cycle through the common three
labels. No newly certified tip may have a larger index
than the canonical choice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i : ℕ} {v : Atom → ℕ} {x : Layer} {S : Finset Ix} {a : Ix} {D : Atom}

namespace At
variable (g : At p x i S)

include g in
lemma no_new (hv : Key p v) (hn : maskCell p a ∉ family p S)
    (hs : Sound (family p S)) (ht : Sound (insert (maskCell p a) (family p S)))
    (hl : Last v (insert (maskCell p a) (family p S)) (maskCell p a))
    (hb : Birth (family p S) (maskCell p a) D) (hd : D.card = 2) :
    ¬ onBit (newly (fields p) x a.val (code D)) i := by
  have hc := pair_close ht.simple ht.star hs.star hn hb hd
  unfold newly
  dsimp only
  rw [cell_code g.board.small,← code_subtract hb.1,on_some]
  rintro ⟨j,hj,h⟩
  obtain ⟨hj,hlt⟩ := List.mem_filter.mp hj
  let b : Ix := ⟨j,(ids_mem _).mp (List.mem_filter.mp hj).1⟩
  have hgt : v (maskCell p a) < v (maskCell p b) := by
    rw [hv a,hv b]
    exact of_decide_eq_true hlt
  have hk := (faces_iff g.board.small b).mp hj
  have hb' := on_and.mp h
  have hi : maskCell p b ∈ family p S := mem_image_of_mem _ ((g.selected b).mp hb'.1)
  apply hgt.not_ge
  apply hl.2 _
  apply (hc _ (mem_hits.mpr ⟨mem_insert_of_mem hi,hk⟩)).tip ht.star.connected ht.simple.1
  rw [top_degree hn,← linked_iff g.board.small a b]
  have hw := hb'.2
  split
  next he =>
    rw [ite_eq_left he] at hw
    have := (g.few_degree b (by decide : 2 ≤ 8)).mp hw
    omega
  next he =>
    rw [ite_eq_right he] at hw
    have := (g.few_degree b (by decide : 3 ≤ 8)).mp hw
    omega

include g in
lemma distinct (hb : Birth (family p S) (maskCell p a) D) :
    ¬ onBit (seen (fields p) x (code D)) i := by
  rw [g.observed,hb.2 _ hb.1]
  exact not_not.mpr (Subset.refl _)

include g in
lemma available (hb : Birth (family p S) (maskCell p a) D)
    {j : Fin 9} (hj : j ∈ D) :
    onBit (prior (fields p) x a.val (code ({j} : Atom))) i := by
  rw [prior,cell_code g.board.small,← code_subtract (singleton_subset_iff.mpr (hb.1 hj)),
    g.observed,hb.2 _ sdiff_subset]
  exact fun h => (mem_sdiff.mp (h hj)).2 (mem_singleton_self _)

include g in
lemma one_ready (hb : Birth (family p S) (maskCell p a) D) (hd : D.card = 1) :
    onBit (single (fields p) x a.val) i := by
  obtain ⟨j,rfl⟩ := card_eq_one.mp hd
  have hj : j ∈ ({j} : Atom) := mem_singleton_self _
  exact on_some.mpr ⟨_,(live_iff g.board.small _ _).mpr (hb.1 hj),
    on_and.mpr ⟨g.available hb hj,(on_neg g.bound).mpr (g.distinct hb)⟩⟩

include g in
lemma two_ready (hv : Key p v) (hn : maskCell p a ∉ family p S)
    (hs : Sound (family p S)) (ht : Sound (insert (maskCell p a) (family p S)))
    (hl : Last v (insert (maskCell p a) (family p S)) (maskCell p a))
    (hb : Birth (family p S) (maskCell p a) D) (hd : D.card = 2) :
    onBit (dual (fields p) x a.val) i := by
  obtain ⟨u,w,huw,rfl⟩ := exists_pair hd
  have h₁ : u ∈ ({u,w} : Atom) := by simp
  have h₂ : w ∈ ({u,w} : Atom) := by simp
  refine on_some.mpr ⟨_,two_live g.board.small _ huw (hb.1 h₁) (hb.1 h₂),?_⟩
  dsimp only
  rw [on_and,on_and,on_neg g.bound,on_or]
  refine ⟨⟨?_,?_⟩,not_or.mpr ⟨g.distinct hb,g.no_new hv hn hs ht hl hb hd⟩⟩
  · rw [(two_bits huw).2.1]
    exact g.available hb h₂
  rw [(two_bits huw).2.2]
  exact g.available hb h₁

end At
end RankCompetition.NR01.Odd.Ten.Fast
