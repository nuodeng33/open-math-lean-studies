module

public import RankCompetition.NR01.TransferTenClosed

/-! A higher-index tip that is not touched by the proposed
addition would remain a tip. An adjacent isolated vertex
would become a leaf. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {A : NineSets} {X Y : Atom}

lemma top_degree (hn : X ∉ A) (Y : Atom) :
    (near (insert X A) Y).card =
      (near A Y).card + if Adj X Y then 1 else 0 := by
  by_cases hh : Adj X Y
  · have he : near (insert X A) Y = insert X (near A Y) := by
      ext Z
      rw [mem_near,mem_insert,mem_insert,mem_near]
      exact ⟨fun h => h.1.imp_right (fun h' => ⟨h',h.2⟩),by
        rintro (rfl|⟨h,h'⟩)
        · exact ⟨.inl rfl,hh.symm⟩
        exact ⟨.inr h,h'⟩⟩
    rw [he,card_insert_of_notMem (by simp [hn]),ite_eq_left hh]
  have he : near (insert X A) Y = near A Y := by
    ext Z
    rw [mem_near,mem_insert,mem_near]
    refine ⟨?_,fun h => ⟨.inr h.1,h.2⟩⟩
    rintro ⟨rfl|h,h'⟩
    · exact False.elim (hh h'.symm)
    exact ⟨h,h'⟩
  rw [he,ite_eq_right hh,add_zero]

lemma tip_extend (hs : Connected (insert X A)) (hn : X ∉ A)
    (hy : Tip A Y) (ha : ¬ Adj X Y) : Tip (insert X A) Y := by
  refine ⟨mem_insert_of_mem hy.1,by rw [top_degree hn,ite_eq_right ha,add_zero];exact hy.2.1,?_⟩
  obtain ⟨U,hu,V,hv,hn',hadj⟩ := exists_adjacent hs (subset_insert _ _)
    ⟨Y,hy.1⟩ (mem_insert_self _ _) hn
  have he := (mem_insert.mp hv).resolve_right hn'
  subst V
  have hne : U ≠ Y := fun e => ha (e ▸ hadj.symm)
  have hu' : U ∈ A.erase Y := mem_erase.mpr ⟨hne,hu⟩
  have hx : X ≠ Y := fun e => hn (e.symm ▸ hy.1)
  intro f hf S hS T hT
  have sub : A.erase Y ⊆ (insert X A).erase Y := erase_subset_erase _ (subset_insert _ _)
  have same (Z : Atom) (hZ : Z ∈ (insert X A).erase Y) : f Z = f U := by
    obtain ⟨hz,he'⟩ := mem_erase.mp hZ
    rcases mem_insert.mp he' with h|h
    · rw [h]
      exact hf X (mem_erase.mpr ⟨hx,mem_insert_self _ _⟩) U (sub hu') hadj.symm
    exact hy.2.2 f (hf.sub sub) Z (mem_erase.mpr ⟨hz,h⟩) U hu'
  exact (same _ hS).trans (same _ hT).symm

def Key (p : ℕ) (v : Atom → ℕ) := ∀ j : Ix, v (maskCell p j) = j.val

variable {p i : ℕ} {v : Atom → ℕ} {x : Layer} {S : Finset Ix} {a : Ix}

namespace At
variable (g : At p x i S)

include g in
theorem no_later (hv : Key p v) (hn : maskCell p a ∉ family p S)
    (hs : Sound (family p S)) (ht : Sound (insert (maskCell p a) (family p S)))
    (hl : Last v (insert (maskCell p a) (family p S)) (maskCell p a)) :
    ¬ onBit (later (fields p) x a.val) i := by
  rw [later,on_some]
  rintro ⟨j,hj,h⟩
  obtain ⟨hj,hlt⟩ := List.mem_filter.mp hj
  let b : Ix := ⟨j,(ids_mem _).mp hj⟩
  have hgt : v (maskCell p a) < v (maskCell p b) := by
    rw [hv a,hv b]
    exact of_decide_eq_true hlt
  apply hgt.not_ge
  apply hl.2 _
  by_cases hadj : linked (fields p) a.val j
  · rw [ite_eq_left hadj,on_and,g.selected b,g.few_degree b (by decide : 1 ≤ 8)] at h
    refine tip_leaf ht.star.connected (mem_insert_of_mem (mem_image_of_mem _ h.1)) ?_
    rw [top_degree hn,ite_eq_left ((linked_iff g.board.small a b).mp hadj)]
    omega
  rw [ite_eq_right hadj] at h
  exact tip_extend ht.star.connected hn (g.tip_sound (a := b) hs h)
    (mt (linked_iff g.board.small a b).mpr hadj)

end At
end RankCompetition.NR01.Odd.Ten.Fast
