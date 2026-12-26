module

public import RankCompetition.NR01.TransferFlag
public import RankCompetition.NR01.OddDual

/-! Apply the mask obstruction to a bounded orthant lift, with no
assumption that the lift is simple. Coordinates need not all define
distinct facets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {n r : ℕ} [NeZero n] (p : Pair n r)

/-- The selected lift vertices need only have the indicated projections. -/
def Visible (e : Fin n → Points p.dir p.base) :=
  ∀ j, p.project (e j).val = root j

def selected (e : Fin n → Points p.dir p.base) (j : Fin n) :=
  active (e j).val

def Together (S : Finset (Fin r)) := ∃ z : Points p.dir p.base, S ⊆ active z.val

def PairwiseTogether (S : Finset (Fin r)) :=
  ∀ i ∈ S, ∀ j ∈ S, Together p {i,j}

def Flag (p : Pair n r) :=
  ∀ S, PairwiseTogether p S → Together p S

def FlagExcept (p : Pair n r) (D : Finset (Fin r)) :=
  D.card = 3 ∧ ¬Together p D ∧
    ∀ S, PairwiseTogether p S → ¬D ⊆ S → Together p S

variable {p} {e : Fin n → Points p.dir p.base}

lemma Visible.matrix (h : Visible p e) (hn : 3 ≤ n) (i j : Fin n) :
    slack n i j = ∑ k, p.U i.rev k * (e j).val k := by
  obtain ⟨hm,ht⟩ := (p.normalized hn _).mp (e j).property.1.1
  have hz : p.image (e j).val = column j := by
    ext l
    rw [coordinates hn (p.image_mem hm),coordinates hn (column_mem j),
      point_column hn,mass_column hn]
    change _ * p.mass (e j).val - _ * (p.project (e j).val).re +
      _ * (p.project (e j).val).im = _
    rw [h j,ht]
  rw [← p.image_apply,hz]
  change slack n i j = G i.rev j
  simpa using rev_entry i.rev j

lemma Visible.masks (h : Visible p e) (hn : 3 ≤ n) :
    Masks (fun i => p.U i.rev) (fun k j => (e j).val k) (selected p e) := by
  have hs := masks_of_factors (u := fun i => p.U i.rev) (v := fun k j => (e j).val k)
    (fun i => p.u_nn i.rev) (fun _ j => (e j).property.1.2 _) (h.matrix hn)
  intro i k
  refine ⟨?_,fun hk => mem_active.mp hk⟩
  intro hk
  apply (hs i k).1
  exact fun hu => hk (mem_active.mpr ((hs i k).2 hu))

lemma Visible.selected_extension (h : Visible p e) (hn : 3 ≤ n)
    {x : Fin n} {i : Fin r} (hx : CanAdd (selected p e) x i) :
    PairwiseTogether p (insert i (selected p e x)) ∧
      ¬ Together p (insert i (selected p e x)) := by
  constructor
  · intro k hk l hl
    rcases mem_insert.mp hk with rfl|hk' <;> rcases mem_insert.mp hl with rfl|hl'
    · have he : (selected p e x).Nonempty := by
        by_contra! h₀
        have h₁ : active (e x).val = ∅ := h₀
        have hu (y : Fin n) : (e x).val = (e y).val := by
          apply (e x).property.unique (e y).property.1.1
          rw [h₁]
          exact fun _ hv => (notMem_empty _ hv).elim
        let t : Fin n := ⟨1,by omega⟩
        have hs := congrArg p.project ((hu 0).symm.trans (hu t))
        rw [h 0,h t] at hs
        have hp := congrArg Fin.val (root_inj n hs)
        simp [t] at hp
      obtain ⟨k,hk⟩ := he
      obtain ⟨y,hy,_⟩ := hx.2 k hk
      exact ⟨e y,insert_subset hy (singleton_subset_iff.mpr hy)⟩
    · obtain ⟨y,hy,hy'⟩ := hx.2 l hl'
      exact ⟨e y,insert_subset hy (singleton_subset_iff.mpr hy')⟩
    · obtain ⟨y,hy,hy'⟩ := hx.2 k hk'
      exact ⟨e y,insert_subset hy' (singleton_subset_iff.mpr hy)⟩
    exact ⟨e x,insert_subset hk' (singleton_subset_iff.mpr hl')⟩
  rintro ⟨z,hz⟩
  obtain ⟨hi,he⟩ := insert_subset_iff.mp hz
  have hu := (e x).property.unique z.property.1.1 (fun j hj => he hj)
  exact hx.1 (by unfold selected; rw [hu];exact hi)

theorem lower_flag (h : Flag p) (hn : 3 ≤ n) : prediction n ≤ r := by
  obtain ⟨f,hf⟩ := p.representatives hn
  have he : Visible p f := hf
  apply (he.masks hn).lower_graph hn (fun _ j => (f j).property.1.2 _) (he.matrix hn)
  intro x i hi
  by_contra! hc
  have hx : CanAdd (selected p f) x i := ⟨hi,fun j hj => by simpa using hc j hj⟩
  obtain ⟨hu,hv⟩ := he.selected_extension hn hx
  exact hv (h _ hu)

theorem lower_flag_except {D : Finset (Fin r)}
    (h : FlagExcept p D) (hn : 3 ≤ n) : prediction n ≤ r := by
  obtain ⟨f,hf⟩ := p.representatives hn
  have he : Visible p f := hf
  apply (he.masks hn).lower_one_triple hn (fun _ j => (f j).property.1.2 _) (he.matrix hn)
    (T := D)
  refine ⟨h.1,fun x hs => h.2.1 ⟨f x,hs⟩,?_⟩
  intro x i hx
  obtain ⟨hu,hv⟩ := he.selected_extension hn hx
  exact by_contra fun hd => hv (h.2.2 _ hu hd)

end RankCompetition.NR01.Transfer
