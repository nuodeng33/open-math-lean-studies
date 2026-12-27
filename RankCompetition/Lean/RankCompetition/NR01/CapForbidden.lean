module

public import RankCompetition.NR01.CapInterior

/-!
A four-center packet gives two directed rectangular restrictions on any pair of hidden cells.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

variable {ns : List ℕ} {a j : ℕ}

def Blocks (t a j : ℕ) (e : Event) : Prop :=
  hit a e.onFirst → ¬ hit (t+j*width) e.grid

theorem blocks_mk (ht : t < width) (hj : j < 128) {r s z : ℕ} :
    Blocks t a j (makeEvent r s z) ↔ (hit a r → hit j s → ¬ hit t z) := by
  change (hit a r → ¬ hit _ (rect z s)) ↔ _
  rw [rect_hit ht hj]
  tauto

theorem weight_hit (b : BitRow bs w t) (ha : Frame (maskSets p w)) {u d : ℕ}
    (hh : hit t (weight (full bs) (see p bs) u d)) :
    code (decode u) = u ∧ (decode u).card = 6 ∧ (block (maskSets p w) (decode u)).card = d := by
  have hc := hh
  unfold weight at hc
  split at hc
  · rename_i ht
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,keys_length] at ht
    have he := name_of_lt ht.1
    exact ⟨he,ht.2,(weight_exact b ha ht.2 d).mp (by rwa [he])⟩
  exact (unhit_zero hc).elim

theorem block_quad (b : BitRow bs w t) (ht : t < width) (hj : j < 128)
    (hx : ns[a]? = some (code X)) (hy : ns[j]? = some (code Y))
    (ha : Frame (maskSets p w)) (h : Basic40 (maskSets p w) {X,Y})
    (hs : (maskSets p w).card = 42) (u : ℕ) :
    ∀ e ∈ quad ns (full bs) (see p bs) u, Blocks t a j e := by
  simp only [quad,List.mem_cons,List.not_mem_nil,or_false]
  intro e he
  rcases he with rfl|rfl
  · apply (blocks_mk ht hj).mpr
    intro x y z
    obtain ⟨eq,hu,hc⟩ := weight_hit b ha z
    exact tetra_rule ha h hs hu hc ((avoids_at hx _ 4).mp (by rw [eq];exact x))
      ((avoids_at hy _ 5).mp (by rw [eq];exact y))
  apply (blocks_mk ht hj).mpr
  intro x y z
  obtain ⟨eq,hu,hc⟩ := weight_hit b ha z
  have hr : Basic40 (maskSets p w) {Y,X} := by
    rw [Finset.pair_comm]; exact h
  exact tetra_rule ha hr hs hu hc ((avoids_at hy _ 4).mp (by rw [eq];exact y))
    ((avoids_at hx _ 5).mp (by rw [eq];exact x))

end RankCompetition.NR01.Odd.Ten.Verify
