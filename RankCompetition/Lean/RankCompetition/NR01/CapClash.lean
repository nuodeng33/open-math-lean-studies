module

public import RankCompetition.NR01.CapForbidden
public import RankCompetition.NR01.CapBand

/-!
Every active disjointness test excludes a rectangle of ordered pairs. The larger neighborhoods are sufficient for this direction.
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

theorem outside_both (hx : (X ∩ U).card < 4) (hy : (Y ∩ U).card < 4) :
    Disjoint ({X,Y} : Family) (near A U) := by
  rw [disjoint_insert_left,disjoint_singleton_left]
  exact ⟨far_not_near hx,far_not_near hy⟩

theorem block_clash (b : BitRow bs w t) (ht : t < width) (hj : j < 128)
    (hx : ns[a]? = some (code X)) (hy : ns[j]? = some (code Y))
    (ha : Frame (maskSets p w)) (h : Basic40 (maskSets p w) {X,Y})
    (u v : ℕ) : Blocks t a j (clash ns (full bs) (see p bs) u v) := by
  apply (blocks_mk ht hj).mpr
  intro x y z
  rw [meets] at z
  split at z
  · rename_i hg
    rw [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hg
    rw [hit_both,hit_both] at z
    obtain ⟨eu,hu,ku⟩ := weight_hit b ha z.1.1
    obtain ⟨ev,hv,kv⟩ := weight_hit b ha z.1.2
    have hu' : decode u ≠ decode v := by
      intro he
      exact hg.1 (eu.symm.trans ((congrArg Nine.code he).trans ev))
    have ht' : (decode u ∩ decode v).card = 5 := by
      rw [← names_count,eu,ev]
      exact hg.2
    have hm : decode u ∩ decode v ∈ maskSets p w := by
      apply (see_iff b p ht').mp
      rw [code_and,eu,ev]
      exact z.2
    have hxu := (avoids_at hx (decode u) 4).mp (by rw [eu];exact (hit_both.mp x).1)
    have hxv := (avoids_at hx (decode v) 4).mp (by rw [ev];exact (hit_both.mp x).2)
    have hyu := (avoids_at hy (decode u) 4).mp (by rw [eu];exact (hit_both.mp y).1)
    have hyv := (avoids_at hy (decode v) 4).mp (by rw [ev];exact (hit_both.mp y).2)
    have hd := h.apart _ _ hu hv hu' ku kv (outside_both hxu hyu) (outside_both hxv hyv)
    exact disjoint_left.mp hd (mem_filter.mpr ⟨hm,inter_subset_left⟩)
      (mem_filter.mpr ⟨hm,inter_subset_right⟩)
  exact unhit_zero z

theorem blocked (b : BitRow bs w t) (ht : t < width) (hj : j < 128)
    (hx : ns[a]? = some (code X)) (hy : ns[j]? = some (code Y))
    (ha : Frame (maskSets p w)) (h : Basic40 (maskSets p w) {X,Y})
    (hs : (maskSets p w).card = 42) (ts : List ℕ) :
    ∀ e ∈ rosterEvents ns (full bs) (see p bs) ts, Blocks t a j e := by
  intro e he
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp he
  dsimp only at hz
  split at hz
  · exact block_quad b ht hj hx hy ha h hs _ _ hz
  rw [List.mem_singleton] at hz
  rw [hz]
  exact block_clash b ht hj hx hy ha h _ _

end RankCompetition.NR01.Odd.Ten.Verify
