module

public import RankCompetition.TR05.BundleStrip
public import RankCompetition.TR05.BundleLayout

/-!
The smallest three modes remain at the end of the iteration. The
number of removed factors gives a lower bound for their contribution
to the original parameter count.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Radix.Doubles
variable {d s k q : ℕ} {n : Fin d → ℕ} {T : Finset (Fin d)}

theorem lift_step (hn : ∀ i, 2 ≤ n i) {v : ℕ} {i : Fin d} (hi : i ∈ T)
    (hh : 0 < height n (T.erase i)) (hk : k ≤ n i * v)
    (hr : k*2 + v*(2*height n (T.erase i)-1) ≤ size n (T.erase i))
    (hw : WorksAt n (T.erase i) v) : WorksAt n T k := by
  intro p
  have hc := hn i
  have h := balanced (Insert.frame p (T.erase i) i (notMem_erase _ _)) (by omega)
    hk (hw p) (by rw [card_coord];exact hh) (by rw [card_coord,card_cell];exact hr)
  rwa [insert_erase hi] at h

theorem end_three (hn : ∀ i, 2 ≤ n i) (ht : T.card = 3) (hq : 9 ≤ q)
    (hs : ∀ i ∈ T, height n T + 1 + q*(n i-1) ≤ s)
    (hw : Window s (size n T) k) : WorksAt n T k := by
  obtain ⟨a,b,c,he,ha,hb⟩ := last n ht
  have hu := listed hn he (show a ∈ [a,b,c] by simp)
  have hv := listed hn he (show b ∈ [a,b,c] by simp)
  have hc := triple_h hn he
  obtain ⟨i,hi,hi',_⟩ := he.remove (show c ∈ [a,b,c] by simp)
  have hm := hs i hi
  rw [hi'] at hm
  have h₀ := Nat.mul_le_mul_right (c-1) hq
  rw [triple_size he] at hw
  exact base_three hn he hu hv ha hb (by omega) hw.1 hw.2

theorem iterate (hn : ∀ i, 2 ≤ n i) (ht : 3 ≤ T.card)
    (hv : 12 ≤ T.card+q) (hq : 0 < q)
    (hs : ∀ i ∈ T, height n T + 1 + q*(n i-1) ≤ s)
    (hw : Window s (size n T) k) : WorksAt n T k := by
  induction T using Finset.strongInductionOn generalizing k q with
  | _ T ih =>
    by_cases h₃ : T.card = 3
    · exact end_three hn h₃ (by omega) hs hw
    obtain ⟨i,hi,hm⟩ := exists_max_image T n (card_pos.mp (by omega))
    have hc := hn i
    have he := hs i hi
    have ht' : (T.erase i).card + 1 = T.card := card_erase_add_one hi
    have hh : height n T = (n i-1) + height n (T.erase i) :=
      (add_sum_erase _ _ hi).symm
    have hu : height n (T.erase i) ≤ (T.erase i).card * (n i-1) := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun j hj => Nat.sub_le_sub_right (hm j (mem_erase.mp hj).2) _)
    have hx : size n T = n i * size n (T.erase i) := (mul_prod_erase _ _ hi).symm
    rw [hx] at hw
    obtain ⟨v,hk,hv'⟩ := hw.strip (by omega)
    have hb := strip_budget hn hc (show 3 ≤ (T.erase i).card by omega) hu hq (by omega)
      (by omega) hw hv'
    refine lift_step hn hi (by have := tall hn (T.erase i);omega) hk hb ?_
    refine ih _ (erase_ssubset hi) (q:=q+1) (by omega) (by omega) (by omega) ?_ hv'
    intro j hj
    have hji := hm j (mem_erase.mp hj).2
    have hm' := Nat.mul_le_mul_left q (Nat.sub_le_sub_right hji 1)
    rw [Nat.add_mul,one_mul]
    omega

end RankCompetition.TR05.Bundles
