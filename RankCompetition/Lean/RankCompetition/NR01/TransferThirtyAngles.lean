module

public import RankCompetition.NR01.TransferThirtyGrain
public import RankCompetition.NR01.TransferThirtyValues

/-! A pair of indices agreeing in the ratio of two rows
passes a finite test. In particular, a short interval of
rows excludes an adjacent pair of interior columns. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Thirty

def gr (i : ℕ) : ℕ := grain ⟨i%30,Nat.mod_lt _ (by decide)⟩

def alike (z i w : ℕ) : Bool :=
  gr i * gr (w+z) % 421 == gr w * gr (i+z) % 421

def mate (z i : ℕ) : Bool :=
  (List.range 30).any fun w => decide (i ≠ w) && alike z i w

theorem aligned {z i w : Site} (he : value i*value (w+z) = value w*value (i+z)) :
    alike z.val i.val w.val = true := by
  have ha (a : Site) : gr a.val = grain a := by
    unfold gr
    exact congrArg grain (Fin.ext (Nat.mod_eq_of_lt a.isLt))
  have hb (a : Site) : gr (a.val+z.val) = grain (a+z) := rfl
  have hh := ((reduction i).mul (reduction (w+z))).transfer
    ((reduction w).mul (reduction (i+z))) (by
      change 2*value i*(2*value (w+z)) = 2*value w*(2*value (i+z))
      linear_combination 4*he)
  have h : ((grain i*grain (w+z) : ℕ) : ZMod 421) = ((grain w*grain (i+z) : ℕ) : ZMod 421) :=
    by push_cast;exact hh
  rw [alike,beq_iff_eq,ha,ha,hb,hb]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

theorem paired {z i w : Site} (hne : i ≠ w) (ha : alike z.val i.val w.val = true) :
    mate z.val i.val = true := by
  refine List.any_eq_true.mpr ⟨w.val,List.mem_range.mpr w.isLt,?_⟩
  have h : i.val ≠ w.val := fun e => hne (Fin.ext e)
  simp [h,ha]

theorem edge_limit {z i : ℕ} (hz : z ≤ 28) (hi : i < 30)
    (hlo : 31 ≤ i+z) (ha : mate z i = true)
    (hb : i = 29 ∨ mate z (i+1) = true) : z ≤ 15 := by
  by_contra! hn
  have ht : (List.range 29).all (fun a => (List.range 30).all fun b =>
      !decide (16 ≤ a ∧ 31 ≤ b+a) || !mate a b ||
      !(decide (b = 29) || mate a (b+1))) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr
    (by omega : z < 29))) _ (List.mem_range.mpr hi)
  have hu : 16 ≤ z := by omega
  simp [hu,hlo,ha] at h
  rcases hb with h'|h' <;> simp [h'] at h

end RankCompetition.NR01.Odd.Thirty
