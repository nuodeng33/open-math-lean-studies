module

public import LogRank.JetRestriction

/-! Read one fresh initial letter followed by a word of old letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

abbrev Slot (Z : Type) (d : ℕ) := Key Z d × Duo Z d

def short (t : Slot Z d) := t.2.2.val.length < d

def fresh (t : Slot Z d) : Key (W Z d) d :=
  if h : t.2.2.val.length < d then
    ⟨.inr (t.1,t.2.1) :: (old t.2.2).val,by
      rw [List.length_cons,old,List.length_map]
      exact h⟩
  else empty _ _

theorem fresh_val (t : Slot Z d) (ht : short t) :
    (fresh t).val = .inr (t.1,t.2.1) :: (old t.2.2).val := by
  unfold short at ht
  rw [fresh,dite_eq_left ht]

theorem fresh_inj (t s : Slot Z d) (ht : short t) (hs : short s) (he : fresh t = fresh s) :
    t = s := by
  have hv := congrArg Subtype.val he
  rw [fresh_val t ht,fresh_val s hs,List.cons.injEq] at hv
  have hh := Sum.inr.inj hv.1
  rw [Prod.mk.injEq] at hh
  exact Prod.ext hh.1 (Prod.ext hh.2 (old_injective (Subtype.ext hv.2)))

theorem fresh_eval (v : W Z d → ℝ) (p k b : Key Z d) (hb : b.val.length < d) :
    eval v (fresh (p,k,b)) = v (.inr (p,k)) * eval (fun i => v (.inl i)) b := by
  rw [← old_eval v b]
  simp only [eval,fresh_val (p,k,b) hb,List.map_cons,List.prod_cons]

def read (w : Key (W Z d) d → ℝ) (p : Key Z d) (t : Duo Z d) : ℝ :=
  if t.2.val.length < d then w (fresh (p,t)) else 0

theorem read_zero (p : Key Z d) : read 0 p = 0 := by
  funext t
  simp [read]

theorem read_add (p : Key Z d) (u v : Key (W Z d) d → ℝ) :
    read (u+v) p = read u p + read v p := by
  funext t
  simp [read,ite_add_ite]

theorem read_smul (p : Key Z d) (a : ℝ) (v : Key (W Z d) d → ℝ) :
    read (a • v) p = a • read v p := by
  funext t
  simp [read]

end LogRank.Jet
