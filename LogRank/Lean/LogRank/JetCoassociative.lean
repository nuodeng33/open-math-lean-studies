module

public import LogRank.JetCutRows

/-! The two ways of splitting a word into three ordered subwords agree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open scoped Classical in
def pin (u a : List Z) : ℝ := if a = u then 1 else 0

theorem hits_pin (u v a b : List Z) :
    hits u v a b = pin u a * pin v b := by
  unfold hits pin
  split_ifs <;> grind

open scoped Classical in
theorem pin_entry (u a : Key Z d) : pin u.val a.val = if a = u then 1 else 0 := by
  unfold pin
  split_ifs <;> grind

variable [Fintype Z]

theorem three_left (a b c w : Key Z d) :
    (∑ i, cut Z d (i,c) w * cut Z d (a,b) i) =
      splitSum w.val (fun m z =>
        splitSum m (fun x y => pin a.val x * pin b.val y * pin c.val z)) := by
  classical
  rw [← cut_read w (fun m z =>
    splitSum m (fun x y => pin a.val x * pin b.val y * pin c.val z))]
  have hh (m z : Key Z d) :
      splitSum m.val (fun x y => pin a.val x * pin b.val y * pin c.val z.val) =
        cut Z d (a,b) m * (if z = c then 1 else 0) := by
    simp only [← hits_pin,split_mul,cut_entry,pin_entry]
  rw [Fintype.sum_prod_type]
  simp [hh,mul_ite]

theorem three_right (a b c w : Key Z d) :
    (∑ i, cut Z d (a,i) w * cut Z d (b,c) i) =
      splitSum w.val (fun x m =>
        splitSum m (fun y z => pin a.val x * pin b.val y * pin c.val z)) := by
  classical
  rw [← cut_read w (fun x m =>
    splitSum m (fun y z => pin a.val x * pin b.val y * pin c.val z))]
  have hh (x m : Key Z d) :
      splitSum m.val (fun y z => pin a.val x.val * pin b.val y * pin c.val z) =
        cut Z d (b,c) m * (if x = a then 1 else 0) := by
    rw [cut_entry,← pin_entry,← split_mul]
    apply split_congr
    intro y z _
    rw [hits_pin]
    ring
  rw [Fintype.sum_prod_type]
  rw [sum_comm (f := fun x m => cut Z d (x,m) w *
    splitSum m.val (fun y z => pin a.val x.val * pin b.val y * pin c.val z))]
  simp [hh,mul_ite]

theorem cut_coassoc (a b c w : Key Z d) :
    (∑ i, cut Z d (i,c) w * cut Z d (a,b) i) =
    ∑ i, cut Z d (a,i) w * cut Z d (b,c) i := by
  rw [three_left,three_right]
  exact split_three w.val (fun x y z => pin a.val x * pin b.val y * pin c.val z)

theorem mix_assoc (a b c : Key Z d → ℝ) :
    mix (mix a b) c = mix a (mix b c) :=
  associative (cut Z d)ᵀ cut_coassoc a b c

end LogRank.Jet
