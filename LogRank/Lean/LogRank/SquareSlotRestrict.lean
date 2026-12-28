module

public import LogRank.SquareSlotProjected

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} {d D : ℕ}

def embed (Z : Type) (h : d ≤ D) : Key Z d ↪ Key Z D where
  toFun a := ⟨a.val,a.property.trans h⟩
  inj' _ _ he := Subtype.ext (congrArg (fun x : Key Z D => x.val) he)

def truncate (h : d ≤ D) (v : Key Z D → ℝ) : Key Z d → ℝ := fun a => v (embed Z h a)
def above (d : ℕ) (v : Key Z D → ℝ) : Key Z D → ℝ :=
  fun a => if d < a.val.length then v a else 0

theorem truncate_central {v : Key Z D → ℝ} (hv : central v) (h : d ≤ D) :
    central (truncate h v) := fun a b e => hv (embed Z h a) (embed Z h b) e

theorem en_embed {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J) (x : J → ℝ) :
    en (fun i => x (e i)) ≤ en x := by
  rw [en_sum,en_sum,← sum_map univ e (fun j => x j^2)]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

variable [Fintype Z]

theorem truncate_en (v : Key Z D → ℝ) (h : d ≤ D) : en (truncate h v) ≤ en v :=
  en_embed (embed Z h) v

/-- Form the large order Hankel matrix and then restrict both indices. -/
def snapshot (h : d ≤ D) (v : Key Z D → ℝ) : Op Z d :=
  (hankel v).submatrix (embed Z h) (embed Z h)

theorem snapshot_mass (h : d ≤ D) (v : Key Z D → ℝ) :
    Angle.mass (snapshot h v) ≤ Angle.mass (hankel v) := by
  let e := (embed Z h).prodMap (embed Z h)
  have hb := en_embed e (fun t => hankel v t.1 t.2)
  rw [en_sum,en_sum,Fintype.sum_prod_type,Fintype.sum_prod_type] at hb
  rw [Angle.mass_sum,Angle.mass_sum]
  exact hb

theorem snapshot_diff (h : d ≤ D) (v : Key Z D → ℝ) :
    snapshot h v - hankel (truncate h v) = snapshot h (above d v) := by
  ext a b
  have he : embed Z h a = empty Z D ↔ a = empty Z d := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    rfl
  simp only [snapshot,submatrix_apply,Matrix.sub_apply,hankel,of_apply,he]
  by_cases ha : a = empty Z d
  · simp [ha]
  simp only [ha,ite_false]
  let u := embed Z h a
  let w := embed Z h b
  have hu : u.val.length = a.val.length := rfl
  have hw : w.val.length = b.val.length := rfl
  have hx (x : Key Z D → ℝ) (hh : u.val.length+w.val.length ≤ D) :
      ((merge Z D)ᵀ *ᵥ x) (embed Z h a,embed Z h b) = x (Jet.append u w hh) :=
    merge_read u w hh x
  rcases le_or_gt (a.val.length + b.val.length) d with hd|hd
  · have hg : u.val.length+w.val.length ≤ D := by omega
    rw [hx _ hg,hx _ hg]
    have ht : ((merge Z d)ᵀ *ᵥ truncate h v) (a,b) = v (Jet.append u w hg) :=
      merge_read a b hd (truncate h v)
    rw [ht,sub_self,above,ite_eq_right]
    simp [Jet.append,hu,hw,hd]
  rw [merge_zero_long _ _ hd,sub_zero]
  rcases le_or_gt (u.val.length+w.val.length) D with hh|hh
  · rw [hx _ hh,hx _ hh,above,ite_eq_left]
    simp [Jet.append,hu,hw,hd]
  exact (merge_zero_long u w hh v).trans (merge_zero_long u w hh (above d v)).symm

theorem snapshot_error (h : d ≤ D) (v : Key Z D → ℝ) :
    Angle.mass (hankel (truncate h v) - snapshot h v) ≤ (D+1) * en (above d v) := by
  rw [← neg_sub,show Angle.mass (-(snapshot h v - hankel (truncate h v))) =
      Angle.mass (snapshot h v - hankel (truncate h v)) by simp only [Angle.mass_sum,Matrix.neg_apply,neg_sq],snapshot_diff]
  exact (snapshot_mass _ _).trans (hankel_mass _)

end LogRank.Square
