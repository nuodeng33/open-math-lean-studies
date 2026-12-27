module

public import FixedXC.Masks
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-! Logarithmically many masks suffice to isolate every member of a small set.
The counting proof works by overwriting a column whose entries are recoverable. -/

@[expose] public section
set_option autoImplicit false

namespace FixedXC.Direct

variable {t r q l : ℕ}

abbrev Table (l t q : ℕ) := Fin l → Fin t → Fin q

/-- If every table fails, fix a bad column, a list of opponents and one
collision per row. The erased column is recoverable from those collisions. -/
private theorem counting (hq : 0 < q)
    (h : ∀ H : Table l t q, ∃ (b : Fin t) (x : Fin r → Fin t), ∀ i : Fin l,
      ∃ k : Fin r, x k ≠ b ∧ H i (x k) = H i b) :
    q^l ≤ t^(r+1) * r^l := by
  classical
  choose b x hx using h
  choose a ha using fun H i ↦ hx H i
  let Info := Fin t × (Fin r → Fin t) × (Fin l → Fin r)
  let encode : Table l t q × (Fin l → Fin q) → Table l t q × Info :=
    fun z ↦ (fun i ↦ Function.update (z.1 i) (b z.1) (z.2 i), b z.1, x z.1, a z.1)
  let decode : Table l t q × Info → Table l t q × (Fin l → Fin q) :=
    fun z ↦ (fun i j ↦ if j = z.2.1 then z.1 i (z.2.2.1 (z.2.2.2 i)) else z.1 i j,
      fun i ↦ z.1 i z.2.1)
  have hleft : Function.LeftInverse decode encode := by
    rintro ⟨H, y⟩
    apply Prod.ext
    · funext i j
      by_cases hj : j = b H
      · simp [encode, decode, hj, (ha H i).1, (ha H i).2]
      · simp [encode, decode, hj]
    · funext i
      simp [encode, decode]
  have hs := Fintype.card_le_of_injective encode hleft.injective
  rw [Fintype.card_prod, Fintype.card_prod] at hs
  have hp : 0 < Fintype.card (Table l t q) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ ↦ ⟨0,hq⟩⟩
  have hc := (Nat.le_of_mul_le_mul_left hs hp)
  simp only [Info, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
  exact hc.trans_eq (by rw [pow_succ]; ring)

/-- A table of this height has enough rows to separate each column from
any list of at most `r` other columns. -/
def height (r t : ℕ) := (r+1) * Nat.clog 2 t + 1

theorem table_exists (t r : ℕ) (hr : 0 < r) :
    ∃ H : Table (height r t) t (2*r), ∀ (b : Fin t) (x : Fin r → Fin t),
      ∃ i, ∀ k, x k ≠ b → H i (x k) ≠ H i b := by
  by_contra! h
  have hc := counting (Nat.mul_pos (by decide : 0 < 2) hr) h
  rw [mul_pow] at hc
  have he : 2 ^ height r t ≤ t^(r+1) := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hr)
  have hlt : t^(r+1) < 2 ^ height r t := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) t) _)
    rw [← pow_mul, Nat.mul_comm _ (r+1)]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  exact hlt.not_ge he

def maskCount (r t : ℕ) := height r t * (2*r)

theorem maskCount_pos (t r : ℕ) (hr : 0 < r) : 0 < maskCount r t :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) hr)

/-- One mask for each table row and colour. -/
theorem masks (t r : ℕ) (hr : 0 < r) : Nonempty (Masks t r (maskCount r t)) := by
  classical
  obtain ⟨H, hH⟩ := table_exists t r hr
  let e : Fin (height r t) × Fin (2*r) ≃ Fin (maskCount r t) := finProdFinEquiv
  let onBand (a : Fin (maskCount r t)) (b : Fin t) :=
    decide (H (e.symm a).1 b = (e.symm a).2)
  refine ⟨⟨onBand, fun S hc b hb ↦ ?_⟩⟩
  have hi : Fintype.card S ≤ r := by simpa using hc
  let f := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hi)
  let _ : Nonempty S := ⟨⟨b,hb⟩⟩
  let g := Function.invFun f
  have hg (i : S) : g (f i) = i := Function.leftInverse_invFun f.injective i
  obtain ⟨i, hi⟩ := hH b (fun k ↦ (g k).val)
  refine ⟨e (i, H i b), by simp [onBand], fun j hj hne ↦ ?_⟩
  have he := hi (f ⟨j,hj⟩)
  rw [hg] at he
  simp [onBand, he hne]

end FixedXC.Direct
