module

public import LogRank.AxisExamples
public import LogRank.Energy

/-! Two disjoint batches of independent changes have a sumset larger than either individual binary cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


abbrev Bits (k : ℕ) := Fin k → Bool

def point (v : Fin k → B → ℝ) (w : Bits k) (z : B) := ∑ i, (w i).toNat * v i z

def Independent (v : Fin k → B → ℝ) :=
  ∀ t : Fin k → ℝ, (∀ z, ∑ i, t i * v i z = 0) → ∀ i, t i = 0

variable {v : Fin k → B → ℝ}

theorem Independent.inj (h : Independent v) : Function.Injective (point v) := by
  intro x y he
  have hh := h (fun i => (x i).toNat - ((y i).toNat:ℝ))
    (fun z => by simp only [sub_mul,sum_sub_distrib];exact sub_eq_zero.mpr (congrFun he z))
  funext i
  have hi := hh i
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ⊢

def cube (v : Fin k → B → ℝ) := univ.image (point v)

theorem Independent.card (h : Independent v) : (cube v).card = 2^k := by
  rw [cube,card_image_of_injective _ h.inj,card_univ]
  simp [Bits]

abbrev Tokens := {w : (Bool × Bool) × Bool × Bool //
  w.1.1.toNat + w.2.1.toNat = w.1.2.toNat + w.2.2.toNat}

theorem tokens_count : Fintype.card Tokens = 6 := by
  unfold Tokens
  decide

theorem Independent.token (h : Independent v) {w x y z : Bits k}
    (he : point v w + point v y = point v x + point v z) (i : Fin k) :
    (w i).toNat + (y i).toNat = (x i).toNat + (z i).toNat := by
  let a (w : Bits k) (j : Fin k) : ℝ := (w j).toNat
  have ht := h (fun j => (a w j + a y j) - (a x j + a z j)) (fun u => by
    simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
    exact sub_eq_zero.mpr (congrFun he u))
  have hh := sub_eq_zero.mp (ht i)
  unfold a at hh
  exact_mod_cast hh

end LogRank.Fibre
