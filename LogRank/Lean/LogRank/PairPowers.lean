module

public import LogRank.CrossTransfer

/-! Separate left and right powers, and put both in the same
dictionary. Regrouping two copies preserves both costs exactly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


abbrev Slots (I J : Type) (g : ℕ) := (Fin g → I) × (Fin g → J)

def mono (v : I → ℝ) (g : ℕ) (x : Fin g → I) := ∏ i, v (x i)

def sideBySide (v : X → I → ℝ) (w : X → J → ℝ) (g : ℕ) (x : X) :=
  pair (mono (v x) g) (mono (w x) g)

theorem en_mono (v : I → ℝ) (g : ℕ) : en (mono v g) = en v ^ g := by
  rw [en_sum,en_sum]
  calc
    _ = ∑ x : Fin g → I, ∏ i, (v (x i))^2 := by simp only [mono,prod_pow]
    _ = ∏ _ : Fin g, ∑ i, (v i)^2 := (Fintype.prod_sum (fun _ : Fin g => fun i => (v i)^2)).symm
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

def regroup (I J : Type) (g : ℕ) :
    Slots I J g × Slots I J g ≃ Slots I J (g+g) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (Fin.appendEquiv g g) (Fin.appendEquiv g g))

variable {v : X → I → ℝ} {w : X → J → ℝ} {e ε : ℝ}

omit [Fintype I] in
theorem join_words (v : I → ℝ) (i j : Fin g → I) :
    mono v (g+g) (Fin.append i j) = mono v g i * mono v g j := by
  simp only [mono,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

omit [Fintype X] [Fintype I] [Fintype J] in
theorem join_powers (x : X) :
    sideBySide v w (g+g) x ∘ regroup I J g = pair (sideBySide v w g x) (sideBySide v w g x) := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩
  change mono (v x) _ (Fin.append i k) * mono (w x) _ (Fin.append j l) =
    (mono (v x) _ i * mono (w x) _ j) * (mono (v x) _ k * mono (w x) _ l)
  rw [join_words,join_words]
  ring

omit [Fintype X] in
theorem pair_unit (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1) (x : X) :
    en (sideBySide v w g x) = 1 := by
  rw [sideBySide,en_pair,en_mono,en_mono,hv,hw,one_pow,one_mul]

theorem Sketch.next [Nonempty X] (h : Sketch (sideBySide v w g) d e)
    (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hc : Recovery (sideBySide v w g) r ε) (hd : 0 < d) (ha : 0 < a) :
    Sketch (sideBySide v w (g+g)) ((d/a)^2 * r) (2*ε + 8*(e+a)) :=
  (h.double (pair_unit hv hw) hc hd ha).rename (regroup I J g) (fun i => join_powers i)

end LogRank.Compression
