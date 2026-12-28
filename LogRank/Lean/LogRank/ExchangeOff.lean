module

public import LogRank.ExchangePaired

/-! Two distinct sites exchange both block indices in the mixed insertion term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}

variable {p : Inputs A B J O → ℝ}


theorem second_exchange (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ)
    {a d : A} (had : a ≠ d) (b : B) :
    (∑ i, twiceAt C p a i ⬝ᵥ pull (some b) (twiceAt C p d i)) =
      ∑ w, (join (placed C a) *ᵥ keep p b w) ⬝ᵥ
        (join (placed C d) *ᵥ keep p b w) := by
  have hs (u : A) (j k : J) : (placed C u j k)ᵀ = placed C u k j := by
    rw [lifted]
    exact swap_symm _ _ _
  have hc (i j k l : J) :
      placed C a i j * placed C d k l = placed C d k l * placed C a i j :=
    site_commute had _ _
  let T (i j : J) (z : B → J) :=
    ∑ v, twiceAt C p a i ((j,z),v) * twiceAt C p d i (changeAt b (j,z),v)
  have hh (i j : J) :
      (∑ z, T i j z) =
        ∑ w : Rest b J, ∑ l, T i j ((Equiv.funSplitAt b J).symm (l,w)) := by
    rw [← Equiv.sum_comp (Equiv.funSplitAt b J).symm (T i j),Fintype.sum_prod_type,sum_comm]
  have hu (i : J) :
      twiceAt C p a i ⬝ᵥ pull (some b) (twiceAt C p d i) =
        ∑ w : Rest b J, ∑ j, ∑ l, T i j ((Equiv.funSplitAt b J).symm (l,w)) := by
    change (∑ x, twiceAt C p a i x * pull (some b) (twiceAt C p d i) x) = _
    rw [Fintype.sum_prod_type]
    change (∑ u : J × (B → J), T i u.1 u.2) = _
    rw [Fintype.sum_prod_type]
    simp only [hh]
    rw [sum_comm]
  simp only [hu]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [join_product (hs a) (hs d) hc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [dotProduct_comm]
  simp only [T,split_change]
  rfl

/-- The other block index is kept outside the insertion. -/
abbrev TwiceIndex (A B J O : Type) := J × (J × (B → J)) × (A → O)

def before (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) (a : A)
    (x : TwiceIndex A B J O) := twiceAt C p a x.1 x.2

def after (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) (a : A)
    (x : TwiceIndex A B J O) := insertAll (twiceAt C p a x.1) x.2

def pairSum (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) (a d : A) :=
  ∑ b, ∑ w, (join (placed C a) *ᵥ keep p b w) ⬝ᵥ
    (join (placed C d) *ᵥ keep p b w)

theorem other_site (C : A → J → Matrix I O ℝ) (hp : SymInput p) {a d : A} (h : a ≠ d) :
    after C p a ⬝ᵥ after C p d = ((Fintype.card B:ℝ) + 1) *
      (before C p a ⬝ᵥ before C p d + pairSum C p a d) := by
  rw [middle,middle (before _ _ _)]
  change (∑ i, insertAll (twiceAt C p a i) ⬝ᵥ insertAll (twiceAt C p d i)) =
    _ * ((∑ i, twiceAt C p a i ⬝ᵥ twiceAt C p d i) + _)
  simp only [orbit_pair (twice_sym hp d _),← Finset.mul_sum,Finset.sum_add_distrib]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun b _ => second_exchange C p h b

end LogRank.Exchange
