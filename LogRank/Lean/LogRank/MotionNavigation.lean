module

public import LogRank.MotionAction

/-! Different binary actions may be used at successive steps. The column player keeps the chosen group elements private. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

variable {g : X → Y → Bool} {ρ : G → Y → Y}

open LogRankConjecture

def bitChange (g : X → Y → Bool) (u v : Z → Y) (x : X) (z : Z) := g x (u z) ^^ g x (v z)

theorem chain {a b d : Z → Y}
    (ha : Computes (bitChange g a b) m) (hb : Computes (bitChange g b d) n) :
    Computes (bitChange g a d) (m+n) := by
  have ht : (fun x z => bitChange g a b x z ^^ bitChange g b d x z) = bitChange g a d := by
    funext x z
    unfold bitChange
    exact (show ∀ a b d : Bool, ((a ^^ b) ^^ (b ^^ d)) = (a ^^ d) by decide) _ _ _
  rw [← ht]
  exact difference ha hb

theorem chain_bits (p : ℕ → Z → Y) {d : ℕ}
    (h : ∀ j < k, Computes (bitChange g (p j) (p (j+1))) d) :
    Computes (bitChange g (p 0) (p k)) (k*d) := by
  induction k with
  | zero =>
    refine ⟨.leaf false,?_,Nat.zero_le _⟩
    funext x z
    simp [bitChange,Protocol.eval]
  | succ k ih =>
    rw [Nat.succ_mul]
    exact chain (ih (fun j hj => h j (by omega))) (h k (by omega))

theorem finish [Fintype Y] {p : Y → Y} (hp : Fintype.card (Set.range p) ≤ 2^b)
    (hc : Computes (bitChange g p id) d) : Computes g (b+1+d) := by
  have ht := (computes_direct hp (fun y x => g x y.val)).swap.pullInputs id
    (Set.rangeFactorization p)
  have he : (fun x y => g x (p y) ^^ bitChange g p id x y) = g := by
    funext x y
    simp [bitChange]
  rw [← he]
  exact difference ht hc

variable [Fintype X] [Fintype Y]

theorem navigate [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hr : (bitMatrix g).rank ≤ r)
    (p : ℕ → Y → Y) (hp : Fintype.card (Set.range (p 0)) ≤ 2^b) (he : p k = id)
    (hd : ∀ j < k, ∃ (ρ : G → Y → Y) (a : Y → G), Acts ρ ∧
      (∀ y, p (j+1) y = ρ (a y) (p j y)) ∧
      ∀ t, Computes (Translates.change (ρ t) g) c) :
    Computes g (b+1+k*privateBits (height r) c) := by
  apply finish hp
  rw [← he]
  apply chain_bits p
  intro j hj
  obtain ⟨ρ,a,ha,hp',hc⟩ := hd j hj
  have hh := privately hG hχ ha hc hr (p j) a
  unfold bitChange
  simp only [hp']
  exact hh

end LogRank.Motion
