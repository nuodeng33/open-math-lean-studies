import MomentPathBlocks

noncomputable section
open Matrix
namespace MomentPath
variable {n q : ℕ}

variable {P : Type*} [Fintype P] [DecidableEq P] (label : Fin n → P)
    {d : Fin n → ℝ} {w c : P → ℝ}

/-- Diagonal numerical action with a multiple of the ample correction. -/
def action (d : Fin n → ℝ) (c : P → ℝ) (t : ℝ) :=
  line d (constantBlocks label c) t

def quantities (d : Fin n → ℝ) (w c : P → ℝ) (t : ℝ) :=
  mu (action label d c t) ((1 : Fin n → ℝ) ᵥ* metric label w) 1

def saturated (n : ℕ) (m : ℕ → ℝ) : Prop :=
  (∀ q k, (hankel m q k).rank = min q n) ∧
  (∀ q k, (hankel m q k).PosSemidef) ∧
  (∀ q ≤ n, ∀ k, (hankel m q k).PosDef)

theorem simultaneous (hw : ∀ p, 0 < w p) (hc : ∀ p, 0 ≤ c p) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) :
    ∃ bad : Finset ℝ, ∀ t ∉ bad, 0 ≤ t →
      saturated n (quantities label d w c t) ∧
      ∀ k (x : Fin n → ℝ),
        orbit (action label d c t) 1 n *ᵥ
          ((hankel (quantities label d w c t) n k)⁻¹ *ᵥ
            (reads (action label d c t) ((1 : Fin n → ℝ) ᵥ* metric label w) n k *ᵥ x)) = x := by
  obtain ⟨bad,hb⟩ := generic hi (constantBlocks label c)
  refine ⟨bad,?_⟩
  intro t ht ht'
  have he := metric_pos label hw
  have hg := weighted_pos label hw hc hd ht'
  have hu := hb t ht
  refine ⟨⟨exact_rank he hg hu,?_,fun _ hq k => all_small he hg hu k hq⟩,
    fun k x => read_all he hg hu k x⟩
  intro q k
  unfold quantities action
  rw [gram he hg,← conjTranspose_eq_transpose_of_trivial]
  exact (pos_power he hg k).posSemidef.conjTranspose_mul_mul_same _

end MomentPath
