import GradedRows

/-! Dual exactness with simultaneously imposed presentation and gradient rows. -/
namespace SparseHiggs
open Finset
variable {ι κ ρ C : Type*} [Fintype ι] [DecidableEq ι] [Zero C]
  {a q n p : ℕ} {c : κ → ℕ} {f : (ι → ℕ) → Values ι κ C}

theorem liftFree (hc : ∀ k, c k < a) (h : Fintype.card ι < (n-1)*q)
    (hn : 1 ≤ n) (hp : n ≤ p)
    (hex : ∀ k, Exchange a (c k) q p (fun u ↦ f u k)) :
    ∃ g, Valid c ((p+1)*q*a) g ∧ Follows a q p c f g := by
  let H := fun k ↦ extendGrid h hn hp (hc k) (hex k)
  let Θ := fun k ↦ Classical.choose (H k).exists
  have hΘ := fun k ↦ Classical.choose_spec (H k).exists
  let g : Values ι κ C := fun k x ↦
    if hX : wt x + c k = (p+1)*q*a then Θ k ⟨x, hX⟩ else 0
  refine ⟨g,?_,?_⟩
  · intro k x hx
    simp [g,hx]
  intro u k v hu hv
  let y := fun i ↦ packet a u i + v i
  have hy : wt y + c k = (p+1)*q*a := by
    unfold y
    rw [wtAdd,packetWt,hu,Nat.add_mul p 1,Nat.one_mul,Nat.add_mul]
    omega
  have hfit : Fit (cap y a) q u := by
    refine ⟨hu,?_⟩
    intro i
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt (hc k))).mpr (Nat.le_add_right _ _)
  have hr : rem a y u = v := by
    funext i
    simp [rem,y]
  change g k y = _
  unfold g
  rw [dite_eq_left hy]
  have hh := hΘ k ⟨y,hy⟩ u hfit
  change Θ k ⟨y,hy⟩ = f u k (rem a y u) at hh
  rw [hr] at hh
  exact hh

/-- The target consists of shifted coefficient tables satisfying all rows.
    The only conditions on their first-order data are the same rows one
    degree lower and pairwise exchange on the preceding degree. -/
theorem exactRows {R : Rows ι κ ρ C c (q*a)} (hs : ∀ r, R.s r < a)
    (hc : ∀ k, c k < a) (h : Fintype.card ι < (n-1)*q)
    (hn : 1 ≤ n) (hp : n ≤ p)
    (hf : ∀ u, wt u = q → Sat R ((p-1)*q*a) (f u))
    (hex : ∀ k, Exchange a (c k) q p (fun u ↦ f u k)) :
    ∃! g, Valid c ((p+1)*q*a) g ∧ Sat R (p*q*a) g ∧ Follows a q p c f g := by
  obtain ⟨g,hg,hm⟩ := liftFree hc h hn hp hex
  exact ⟨g,⟨hg,rowDescent hs h hn hp hf hm,hm⟩,
    fun _ h' ↦ uniqueness hc h hn hp h'.1 hg h'.2.2 hm⟩

end SparseHiggs
