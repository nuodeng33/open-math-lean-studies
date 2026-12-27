module

public import LogRank.SampleRank
public import LogRank.BatchBasis
public import LogRank.SparseRows

/-! Test a varying column on a fixed sample of rows. Erasing some
coordinates is allowed. Each recovered column strip is measured against
every row of the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sample

open Matrix Finset MvPolynomial
variable {X Y : Type} {f : X → Y → Bool} {r n q b h : ℕ}

def masked (f : X → Y → Bool) (u : Fin r → X) (E : Finset (Fin r))
    (y : Y) (j : Fin r) : Bool :=
  if j ∈ E then false else f (u j) y

def observed (f : X → Y → Bool) (u : Fin r → X) (E : Finset (Fin r))
    (y : Y) (j : Fin r) : ℝ := bitMatrix (masked f u E) y j

theorem observed_energy (f : X → Y → Bool) (u : Fin r → X) (E : Finset (Fin r)) (y : Y) :
    observed f u E y ⬝ᵥ observed f u E y ≤ (r:ℝ)+1 :=
  rowCode_energy (masked f u E) id y

theorem near_masked [Fintype Y] (f : X → Y → Bool) (u : Fin r → X)
    (E : Finset (Fin r)) (B : Matrix (Fin r) (Fin q) ℝ) (hq : q ≤ (r+1)/2) :
    Thin (masked f u E) (shrink r)
      (Ridge.near (observed f u E) B (cubicRadius r)) := by
  exact thin_near (f := masked f u E) id (by rfl) B hq

variable [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem unmask (f : X → Y → Bool) (u : Fin r → X) (E : Finset (Fin r))
    (A : Finset Y) (ht : Thin (masked f u E) b A) :
    ((bitMatrix f).submatrix u (Subtype.val : ↥A → Y)).rank ≤ b+E.card := by
  let M := (bitMatrix f).submatrix u (Subtype.val : ↥A → Y)
  let L := (bitMatrix (strip (masked f u E) A)).transpose
  have hL : L.rank ≤ b := (Matrix.rank_transpose _).trans_le ht
  have hE : (L-M).rank ≤ E.card := by
    apply Sparse.rank_supported _ E
    intro i y h
    by_contra hi
    exact h (sub_eq_zero.mpr (by
      change bitMatrix (masked f u E) y.val i = bitMatrix f (u i) y.val
      simp [masked,hi]))
  have hh := (rank_sub L (L-M)).trans (Nat.add_le_add hL hE)
  rw [sub_sub_cancel] at hh
  exact hh

theorem cross_unmask (f : X → Y → Bool) (u : Fin r → X) (E : Finset (Fin r))
    (A : Finset Y) (ht : Thin (masked f u E) b A)
    (hr : (bitMatrix f).rank ≤ r)
    (hu : r ≤ ((bitMatrix f).submatrix u id).rank + n) :
    Thin (Function.swap f) (b+E.card+n) A := by
  have hh := rank_cross (bitMatrix f) u (Subtype.val : ↥A → Y)
  have he := unmask f u E A ht
  unfold Thin
  rw [← swap_rank (strip _ A)]
  change ((bitMatrix f).submatrix id (Subtype.val : ↥A → Y)).rank ≤ _
  omega

theorem masked_batch [Nonempty Y] {ι : Type} [Fintype ι]
    (f : X → Y → Bool) (u : Fin r → X) (E : Fin n → Finset (Fin r))
    (B : Fin n → Matrix (Fin r) (Fin q) (MvPolynomial ι ℝ))
    (hd : ∀ i j l, (B i j l).totalDegree ≤ 1) (hn : 0 < n) (hq : q ≤ (r+1)/2)
    (hcost : batchBase r h n 1 ^ Fintype.card ι ≤ (2^h)^n)
    (S : Finset (Fin n → Y)) (hs : Fintype.card Y ^ n ≤ (2^h)^n*S.card)
    (hf : ∀ v ∈ S, Ridge.Match (fun i => observed f u (E i)) B v)
    (hr : (bitMatrix f).rank ≤ r) (hu : r ≤ ((bitMatrix f).submatrix u id).rank+n)
    (he : ∀ i, (E i).card ≤ n) :
    ∃ V : Finset Y, Fintype.card Y ≤ 2^(2*h+2)*V.card ∧
      Thin (Function.swap f) (shrink r+n+n) V := by
  obtain ⟨i,x,hx⟩ := Ridge.batch_descent (fun i => observed f u (E i)) B hd
    (show (1:ℝ) ≤ r+1 by simp) (fun i => observed_energy f u (E i))
    hn (Nat.two_pow_pos h) (Nat.two_pow_pos h) (m := batchPower r h)
    (by rw [Fintype.card_fin]; exact hcost) (cubicRadius_pos r)
    (batch_precision r h) (batch_factor h).le S hs hf
  rw [batch_factor] at hx
  have hm := near_masked f u (E i) (Ridge.dictionary (B i) x) hq
  exact ⟨_,hx,(cross_unmask f u _ _ hm hr hu).mono
    (Nat.add_le_add_right (Nat.add_le_add_left (he i) _) _)⟩

end LogRank.Sample
