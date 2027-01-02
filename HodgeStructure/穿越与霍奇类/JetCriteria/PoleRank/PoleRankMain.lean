import PoleRankAdjacent

namespace PoleRank

variable {ι P J W : Type*} [Fintype ι]

structure Windows (C : Chart ι P J W) (l : ℕ) (wt : ℕ → ℕ) where
  B : ℕ → Set W
  rank : ℕ → ℕ
  H : ℕ → ℝ
  R : ℕ → ℝ
  dim : 0 < Fintype.card ι
  one : ∀ j, 1 ≤ H j
  pos : ∀ j, 0 < R j
  left : ∀ j, fits C (B j) (H j) (R j)
  right : ∀ j, fits C (B (j+1)) (H j) (R j)
  bound : ∀ j, covers C (B j) l wt (rank j)
  decay : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ j ≥ n,
    (Fintype.card ι).factorial * H j^(Fintype.card ι) / R j ≤ δ

variable {C : Chart ι P J W} {l : ℕ} {wt : ℕ → ℕ}

theorem Windows.chain (F : Windows C l wt) (n : ℕ)
    (big : ∀ j ≥ n, count l wt catalan < F.rank j)
    (good : ∀ j ≥ n, (Fintype.card ι).factorial * F.H j^(Fintype.card ι) / F.R j ≤ C.radius) :
    ∃ p, ∀ j ≥ n, fixedOn C p (F.B j) := by
  have step (j : ℕ) (hj : n ≤ j) := adjacent C _ _ _ _ _
    F.dim (F.one j) (F.pos j) (good _ hj) le_rfl (F.left j) (F.right j)
  obtain ⟨y, _, hy, _⟩ := step n le_rfl
  refine ⟨C.plane y, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hy
  | succ j hj ih =>
    obtain ⟨z, _, hz, hnext⟩ := step j hj
    rwa [planeUnique _ _ _ _ _ (F.bound j) (big j hj) _ _ ih hz]

theorem Windows.rigidity (F : Windows C l wt)
    (big : ∀ j, count l wt catalan < F.rank j) :
    ∃ n : ℕ, ∀ j ≥ n, fixedOn C (C.plane C.x) (F.B j) := by
  obtain ⟨n, good⟩ := F.decay C.radius C.pos
  obtain ⟨p, hp⟩ := F.chain n (fun j _ => big j) good
  have h : C.plane C.x = p := by
    apply C.closed
    intro δ hδ
    obtain ⟨k, hk⟩ := F.decay (min δ C.radius) (lt_min hδ C.pos)
    let j := max n k
    obtain ⟨y, hy, f, _⟩ := adjacent C _ _ _ _ _ F.dim (F.one j) (F.pos j)
      (hk j (le_max_right _ _)) (min_le_right _ _) (F.left j) (F.right j)
    exact ⟨y, (fun i => (hy i).trans (min_le_left _ _)),
      planeUnique _ _ _ _ _ (F.bound j) (big j) _ _ f (hp j (le_max_left _ _))⟩
  rw [h]
  exact ⟨n, hp⟩

theorem Windows.price (F : Windows C l wt) (r g : ℕ)
    (large : ∀ j, r + g ≤ F.rank j)
    (outside : 0 < r → ∀ j, ∃ w ∈ F.B j, ¬ C.fixed (C.plane C.x) w) :
    r ≤ count l wt catalan - g := by
  by_contra h
  have big (j : ℕ) : count l wt catalan < F.rank j := by
    have a := large j
    omega
  obtain ⟨n, hn⟩ := F.rigidity big
  obtain ⟨w, hw, miss⟩ := outside (by omega) n
  exact miss (hn n le_rfl w hw)

end PoleRank
