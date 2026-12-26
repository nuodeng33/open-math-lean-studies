module

public import RankCompetition.NR01.TransferScaleRecover

/-! Transposition gives the same recovery statement with
a private column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ} {M : Square d}

lemma private_column (hn : 0 < n) (U V : Frame d)
    (hM : M = (arrange U)ᵀ * arrange V) (hr : M.rank = 3)
    (hk : ∀ i j, RationalAt n (M i j))
    (hu : ∀ l i, 0 ≤ U l i) (hv : ∀ l j, 0 ≤ V l j)
    {s : Fin d} (hs : 0 < V 0 s) (ht : ∀ i, i ≠ 0 → V i s = 0) :
    Replacement n M U V := by
  have he : Mᵀ = (arrange V)ᵀ * arrange U := by
    rw [hM,Matrix.transpose_mul,Matrix.transpose_transpose]
  obtain ⟨v,u,hf,hv',hu'⟩ := private_row hn V U he (by rw [Matrix.rank_transpose,hr])
    (fun i j => hk j i) hv hu hs ht
  have hg := congrArg Matrix.transpose hf
  rw [Matrix.transpose_transpose,Matrix.transpose_mul,Matrix.transpose_transpose] at hg
  exact ⟨u,v,hg,hu',hv'⟩

end RankCompetition.NR01.Transfer.Scale
