module

public import LogRank.PredictorCoin

/-! A dense set of binary words covers the whole cube by a short list of translates.
Count the lists failing at a prescribed word, then sum over that word. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.RelayCover

open Finset
variable {m d b : ℕ}

def xor (u v : Fin m → Paths.Bits d) : Fin m → Paths.Bits d :=
  fun i j => Bool.xor (u i j) (v i j)

theorem xor_cancel (u v : Fin m → Paths.Bits d) : xor u (xor u v) = v := by
  funext i j
  unfold xor
  cases u i j <;> cases v i j <;> rfl

private theorem count {r u k n : ℕ} (hr : 0 < r) (hn : r < 2^n) (hk : 0 < k)
    (hu : u ≤ r) (hd : r ≤ k*u) :
    r * (r-u)^(k*n) < r^(k*n) := by
  have step (j : ℕ) : (k+j+1)*(r-u) ≤ (k+j)*r := by
    have hs : r-u ≤ (k+j)*u :=
      (Nat.sub_le _ _).trans (hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_right k j)))
    rw [Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add_left hs _).trans_eq (by rw [← Nat.mul_add, Nat.sub_add_cancel hu])
  have aux (j : ℕ) : (k+j)*(r-u)^j ≤ k*r^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (k+j.succ)*(r-u)^j.succ = (k+j+1)*(r-u)*(r-u)^j := by
          rw [pow_succ', ← Nat.mul_assoc, Nat.add_succ k j]
        _ ≤ (k+j)*r*(r-u)^j := Nat.mul_le_mul_right _ (step j)
        _ = (k+j)*(r-u)^j*r := Nat.mul_right_comm _ _ _
        _ ≤ k*r^j*r := Nat.mul_le_mul_right _ ih
        _ = k*r^j.succ := by rw [pow_succ, Nat.mul_assoc]
  have half : 2*(r-u)^k ≤ r^k := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← Nat.mul_assoc, Nat.mul_two]
    exact aux k
  have h := Nat.pow_le_pow_left half n
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  rcases Nat.eq_zero_or_pos ((r-u)^(k*n)) with hz|hp
  · rw [hz, Nat.mul_zero]
    exact pow_pos hr _
  exact (Nat.mul_lt_mul_of_pos_right hn hp).trans_le h

private theorem covering {W : Type} [Fintype W] [Nonempty W] {U : Finset W} {k n : ℕ}
    (g : W → W → W) (hg : ∀ u v, g u (g u v) = v)
    (hn : Fintype.card W < 2^n) (hk : 0 < k) (hu : Fintype.card W ≤ k * U.card) :
    ∃ (v : Fin (k*n) → W) (e : W → Fin (k*n)), ∀ u, g u (v (e u)) ∈ U := by
  classical
  suffices ∃ v : Fin (k*n) → W, ∀ u, ∃ i, g u (v i) ∈ U by
    obtain ⟨v,hv⟩ := this
    choose e he using hv
    exact ⟨v,e,he⟩
  by_contra! h
  let pack (p : W × (Fin (k*n) → ↥(Uᶜ))) : Fin (k*n) → W := fun i => g p.1 (p.2 i).val
  have hs : Function.Surjective pack := by
    intro v
    obtain ⟨u,hv⟩ := h v
    refine ⟨(u,fun i => ⟨g u (v i),mem_compl.mpr (hv i)⟩),?_⟩
    funext i
    exact hg u (v i)
  have hc := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
    card_compl] at hc
  exact (count Fintype.card_pos hn hk (card_le_univ U) hu).not_ge hc

theorem cover {U : Finset (Fin m → Paths.Bits d)}
    (hu : Fintype.card (Fin m → Paths.Bits d) ≤ 2^b * U.card) :
    ∃ (v : Fin (2^b*(m*d+1)) → (Fin m → Paths.Bits d))
      (e : (Fin m → Paths.Bits d) → Fin (2^b*(m*d+1))), ∀ u, xor u (v (e u)) ∈ U := by
  apply covering xor xor_cancel _ (by positivity) hu
  have he : Fintype.card (Fin m → Paths.Bits d) = 2^(m*d) := by
    simp [Paths.Bits, Paths.Word, ← pow_mul, Nat.mul_comm d m]
  rw [he, pow_succ]
  have : 0 < 2^(m*d) := by positivity
  omega

end LogRank.RelayCover
