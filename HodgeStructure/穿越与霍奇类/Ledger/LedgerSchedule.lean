import LedgerPrice

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]

open FiniteHodge
variable {B : Type*} [Fintype B] {e : B → Finset C}

omit [Fintype C] in
theorem schedule {N : ℤ} (hN : 0 < N) (he : ∀ b, 1 < (e b).card)
    (w : B → ℕ) (hw : ∀ b, 0 < w b) :
    ∃ (n : B → ℕ) (f : UnitSlots n → C) (d : UnitSlots n × Bool → ℤ)
      (D : ℤ), 0 < D ∧ (∀ i, 0 < d i) ∧
      ∀ (s : Set C) (L : ℤ), L ≤ N*D →
        (one (tag f) d s L ↔ ∃ b, ↑(e b) ⊆ s ∧ D * (w b : ℤ) ≤ L) := by
  classical
  obtain ⟨A,hA⟩ := Finite.exists_le (fun b => (e b).card)
  let M := A+1
  have hM : 0 < M := by unfold M; omega
  let n (b : B) := M*w b
  have hn (b : B) : (e b).card ≤ n b :=
    (hA b).trans ((Nat.le_succ A).trans (Nat.le_mul_of_pos_right M (hw b)))
  obtain ⟨f,hf⟩ := represent he hn
  let K : ℤ := 2*(M:ℤ)*N
  have hm : 0 < (M:ℤ) := by exact_mod_cast hM
  have hk : 0 < K := mul_pos (mul_pos (by decide) hm) hN
  let H := 4*K+1
  have hg : 4*K < H := by unfold H; omega
  let b := fun i : UnitSlots n => i.1
  let d := fees H (table (side b))
  let R := rate H (table (side b)).length
  let D := 2*(M:ℤ)
  have hD : 0 < D := mul_pos (by decide) hm
  have hr : 0 < R := (rates hk hg _).1
  refine ⟨n,f,d,D,hD,fun i => lt_of_lt_of_le (by decide : (0:ℤ) < 2)
    (parameters hk hg (twoBound (side b)) i).1,?_⟩
  intro s L hl
  have hx : L ≤ K := by rw [show K=N*D by unfold D K;ring];exact hl
  rw [shortPrice (side b) _ hk hg hx,
    labelled he hf (precise b f hk hg) s (L*R) (mul_le_mul_of_nonneg_right hx hr.le)]
  apply exists_congr
  intro x
  have he : R*(2*(n x:ℤ)) = D*(w x:ℤ)*R := by
    unfold n D
    rw [Nat.cast_mul]
    ring
  rw [he,mul_le_mul_iff_left₀ hr]

end
end ParallelTrace
