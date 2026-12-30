import LedgerSchedule

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
open FiniteHodge
variable [DecidableEq C] {T : Finset C → ℕ} {N : ℤ}

def sameInside (w : C × I → ℤ) :=
  ∀ x y : C, ∀ v : I → ℤ, charge (fun i => w (x,i)) v = 0 ↔
           charge (fun i => w (y,i)) v = 0

theorem uniformInside (hN : 0 < N) (ht : OrderRule T N) :
    ∃ (n : Groups C → ℕ) (D : ℤ) (w : C × (UnitSlots n × Bool) → ℤ),
      0 < D ∧ (∀ p, 0 < w p ∧ 4 ∣ w p) ∧ sameInside w ∧
        ∀ s : Finset C, ∀ L : ℤ, L ≤ N*D →
          (cross Prod.fst w (s : Set C) L ↔
             D*(T s:ℤ) ≤ L) := by
  classical
  obtain ⟨n,f,d,D,hD,hp,h⟩ := schedule (e:=fun b : Groups C => b.val)
    hN (fun b => b.property) (fun b => T b.val) (fun b => ht.1 b.val)
  have aux (s : Finset C) (L : ℤ) (hl : L ≤ N*D) :
      one (tag f) d (s : Set C) L ↔ D*(T s:ℤ) ≤ L :=
    (h (s : Set C) L hl).trans (monotoneTarget ht hD hl s)
  have hn (c : C) : ¬ one (tag f) d {c} (N*D) := by
    intro he
    have hz : N < (T {c}:ℤ) := ht.2.1 {c} (by simp)
    have hu := (aux {c} (N*D) (le_refl _)).mp (by simpa using he)
    exact (mul_lt_mul_of_pos_left hz hD).not_ge (by rw [mul_comm N] at hu; exact hu)
  obtain ⟨w,hw,hd,hc⟩ := commonList (tag f) (mul_pos hN hD).le hp
  refine ⟨n,D,w,hD,hw,hd,?_⟩
  intro s L hl
  exact (hc _ _ hl).trans ((ParallelTrace.noSolo hl hn).trans (aux s L hl))

end
end ParallelTrace
