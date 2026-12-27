module

public import FixedXC.Ramsey
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
A dense star in a finite colouring of transversals. The base transversal
admits many single-slot substitutions in every slot, all preserving its
colour. Multiplying by a free replacement value keeps the counting
argument valid for a zero or one slot index set as well.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Power

open Function

variable {C : Type} {N M k : ℕ}

/-- The legal substitutions in slot i. -/
def options [DecidableEq C] (f : (Fin N → Fin M) → C) (x : Fin N → Fin M) (i : Fin N) :
    Finset (Fin M) :=
  Finset.univ.filter (fun a ↦ f (update x i a) = f x)

private theorem fibre_size [DecidableEq C] (f : (Fin N → Fin M) → C)
    (b : (Fin N → Fin M) → Fin N) (x : Fin N → Fin M) (a : Fin M) :
    (Finset.univ.filter (fun p : (Fin N → Fin M) × Fin M ↦
      (b p.1, f p.1, update p.1 (b p.1) p.2) = (b x, f x, update x (b x) a))).card ≤
      (options f x (b x)).card := by
  apply Finset.card_le_card_of_injOn (fun p ↦ p.1 (b x))
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj (Finset.mem_filter.mp hp).2 |>.imp_right Prod.mk.inj
    rw [h₁] at h₃
    have h := congrArg (fun y ↦ update y (b x) (p.1 (b x))) h₃
    simp only [update_idem, update_eq_self] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h ▸ h₂⟩
  · intro p hp q hq heq
    have h := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    have h₀ := (Prod.mk.inj (Finset.mem_filter.mp hp).2).1
    obtain ⟨h₁,_,h₂⟩ := (Prod.mk.inj h).imp_right Prod.mk.inj
    rw [← h₁, h₀] at h₂
    have h₃ := congrArg (fun y ↦ update y (b x) (p.1 (b x))) h₂
    simp only [update_idem, update_eq_self] at h₃
    change p.1 (b x) = q.1 (b x) at heq
    rw [heq, update_eq_self] at h₃
    have h₄ := congrFun h₂ (b x)
    simp only [update_self] at h₄
    exact Prod.ext h₃ h₄

/-- A single slot witness is chosen for each bad transversal. Overwriting
that slot gives an injection on each fibre once the overwritten value is known. -/
theorem star [Fintype C] (f : (Fin N → Fin M) → C) (h : N * Fintype.card C * k < M) :
    ∃ (x : Fin N → Fin M) (u : Fin N → Fin k ↪ Fin M),
      ∀ i l, f (update x i (u i l)) = f x := by
  classical
  have hh : ∃ x, ∀ i, k ≤ (options f x i).card := by
    by_contra! hbad
    choose b hb using hbad
    let g (p : (Fin N → Fin M) × Fin M) := (b p.1, f p.1, update p.1 (b p.1) p.2)
    have hc : Fintype.card (Fin N × C × (Fin N → Fin M)) * k <
        Fintype.card ((Fin N → Fin M) × Fin M) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      calc
        _ = M ^ N * (N * Fintype.card C * k) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left h (pow_pos (Nat.zero_le _ |>.trans_lt h) _)
    obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hc
    obtain ⟨⟨x,a⟩,hp⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hy)
    rw [← (Finset.mem_filter.mp hp).2] at hy
    exact ((hy.trans_le (fibre_size f b x a)).asymm (hb x))
  obtain ⟨x,hx⟩ := hh
  let u (i : Fin N) : Fin k ↪ Fin M := (Fin.castLEEmb (hx i)).trans
    ((options f x i).orderEmbOfFin rfl).toEmbedding
  exact ⟨x,u,fun i l ↦ (Finset.mem_filter.mp
    (Finset.orderEmbOfFin_mem (options f x i) rfl (Fin.castLE (hx i) l))).2⟩

end FixedXC.Power
