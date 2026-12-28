module

public import LogRank.GradeRound
public import LogRank.DeepIteration

/-! Iterate the exact fits and the support bound on a common alphabet for all anchors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a : ℕ}
set_option exponentiation.threshold 70000


variable {g : X → Y → Bool}


variable [Fintype X]

theorem iterate (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hr : (Paths.signed g).rank ≤ b^k) (hkK : k ≤ K)
    (hd : lastLength j K + lastLength j K + 1 ≤ b)
    (h : State g z w T b v t (j+10) K B C) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k*j) T U ∧ State g z' u U b v (t+j) 10 (lastLength j K)
        ((8*k)^j*B) (C+stepCost k*(2*k*j)) := by
  induction j generalizing t K B C Z T with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero C,pow_zero,one_mul]
    exact ⟨Z,inferInstance,w,z,T,Counts.self h.2.2.2.1 _,h⟩
  | succ j ih =>
    have ht : 2*K ≤ lastLength (j+1) K := two_k_le le_rfl
    obtain ⟨V,inst,u,z',U,hc,hs⟩ := advance_fit hk hkK hv hb hr (by omega) (by omega) h
    rw [show j+1+10-1 = j+10 by omega] at hs
    rw [lastLength] at hd
    obtain ⟨V',inst',u',z'',U',hc',hs'⟩ := ih (by omega) hd hs
    rw [show t+1+j = t+(j+1) by omega] at hs'
    rw [Nat.mul_succ,Nat.add_comm (2*k*j),Nat.mul_add (stepCost k),← Nat.add_assoc C,
      pow_succ, Nat.mul_assoc ((8*k)^j)]
    exact ⟨V',inst',u',z'',U',hc.trans hc',hs'⟩

variable [Fintype Y] [Nonempty Y]

theorem begin_chart (v : ℕ) (h₂ : 2 ≤ b) (hr : (bitMatrix g).rank ≤ b^m) :
    ∃ z : X → Fin (Paths.signed g).rank → ℝ,
      State g z (fun _ => 1) (fun _ => univ) b v 0 (m+1+10) (m+1) (m+1) (m+1+1) := by
  obtain ⟨z,hz,hT,hrow,hfit⟩ := deep_start v h₂ hr
  exact ⟨z,by omega,fun _ => ⟨le_rfl,Nat.succ_pos m⟩,width_start z h₂ hz,hT,hrow,
    fun i y hy => fits_start (hfit i y hy)⟩

theorem rich (hv : (2*(m+1)+2)^65536 ≤ v) (hb : b = v^(m+1))
    (hr : (bitMatrix g).rank ≤ b^m) : Angle.Rich (b^1201) g := by
  have hk : 1 ≤ m+1 := by omega
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk hv hb)
  have hsign := (Paths.signed_rank g).trans (initial_size hr h₂)
  have hd := budget_length hk hv hb
  rw [← length_eq] at hd
  obtain ⟨z,hz⟩ := begin_chart v h₂ hr
  obtain ⟨V,inst,u,z',U,hC,_,hu,hW,_,hen,hrep⟩ :=
    Grade.iterate hk hv hb hsign le_rfl hd hz
  rw [Nat.zero_add] at hen
  exact rich_active h₂ (last_pos _ hk) (by omega) hu hW (budget_grade hk hv hb)
    (budget_count hk hv hb) hC (fun x => (hen x).trans (allowance_final hb h₂))
    (fun x y hy => (hrep x y hy).represents)

end LogRank.Grade
