module

public import LogRank.TandemStart
public import LogRank.TandemStep

/-! The tuple length is independent of the number of state transitions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X Y S : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {m h q : ℕ}

def charge (m h : ℕ) := 1 + (h+1)*(2*m)

private theorem extend {n y a b c p j : ℕ}
    (hi : y ≤ 2^a * (n^j * b)) (hs : b ≤ 2^p * (n*c)) :
    y ≤ 2^(a+p) * (n^(j+1) * c) := by
  apply hi.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)).trans
  rw [pow_add,pow_succ]
  exact le_of_eq (by ring)

theorem run (P : X → Finset Y) (s₀ : S) (step : S → X → S)
    (live : ℕ → S → Finset X) (Inv : ℕ → S → Finset Y → Prop)
    (hm : 1 ≤ m) (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (h0 : live 0 s₀ = univ)
    (hstep : ∀ j < m, ∀ s T, T ⊆ live j s → T.Nonempty →
      ∃ x ∈ T, T.card ≤ 2^h * (T ∩ live (j+1) (step s x)).card)
    (hi : Inv 0 s₀ univ)
    (hn : ∀ j < m, ∀ s U x, Inv j s U → x ∈ live j s →
      Inv (j+1) (step s x) (U ∩ P x))
    (k j : ℕ) (hj : j ≤ m) :
    ∃ s U, Inv j s U ∧ Fintype.card Y^k * Fintype.card X^(2*m) ≤
      2^(q*k*(2*m)+j*charge m h) *
        (Fintype.card X^j * weight P (live j s) U k (2*m-j)) := by
  induction j with
  | zero =>
    refine ⟨s₀,univ,hi,?_⟩
    simpa only [h0,zero_mul,add_zero,pow_zero,one_mul,Nat.sub_zero] using
      start P k (show 1 ≤ 2*m by omega) hp
  | succ j ih =>
    obtain ⟨s,U,hI,hw⟩ := ih (by omega)
    let p := 2*m-(j+1)
    rw [show 2*m-j=p+1 by unfold p; omega] at hw
    have hw' : 0 < weight P (live j s) U k (p+1) :=
      Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hw))
    have hb : Progress (live j s) (fun x => live (j+1) (step s x)) h :=
      hstep j (by omega) s
    obtain ⟨x,hx,hx'⟩ := hb.step P U hw'
    refine ⟨step s x,U ∩ P x,hn j (by omega) s U x hI hx,?_⟩
    rw [Nat.succ_mul j (charge m h),← Nat.add_assoc]
    apply extend hw
    apply hx'.trans
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))

end LogRank.Tandem
