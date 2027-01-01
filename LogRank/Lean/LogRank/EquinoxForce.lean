module

public import LogRank.EquinoxPrice

/-! Large cost forces a balanced table which remains hard under further restrictions and has large nuclear norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Willow

def Forced (f : X → Y → Bool) (r b m : ℕ) (L C c : ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
    (l : I ↪ X) (p : J ↪ Y) (U : Finset I) (T : Finset J)
    (n : ℕ) (x : I → Fin n → ℝ) (y : J → Fin n → ℝ),
    let g := fun i j => f (l i) (p j)
    let v := norm g U T
    (commMatrix g).rank ≤ r ∧ Tied g L U T x y ∧ n ≤ r+1 ∧
    1 ≤ v ∧ v ≤ √((r:ℝ)+1) ∧
    Canopy.loss U T ≤ L * (log ((r:ℝ)+1) / 2 - log v) ∧
    Resistant (cut g U T) b m ∧
    log ((m:ℝ)+1) < C*√(shift r) + c*profile ((2*v)^2)

theorem forced (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ (L : ℝ) (a b m : ℕ),
        2 ≤ L → L * height r ≤ a → cost r (a+b) m < detCommComplexity f →
        Forced f r b m L C c := by
  obtain ⟨C,hC,H⟩ := Willow.leading hc
  refine ⟨C,hC,?_⟩
  intro r X Y _ _ f hf L a b m hL ha hd
  obtain ⟨I,J,fi,fj,ni,nj,l,p,hr,ht⟩ := restrict hf hd
  let g := fun i j => f (l i) (p j)
  obtain ⟨U,T,n,x,y,h,hn,hv,hb,hs⟩ := ranked (by linarith only [hL] : 0 < L) hr
  obtain ⟨hu,hw⟩ := selected_sides h.peak hr ha
  have hh : Resistant (cut g U T) b m := ht.pull hu hw
  have h₀ : (commMatrix (cut g U T)).rank ≤ r :=
    (rank_pullInputs g (Subtype.val : ↥U → I) (Subtype.val : ↥T → J)).trans hr
  have h₁ := H r _ _ _ h₀ _ (affordable (h.price hL))
  refine ⟨I,J,fi,fj,ni,nj,l,p,U,T,n,x,y,hr,h,hn,hv,hb,hs,hh,?_⟩
  apply lt_of_lt_of_le _ h₁
  exact Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hh.full 1)

end LogRank.Equinox
