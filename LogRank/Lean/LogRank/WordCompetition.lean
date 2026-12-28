module

public import LogRank.WordMenu

/-! Simultaneous empirical strategies and obstructions to a
single completion in this specified family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open StructureCompetition
variable {m d k : ℕ} {P : X → Fin m → Bool → Prop} {S : Finset X}

theorem loss_floor (P : X → Fin m → Bool → Prop) (S : Finset X) (hk : 0 < k) :
    0 ≤ loss P S k := by
  have hn : (goals S).Nonempty := ⟨0,Set.mem_insert _ _⟩
  exact (W_inf_nonneg (wordSet P) (goals_compact S) hn).trans
    (W_inf_le_W _ (goals_compact S) hn (fun _ => ⟨0,Set.mem_insert _ _⟩) hk)

theorem conflict {x y : X} {i : Fin m}
    (hh : Profile.Consistent P) (hx : x ∈ S) (hy : y ∈ S)
    (hf : P x i false) (ht : P y i true) :
    W_inf (wordSet P) (goals S) = 0 ∧ 1 ≤ loss P S 1 := by
  have hn : (goals S).Nonempty := ⟨0,Set.mem_insert _ _⟩
  have hv : ∀ D, Profile.Shattered P S D → D.card ≤ m :=
    fun D _ => (card_le_univ D).trans_eq (Fintype.card_fin _)
  constructor
  · exact le_antisymm ((W_inf_le_W _ (goals_compact S) hn
      (fun _ => ⟨0,Set.mem_insert _ _⟩) (price_pos m m)).trans (word_loss hh hv))
      (W_inf_nonneg (wordSet P) (goals_compact S) hn)
  by_contra! h
  obtain ⟨T,_,hc,he⟩ := (menu_criterion (k := 1) (by decide)
    (loss_floor _ _ (by decide)) h).mp le_rfl
  obtain ⟨u,hu,h₁⟩ := he x hx
  obtain ⟨v,hw,h₂⟩ := he y hy
  have h0 := card_le_one.mp hc u hu v hw
  subst v
  exact Bool.noConfusion ((h₁ i false hf).symm.trans (h₂ i true ht))

def budget (a d m : ℕ) := priceWords m (dimension a d)

variable {f : X → Fin m → Bool} {Q : X → Fin m → Prop} {c : ℝ} {n : ℕ}

theorem compatible_price (ht : 0 ≤ t) (hd : 0 < d)
    (hr : ∀ x, 8*(n*t)*(z x ⬝ᵥ z x) ≤ d) (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c)
    (S : Finset X) :
    loss (spec f Q) S (budget (Fintype.card Z) d m) = 0 :=
  le_antisymm
    (word_loss (spec_ok f Q) (fun _ => partial_vc ht hd hr hn hc))
    (loss_floor _ _ (price_pos _ _))

theorem competing_words {x y : X} {i : Fin m}
    (ht : 0 ≤ t) (hd : 0 < d)
    (hr : ∀ x, 8*(n*t)*(z x ⬝ᵥ z x) ≤ d) (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c)
    (hx : x ∈ S) (hy : y ∈ S) (hf : f x i = false) (hg : f y i = true) (h : Q y i) :
    (W_inf (wordSet (spec f Q)) (goals S) = 0 ∧ 1 ≤ loss (spec f Q) S 1) ∧
      loss (spec f Q) S (budget (Fintype.card Z) d m) = 0 :=
  ⟨conflict (spec_ok _ _) hx hy (i := i) ⟨hf,by simp⟩ ⟨hg,fun _ => h⟩,
    compatible_price ht hd hr hn hc S⟩

end LogRank.Angle
