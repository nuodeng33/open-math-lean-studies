module

public import LogRank.SpreadReturn

/-! A single choice of independent labels from the mean number of distinct derivative columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {T : I → Y → Y} {ρ : Law I} {μ : Law Y}

theorem transfer_price {a b d r l K : ℕ} {μ : ℝ}
    (hd : 0 < d) (hh : a * d ≤ r*l)
    (he : (l:ℝ) ≤ (K:ℝ)^514 * μ * d) (hb : (b:ℝ) * μ ≤ K) :
    a*b ≤ r*K^515 := by
  have ht : (a:ℝ)*d ≤ (r:ℝ)*l := by exact_mod_cast hh
  have hx : (a:ℝ)*b ≤ (r:ℝ)*K^515 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < d)
    calc
      _ = (a:ℝ)*d*b := by ring
      _ ≤ r*((K:ℝ)^514 * μ * d)*b :=
        mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_left he (by positivity)))
          (by positivity)
      _ = r*(K:ℝ)^514 * ((b:ℝ)*μ) * d := by ring
      _ ≤ r*(K:ℝ)^514 * K * d := by gcongr
      _ = _ := by rw [pow_succ (K:ℝ) 514];ring
  exact_mod_cast hx

/-- Any distribution on the maps is allowed. They need not be permutations.
The hypothesis counts distinct response *columns*, averaged over the maps. -/
theorem transfer (ht : Resets ρ μ T) (f : X → Y → Bool) {K : ℕ} (hk : 0 < K)
    (h : E ρ (fun i => ((options T (word f) i).card:ℝ)) ≤ (K:ℝ)) :
    Divided f ((Paths.signed f).rank * K^515) := by
  let m := law μ (word f)
  obtain ⟨C,L,hc,hs,hl,ha,he⟩ := coset (binary_word X) m
  have hu : C ⊆ labels f := by
    intro z hz
    have hpos : 0 < (law μ (word f)).val z := mem_supp.mp (hs hz)
    obtain ⟨y,_,rfl⟩ := law_witness hpos
    exact in_labels _ _
  obtain ⟨c,hc'⟩ := hc
  apply divide_by_key (Subset.rfl : labels f ⊆ labels f) C c
  have hh := (return_count ht C c (word f)).trans h
  have h₁ : 0 ≤ ∑ z ∈ C, m.val z := sum_nonneg fun _ _ => nn _ _
  have h₂ := gain_bound ht hk h
  have h₃ := key_count hc' hu hl ha
  rw [width_labels] at h₃
  have h₄ : (L.card:ℝ) ≤ (K:ℝ)^514 * (∑ z ∈ C, m.val z) * C.card :=
    he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ h₁) (by positivity))
  exact transfer_price (card_pos.mpr ⟨c,hc'⟩) h₃ h₄ hh

end LogRank.Spread
