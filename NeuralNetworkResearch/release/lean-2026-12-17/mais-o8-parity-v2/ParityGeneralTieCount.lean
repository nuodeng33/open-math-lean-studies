import ParityGeneralFields
/-! # Lattice separation bounds the number of negative ties without needing a gcd -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def negTies (L : ℕ) (U : Hidden) : Finset (Datum L) :=
  univ.filter fun i => c i < p i ∧ g U i = 0

variable {U : Hidden} {l : ℝ}

theorem tie_eq (hs : widthShape L U l) (hb : U.2.1 ≠ 0)
    {i : Datum L} (h : g U i = 0) : (p i:ℝ)+l*c i=hR L := by
  rw [shape_gate hs] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hb)

theorem tie_coin_big (hs : widthShape L U l) (hb : U.2.1 ≠ 0)
    (hl : -1/2 < l) (hl' : l < 0) {i : Datum L} (h : g U i = 0) : 3 ≤ c i := by
  have he := tie_eq hs hb h
  have hc : 0 < (c i:ℝ) := by exact_mod_cast (encoded i).2.1
  have hf : hR L < p i := by
    linarith only [he,mul_neg_of_neg_of_pos hl' hc]
  have hx : hR L+1 ≤ p i := by
    have hn : ceiling L < p i := by exact_mod_cast hf
    exact_mod_cast Nat.succ_le_of_lt hn
  by_contra! hn
  have hc' : (c i:ℝ) ≤ 2 := by exact_mod_cast (show c i ≤ 2 by omega)
  nlinarith only [he,hx,mul_lt_mul_of_pos_right hl hc,hc']

theorem tied_coin_inj (hs : widthShape L U l) (hb : U.2.1 ≠ 0)
    {i j : Datum L} (hi : g U i = 0) (hj : g U j = 0) (hc : c i = c j) : i = j := by
  have h₁ := tie_eq hs hb hi
  have h₂ := tie_eq hs hb hj
  rw [hc] at h₁
  have he : p i = p j := by exact_mod_cast (show (p i:ℝ) = p j by linarith only [h₁,h₂])
  have hx := encoded i
  exact (encoding_bijective (p i) (c i) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1).unique
    ⟨rfl,rfl⟩ ⟨he.symm,hc.symm⟩

theorem tied_coin_gap (hs : widthShape L U l) (hb : U.2.1 ≠ 0)
    (hl : -1/2 < l) (hl' : l < 0) {i j : Datum L} (hi : g U i = 0) (hj : g U j = 0)
    (hc : c i < c j) : c i+3 ≤ c j := by
  have h₁ := tie_eq hs hb hi
  have h₂ := tie_eq hs hb hj
  have hd : 0 < (c j:ℝ)-c i := sub_pos.mpr (by exact_mod_cast hc)
  have he : (p i:ℝ) < p j := by linarith only [h₁,h₂,mul_neg_of_neg_of_pos hl' hd]
  have hp : (p i:ℝ)+1 ≤ p j := by exact_mod_cast (show p i < p j by exact_mod_cast he)
  by_contra! hn
  have hf : (c j:ℝ) ≤ c i+2 := by exact_mod_cast (show c j ≤ c i+2 by omega)
  nlinarith only [h₁,h₂,hp,hf,mul_lt_mul_of_pos_right hl hd]

def lattice (L : ℕ) (i : Datum L) := c i+ceiling L-p i

theorem lattice_eq (hs : widthShape L U l) (hb : U.2.1 ≠ 0)
    (hl : -1/2 < l) {i : Datum L} (h : g U i = 0) :
    (lattice L i:ℝ) = (1+l)*(c i:ℝ) := by
  have he := tie_eq hs hb h
  have hf : p i ≤ c i+ceiling L := by
    exact_mod_cast (show (p i:ℝ) ≤ c i+hR L by
       linarith only [he,mul_nonneg (show 0 ≤ 1+l by linarith only [hl]) (Nat.cast_nonneg (c i) : 0 ≤ (c i:ℝ))])
  unfold lattice
  rw [Nat.cast_sub hf]
  push_cast
  linarith only [he]

theorem tie_count (hs : widthShape L U l) (hb : U.2.1 ≠ 0) (hl : -1/2 < l) (hl' : l < 0) (hL : 8 ≤ L) :
    ((negTies L U).card : ℝ) ≤ (hR L-1)/2 := by
  let h := ceiling L
  let N := negTies L U
  have hQ (i : Datum L) (hi : i ∈ N) : c i < p i ∧ g U i = 0 := (mem_filter.mp hi).2
  have he (i : Datum L) (hi : i ∈ N) : 2 ≤ lattice L i ∧ lattice L i ≤ h-1 := by
    have hti := (hQ i hi).2
    have hp := (hQ i hi).1
    have hh : (3:ℝ) ≤ c i := by exact_mod_cast tie_coin_big hs hb hl hl' hti
    have hq := lattice_eq hs hb hl hti
    have hR' : (1:ℝ) < lattice L i := by
      nlinarith only [hq,mul_lt_mul_of_pos_right hl (show 0 < (c i:ℝ) by linarith only [hh]),hh]
    have hl₁ : 1 < lattice L i := by exact_mod_cast hR'
    exact ⟨by omega,by unfold lattice h;omega⟩
  have hc : N.card ≤ (Icc 1 ((h-1)/2) : Finset ℕ).card := by
    apply card_le_card_of_injOn (fun i => lattice L i / 2)
    · intro i hi
      have hh := he i hi
      apply Finset.mem_Icc.mpr
      change 1 ≤ lattice L i / 2 ∧ lattice L i / 2 ≤ (h-1)/2
      constructor <;> omega
    · intro i hi j hj hmem
      change lattice L i / 2 = lattice L j / 2 at hmem
      have hti := (hQ i hi).2
      have htj := (hQ j hj).2
      rcases lt_trichotomy (c i) (c j) with hc|hc|hc
      · have hp := tied_coin_gap hs hb hl hl' hti htj hc
        have h' : (c j:ℝ)-c i ≥ 3 := le_sub_iff_add_le.mpr (by norm_cast;omega)
        have hh₁ := lattice_eq hs hb hl hti
        have hh₂ := lattice_eq hs hb hl htj
        have hq : (lattice L i:ℝ)+1 < lattice L j := by
          nlinarith only [hh₁,hh₂,h',mul_lt_mul_of_pos_right hl (show 0 < (c j:ℝ)-c i by linarith)]
        have he : lattice L i+1 < lattice L j := by exact_mod_cast hq
        omega
      · exact tied_coin_inj hs hb hti htj hc
      · have hp := tied_coin_gap hs hb hl hl' htj hti hc
        have h' : (c i:ℝ)-c j ≥ 3 := le_sub_iff_add_le.mpr (by norm_cast;omega)
        have hh₁ := lattice_eq hs hb hl hti
        have hh₂ := lattice_eq hs hb hl htj
        have hq : (lattice L j:ℝ)+1 < lattice L i := by
          nlinarith only [hh₁,hh₂,h',mul_lt_mul_of_pos_right hl (show 0 < (c i:ℝ)-c j by linarith)]
        have he : lattice L j+1 < lattice L i := by exact_mod_cast hq
        omega
  rw [Nat.card_Icc] at hc
  have hh : 0 < h := by have := half_width hL;unfold h;omega
  have hz : 2*N.card+1 ≤ h := by omega
  have ht : (2:ℝ)*N.card+1 ≤ hR L := by exact_mod_cast hz
  linarith only [ht]

#print axioms tie_count


end MAIS.CoinLine.ParityGeneral
