module

public import RankCompetition.TR05.JetTerminalNetLastRow
public import RankCompetition.TR05.JetDuoOrbit

/-!
The last strip uses all but two rows as primary receivers. Cyclic balanced
lengths control the capacity of the single remaining receiver.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Last

variable {A B C r H s p : ℕ}

def network (ha : 3 ≤ A) (r : ℕ) : Net (Fin A) where
  n := Duo.load (r/A) r
  F i := (univ.erase i).erase (Duo.turn ha i)
  f := Duo.turn ha

variable (ha : 3 ≤ A) (r : ℕ)

theorem own (i : Fin A) : i ∉ (network ha r).F i := by simp [network]

theorem other (i : Fin A) : (network ha r).f i ∉ (network ha r).F i := by
  simp [network]

theorem keep (i : Fin A) : (network ha r).keep i = univ := by
  ext j
  simp only [Net.keep, network, mem_insert, mem_erase, mem_univ, and_true]
  tauto

theorem recv (i j : Fin A) :
    j ∈ (network ha r).F i ↔ (network ha r).f i ∈ (network ha r).F j := by
  simp only [network, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun h => h₂ ((Duo.turn ha).injective h).symm, Ne.symm h₁⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨Ne.symm h₂, fun h => h₁ (congrArg (Duo.turn ha) h.symm)⟩

theorem near (i : Fin A) :
    (network ha r).n i ≤ (network ha r).n ((network ha r).f i) + 1 := by
  have hl := Duo.load_cases (r/A) r i
  have hr := Duo.load_cases (r/A) r (Duo.turn ha i)
  change Duo.load (r/A) r i ≤ Duo.load (r/A) r (Duo.turn ha i) + 1
  omega

end Last

theorem final_strip {A B C r : ℕ} (ha : 4 ≤ A) (hab : A ≤ B) (hbc : B ≤ C)
    (hcr : C < r) (hbound : r*(A+B+C-2) ≤ A*B*C) (hwide : 3*A ≤ A*B-r)
    (hlast : (A-2)*(A*B-r-A)+2*A ≤ r) :
    ∃ D : Net (Fin A), D.Valid B C r := by
  obtain ⟨H,s,p,he,hm,hr,hs,hH,h₂,hc⟩ := Last.bounds ha hcr hbound hwide hlast
  have h₀ : 3 ≤ A := by omega
  have hq : r/A*A ≤ r := Nat.div_mul_le_self _ _
  have hq' : r < (r/A+1)*A := (Nat.div_lt_iff_lt_mul (by omega : 0 < A)).mp (by omega)
  let D := Last.network h₀ r
  have hcount : ∑ i, D.n i = r := Duo.load_sum h₀ hq hq'
  have hd (i) : D.f i ≠ i := Duo.distinct h₀ i
  have hz (i) : A*D.n i + Duo.residue r i = r + Duo.residue r (D.f i) :=
    Duo.step h₀ hq hq' i
  have hx (i : Fin A) : Duo.residue r i < A := Nat.mod_lt _ (by omega)
  have hw (i) : s+2 ≤ B-D.n (D.f i) ∧ 2*(B-D.n (D.f i)) ≤ D.n i+2 :=
    Last.width_bounds (hx _) (hx _) he hH h₂ (hz i) (hz (D.f i)) (hx _)
  have hsmall (i) : D.n i < B := by
    have ht := (hw (D.f.symm i)).1
    rw [Equiv.apply_symm_apply] at ht
    omega
  have hpos (i) : 0 < D.n i := by have := hw i; omega
  have hp := Last.charge hs hH hc
  have h₁ : A*(s+1) ≤ r :=
    (Nat.mul_le_mul_left _ (by omega : s+1 ≤ s+2)).trans (hH.trans (by omega))
  have hrow (i) : Last.Row D i B C :=
    Last.row D i (hd i) (Last.own h₀ r i) (Last.other h₀ r i) (Last.keep h₀ r i)
      hcount hsmall (by rw [Fintype.card_fin]; omega) hr hs (hw i).1 (hw i).2 (Last.near h₀ r i)
      (Last.strict he hc hp h₁ (hx _) (hx _) (hz i) (hz (D.f i)))
  have hnr : Fintype.card (Fin A) < r := by
    rw [Fintype.card_fin]
    exact (hab.trans hbc).trans_lt hcr
  exact ⟨D,hcount,hnr,hpos,hsmall,hd,Last.own h₀ r,
    Last.other h₀ r,Last.recv h₀ r,fun i => (hrow i).slots,fun i => (hrow i).left,
    fun i => (hrow i).active,fun i => (hrow i).extra,fun i => (hrow i).capacity,
    fun i => (hrow i).total⟩

end RankCompetition.TR05.Jet.Terminal
