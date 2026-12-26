module

public import RankCompetition.NR01.TransferScaleImages
public import RankCompetition.NR01.TransferScaleUniform

/-! The same triple of exceptional labels works at every
primitive power. Alternatively a support-preserving real
image exists simultaneously for every primitive power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r k : ℕ} {a : Term n}

def Exceptional (a : Term n) := ∀ k, Nat.Coprime k n → ¬Regular k a

lemma exceptional (hn : 0 < n) (ha : ¬Regular 1 a) : Exceptional a :=
  fun _ hk h => ha (fun i j => (h i j).change hn hk (Nat.coprime_one_left _))

theorem split (hn : 3 ≤ n) (h : Factors (slack n) r) :
    ∃ X : Fin r → Term n, Sparse X ∧
      ((∀ k, Nat.Coprime k n → ∃ Y, Image k X Y) ∨
        ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          Exceptional (X a) ∧ Exceptional (X b) ∧ Exceptional (X c)) := by
  obtain ⟨X,hX⟩ := sparse_exists hn h
  have hn' : 0 < n := by omega
  refine ⟨X,hX,?_⟩
  by_cases hd : ∀ l, Regular 1 (X l)
  · exact .inl fun k hk => hX.1.image hn' hk fun l i j =>
      (hd l i j).change hn' (Nat.coprime_one_left _) hk
  push Not at hd
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,c,hab,hac,hbc,hb,hc⟩ := hX.triple hn' (Nat.coprime_one_left _) ha
  exact .inr ⟨a,b,c,hab,hac,hbc,exceptional hn' ha,exceptional hn' hb,exceptional hn' hc⟩

end RankCompetition.NR01.Transfer.Scale
