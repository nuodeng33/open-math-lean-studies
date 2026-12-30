import KSFinalAdLoss

namespace KSFinal
noncomputable section
namespace AdditiveCost
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {C : G→ℝ→Prop} {ι : Type} [Nonempty ι] (x : ι→G) (b : ι→ℝ)

/-- The minimum uniform slack of one global additive certificate is
    attained. The normalized savings over finite repeated requests may
    approach their supremum without ever attaining it. -/
theorem optimum (h : System C) (hs : ∃ ε, supports C x b ε) :
    IsLeast {ε | supports C x b ε} (sSup (rates C x b)) := by
  obtain ⟨ε,hε⟩ := hs
  have hb : BddAbove (rates C x b) := ⟨ε,rates_bound x b h hε⟩
  constructor
  · rw [Set.mem_ofPred_eq,loss x b h]
    intro I c hc
    rcases I.card.eq_zero_or_pos with hi|hi
    · have he := (loss x b h ε).mp hε I c hc
      simpa only [hi,Nat.cast_zero,zero_mul] using he
    have hm := le_csSup hb
      (show (returns b I-c)/I.card∈rates C x b from ⟨I,hi,c,hc,rfl⟩)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hi),mul_comm (sSup _)] at hm
    exact hm
  intro δ hδ
  exact csSup_le (rates_nonempty x b h) (rates_bound x b h hδ)

/-- In particular, no initial approximation is needed for nonnegative
    costs and uniformly bounded target prices. -/
theorem auto_optimum (h : System C) (hc : ∀ g c,C g c → 0≤c)
    {B : ℝ} (hb : ∀ i,b i≤B) :
    IsLeast {ε | supports C x b ε} (sSup (rates C x b)) := by
  apply optimum x b h
  exact ⟨B,0,fun g c h' => hc g c h',fun i => by simpa using hb i⟩

end AdditiveCost
end
end KSFinal
