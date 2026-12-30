import PrismProduct
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W H : Type*} [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
variable (b : V →ₗ[K] W →ₗ[K] H)
variable [FiniteDimensional K V] [FiniteDimensional K W]

def exactJet (u v : ℕ) :=
  ∃ M : Submodule K (Tri V), ∃ N : Submodule K (Tri W),
        closedJet M ∧ closedJet N ∧ mixed b M N ∧ jNeed M = u ∧ jNeed N = v

def canShade (u v : ℕ) :=
  ∃ T : Submodule K V, ∃ S : Submodule K W, mute b T S ∧
        u ≤ finrank K V + finrank K T ∧ v ≤ finrank K W + finrank K S

theorem observe (u v : ℕ) : exactJet b u v ↔ canShade b u v := by
  constructor
  · rintro ⟨M,N,_,_,hb,rfl,rfl⟩
    exact ⟨pure M,pure N,distinct b hb,extract_cap M,extract_cap N⟩
  · rintro ⟨T,S,h,h1,h2⟩
    obtain ⟨U,B,ht,hu,he⟩ := quota T h1
    obtain ⟨R,C,hs,hr,hf⟩ := quota S h2
    exact ⟨stock U B,stock R C,stock_ok hu,stock_ok hr,stock_pair b h U B R C ht hs,he,hf⟩

theorem realize_mute {T : Submodule K V} {S : Submodule K W} (h : mute b T S) :
    exactJet b (finrank K V + finrank K T) (finrank K W + finrank K S) :=
  (observe b _ _).mpr ⟨T,S,h,le_rfl,le_rfl⟩

end
end Sections
