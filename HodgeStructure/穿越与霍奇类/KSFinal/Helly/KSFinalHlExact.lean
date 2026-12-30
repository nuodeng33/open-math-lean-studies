import KSFinalHlRegroup

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {r : ℕ} {W : Tag r→Word}

theorem Team.short (h : Team r W) (I : Finset (Tag r)) (hc : I.card<r+2) :
    Best (r+2) (∑ i∈I,W i) I.card := by
  have he : ∃ j : Tag r, j∉I := by
    by_contra! hn
    have hx := Finset.eq_univ_of_forall hn
    rw [hx,Finset.card_univ,Fintype.card_fin] at hc
    exact (Nat.lt_irrefl _ hc)
  obtain ⟨j,hj⟩ := he
  exact h.price hj

theorem Team.individual (h : Team r W) (i : Tag r) : Best (r+2) (W i) 1 := by
  simpa using h.short {i} (by simp)

theorem sharp (r : ℕ) : ∃ W : Tag r→Word,
    (∀ i, (W i).card=4 ∧ (∀ x∈W i,live (r+2) x) ∧ allSigns (r+2) (W i) ∧
      Best (r+2) (W i) 1) ∧
    (∀ I : Finset (Tag r), I.card<r+2 → Best (r+2) (∑ i∈I,W i) I.card) ∧
    Best (r+2) (∑ i,W i) (r+1) := by
  obtain ⟨W,h⟩ := team_exists r
  exact ⟨W,fun i => ⟨(h i).1,(h.one i).live_all,made_signs (h.one i).makes,
    h.individual i⟩,h.short,h.price_full⟩

def Sufficient (a h : ℕ) :=
  ∀ {ι : Type} (I : Finset ι) (S : ι→Word) (n : ι→ℕ), (∀ i∈I, Best a (S i) (n i)) →
    (∀ J⊆I, J.card≤h → Best a (∑ i∈J,S i) (∑ i∈J,n i)) →
    Best a (∑ i∈I,S i) (∑ i∈I,n i)

theorem upper (a : ℕ) : Sufficient a (max 2 a) :=
  fun _ _ _ h => (additivity h).mpr

theorem exact_helly (r : ℕ) : IsLeast {h | Sufficient (r+2) h} (r+2) := by
  refine ⟨?_,?_⟩
  · intro ι I S n hb
    have he := (additivity hb).mpr
    rw [max_eq_right (show 2≤r+2 by omega)] at he
    exact he
  intro m hm
  by_contra! hn
  obtain ⟨S,h,hp,hf⟩ := sharp r
  have hc := (show Sufficient (r+2) m from hm) Finset.univ S (fun _ => 1)
    (fun i _ => (h i).2.2.2) (fun J _ hJ => by simpa using hp J (hJ.trans_lt hn))
  have he := hc.2 hf.1
  simp [Tag] at he

end Helly
end
end KSFinal
