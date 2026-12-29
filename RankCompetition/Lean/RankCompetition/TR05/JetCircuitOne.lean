module

public import RankCompetition.TR05.JetCircuitCaps

/-! At size 3q+1 a shift by the number of small rows puts all
small sources over large rows. The large-to-large sources are split. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Circuit.EqualRows

theorem one {n q s r : ℕ} (hq : 2 ≤ q) (hn : n = 3*q+1) (hr : r = n*q+s)
    (hp : n ≤ 2*s) (hs : s ≤ 2*q) : Scheduled n n n r := by
  have hd : n-s < n := by omega
  have he : s < n := by omega
  let L := routes n q s (n-s) s hd he (fun i => decide (i.val+(n-s)<s)) false
  have hm (i : Fin n) : L.marked i ↔ i.val+(n-s)<s := by
    unfold L
    rw [route_mark]
    simp
  have hw (i : Fin n) : L.size i = if i.val < s then q+1 else q :=
    route_size (by omega) i
  have hv (i : Fin n) : (L.main i).val = i.val+(n-s) ∨ (L.main i).val+n = i.val+(n-s) :=
    rotate_cases hd i
  have hlo := one_low hq hn hr hs
  have hhi := one_high hq hn hr hs
  refine ⟨Fin n, inferInstance,L,Fintype.card_fin _,?_⟩
  constructor
  · intro i
    simp [L,routes]
    split_ifs <;> omega
  · intro i
    simp [L,routes]
  · rw [hr]
    exact count he.le _ hw
  · exact route_split hq (by omega) hr
  · exact rotate_ne hd (by omega)
  · intro i hi
    rw [hm] at hi
    exact ⟨rotate_ne he (by omega) i,rotations_apart he hd (by omega) i⟩
  · intro i j _ _ hij
    exact (rotation n s he).injective hij
  · exact route_width (by omega) (by omega)
  · intro i
    dsimp only
    have v := hv i
    rw [hw]
    by_cases hc : (L.main i).val < s
    · simp only [hc,↓reduceIte]
      by_cases hh : i.val < s
      · have hi : i.val+(n-s)<s := by omega
        simpa [L,Layout.primary,routes,hi,hh] using hhi
      · have hi : ¬i.val+(n-s)<s := by omega
        simpa [L,Layout.primary,routes,hi,hh] using hhi
    · simp only [hc,↓reduceIte]
      have hh : i.val < s := by omega
      have hi : ¬i.val+(n-s)<s := by omega
      have : r-q+q^2 ≤ (n-q)*(n-q) := by omega
      simpa [L,Layout.primary,routes,hi,hh] using this
  · intro i k hk hik
    have vi := hv i
    have vk := rotate_cases he k
    change (L.side k).val = k.val+s ∨ (L.side k).val+n = k.val+s at vk
    rw [hm] at hk
    rw [hik] at vi
    have h1 : i.val < s := by omega
    have h2 : k.val < s := by omega
    have h3 : ¬(L.side k).val < s := by omega
    have h4 : ¬i.val+(n-s)<s := by omega
    rw [hw, hw, hw]
    simp only [h1,h2,h3,↓reduceIte]
    refine ⟨by omega, Or.inr (Or.inl ⟨by omega,?_⟩),?_⟩
    · simp [L,routes,h1,h4]
      omega
    · simpa [L,Layout.primary,Layout.second,routes,h1,h2,h4,hk] using hlo

end RankCompetition.TR05.Jet.Circuit.EqualRows
