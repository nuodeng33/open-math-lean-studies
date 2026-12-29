module

public import RankCompetition.TR05.JetCircuitCaps

/-! At size 3q the last s small rows feed the first s large rows.
Their secondary targets lie beyond the first 2s rows. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Circuit.EqualRows

theorem zero {n q s r : ℕ} (hq : 3 ≤ q) (hn : n = 3*q) (hr : r = n*q+s)
    (hp : 0 < s) (hs : s+2 ≤ q ∨ (q = 3 ∧ s = 2)) : Scheduled n n n r := by
  have hd : s < n := by omega
  have he : 3*s < n := by omega
  let L := routes n q s s (3*s) hd he (fun i => decide (n ≤ i.val+s)) (decide (q = 3))
  have hm (i : Fin n) : L.marked i ↔ n ≤ i.val+s := by
    unfold L
    rw [route_mark]
    simp
  have hw (i : Fin n) : L.size i = if i.val < s then q+1 else q :=
    route_size (by omega) i
  have hv (i : Fin n) : (L.main i).val = i.val+s ∨ (L.main i).val+n = i.val+s :=
    rotate_cases hd i
  have hlo := zero_low hq hn hr (show s ≤ q by omega)
  refine ⟨Fin n, inferInstance,L,Fintype.card_fin _,?_⟩
  constructor
  · intro i
    simp only [L,routes,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    split_ifs <;> omega
  · intro i
    simp [L,routes]
    omega
  · rw [hr]
    exact count hd.le _ hw
  · exact route_split (by omega) hp hr
  · exact rotate_ne hd hp
  · intro i _
    exact ⟨rotate_ne he (by omega) i,rotations_apart he hd (by omega) i⟩
  · intro i j _ _ hij
    exact (rotation n (3*s) he).injective hij
  · exact route_width (by omega) (by omega)
  · intro i
    dsimp only
    have v := hv i
    rw [hw]
    by_cases hc : (L.main i).val < s
    · have hi : n ≤ i.val+s := by omega
      have hlow : ¬i.val < s := by omega
      have hy := zero_high hq hn hr hs
      simp only [hc,↓reduceIte]
      by_cases ht : q = 3
      · simpa [L,Layout.primary,routes,hi,hlow,ht] using hy
      · simpa [L,Layout.primary,routes,hi,hlow,ht] using hy
    · have hi : ¬n ≤ i.val+s := by omega
      simp only [hc,↓reduceIte]
      by_cases hh : i.val < s
      · simpa [L,Layout.primary,routes,hi,hh] using hlo.1
      · have hl := hlo.2
        have : r-q+(q-1)^2 ≤ (n-q)*(n-q) := by omega
        simpa [L,Layout.primary,routes,hi,hh] using this
  · intro i k hk hik
    have vi := hv i
    have vk : (L.side k).val = k.val+3*s ∨ (L.side k).val+n = k.val+3*s :=
      rotate_cases he k
    rw [hm] at hk
    rw [hik] at vi
    have h1 : ¬i.val < s := by omega
    have h2 : ¬k.val < s := by omega
    have h3 : ¬(L.side k).val < s := by omega
    have h4 : ¬n ≤ i.val+s := by omega
    rw [hw, hw, hw]
    simp only [h1,h2,h3,↓reduceIte]
    refine ⟨by omega, Or.inl (by omega),?_⟩
    by_cases ht : q = 3
    · simpa [L,Layout.primary,Layout.second,routes,h1,h2,h4,hk,ht] using hlo.2
    · simpa [L,Layout.primary,Layout.second,routes,h1,h2,h4,hk,ht] using hlo.2

end RankCompetition.TR05.Jet.Circuit.EqualRows
