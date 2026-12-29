module

public import RankCompetition.TR05.JetTwinCaps

/-!
Use just one jet per short-axis coordinate and rotate the initial segment past itself.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

theorem route (ha : 2 ≤ a) (hq : 2 ≤ q) (hp : 2*p+2=a+t)
    (ht : t<4) (hs : 4*s ≤ a*t) (hb : b=2*q+p) :
    ∃ L : Layout (Fin a), L.Valid b b (a*q+s) ∧ (∀ i, L.extra i = false) := by
  have he : s<a := by have := Nat.mul_le_mul_left a (by omega : t ≤ 3);omega
  have hd : max s 1 < a := by omega
  let L := routes a q s (max s 1) (max s 1) hd hd (fun _ => false) false
  have hm (i : Fin a) : ¬L.marked i := by simp [L,route_mark]
  have hw (i : Fin a) : L.size i = if i.val < s then q+1 else q :=
    route_size (by omega) i
  have h₁ : 2*q ≤ b := by omega
  have h₂ : 2*q ≤ a*q := Nat.mul_le_mul_right _ ha
  have h₃ : a < a*q+s := by have := Nat.mul_le_mul_left a hq;omega
  obtain ⟨hl,hk,hh⟩ := caps ha hq hp ht hs hb
  have hrow (i : Fin a) :
      L.size i+L.size (L.main i) ≤ b ∧
      a*q+s-L.size (L.main i)+L.primary i ≤ (b-L.size (L.main i))*(b-L.size (L.main i)) := by
    have hc : i.val+max s 1 = (L.main i).val ∨ i.val+max s 1 = (L.main i).val+a :=
      (rotate_cases hd i).imp Eq.symm Eq.symm
    have hpr : L.primary i = (L.size i-1)^2 := by simp [L,routes,Layout.size,Layout.primary]
    rw [hpr,hw,hw,← sq]
    by_cases hz : 0<s
    · obtain ⟨hu,hv,hy⟩ := hk hz
      split <;> split
      · have hh' : a < 2*s := by omega
        obtain ⟨hz',hz''⟩ := hh hh'
        rw [Nat.add_sub_cancel]
        omega
      · rw [Nat.add_sub_cancel]
        omega
      · omega
      · omega
    simp only [show ¬i.val<s by omega,show ¬(L.main i).val<s by omega,ite_false]
    omega
  refine ⟨L,?_,fun i => rfl⟩
  constructor
  · intro i
    simp [L,routes]
    split <;> omega
  · intro i
    simp [L,routes]
  · exact count he.le _ hw
  · simpa [L,routes] using h₃
  · exact rotate_ne hd (by omega)
  · intro i hi; exact (hm i hi).elim
  · intro i _ hi; exact (hm i hi).elim
  · exact fun i => (hrow i).1
  · exact fun i => (hrow i).2
  intro _ i hi;exact (hm i hi).elim

theorem equal_tail (ha : 2 ≤ a) (hb : a+8 ≤ b)
    (hw : a*(a-2)^2 < 2*b+a-2) :
    ∃ L : Layout (Fin a), L.Valid b b (b*b*a/(b+b+a-2)) ∧ (∀ i, L.extra i = false) := by
  obtain ⟨q,p,t,s,he,hp,ht,hu,hs,_,hr⟩ := quarters ha hw (by omega)
  rw [hr]
  exact route ha (by omega) ht hu hs hp

end RankCompetition.TR05.Jet.Twin
