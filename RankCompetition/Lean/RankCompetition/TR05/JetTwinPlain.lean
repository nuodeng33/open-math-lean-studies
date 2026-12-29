module

public import RankCompetition.TR05.JetTwinRelay

/-!
Test only the length combinations actually used by a rotation of the two consecutive block lengths.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Check

def lane (a b r u v : ℕ) : Bool :=
  decide (u+v ≤ a) && decide (r-v+(u-1)^2 ≤ (a-v)*(b-v))

def plain (a b n r : ℕ) : Bool :=
  let q := r/n
  let s := r%n
  decide (1 < n) && decide (n < r) && lane a b r q q &&
   (s==0 || (lane a b r q (q+1) && lane a b r (q+1) q &&
    (decide (2*s ≤ n) || lane a b r (q+1) (q+1))))

theorem rows_plain (h : plain a b n r = true) :
    ∃ L : Layout (Fin n), L.Valid a b r ∧ ∀ j, L.extra j = false := by
  simp only [plain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hn,hr⟩,hq⟩,hs⟩ := h
  let q := r/n
  let s := r%n
  have hp : 0 < q := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr (by omega)
  have hu : s < n := Nat.mod_lt _ (by omega)
  have hd : max s 1 < n := by omega
  let L := routes n q s (max s 1) (max s 1) hd hd (fun _ => false) false
  have hm (i : Fin n) : ¬L.marked i := by simp [L,route_mark]
  have hw (i : Fin n) : L.size i = if i.val < s then q+1 else q := route_size hp i
  have good (i : Fin n) : lane a b r (L.size i) (L.size (L.main i)) = true := by
    have hc : i.val+max s 1 = (L.main i).val ∨ i.val+max s 1 = (L.main i).val+n :=
      (rotate_cases hd i).imp Eq.symm Eq.symm
    rw [hw,hw]
    rcases hs with hz|⟨⟨hx,hy⟩,hz⟩
    · have he : s=0 := hz
      rw [ite_eq_right (show ¬i.val<s by omega),ite_eq_right (show ¬(L.main i).val<s by omega)]
      exact hq
    split <;> split
    · exact hz.resolve_left (by change ¬ 2*s ≤ n;omega)
    · exact hy
    · exact hx
    exact hq
  have hv (i) := Bool.and_eq_true_iff.mp (good i)
  refine ⟨L,?_,fun _ => rfl⟩
  constructor
  · intro i; simp [L,routes]; split <;> omega
  · intro i; simp [L,routes]
  · exact (count hu.le _ hw).trans (by rw [add_comm];exact Nat.mod_add_div _ _)
  · simpa [L,routes] using hr
  · exact rotate_ne hd (by omega)
  · intro i hi; exact (hm i hi).elim
  · intro i _ hi; exact (hm i hi).elim
  · exact fun i => of_decide_eq_true (hv i).1
  · intro i
    have hpr : L.primary i = (L.size i-1)^2 := by simp [L,routes,Layout.size,Layout.primary]
    dsimp only
    rw [hpr]
    exact of_decide_eq_true (hv i).2
  intro _ i hi;exact (hm i hi).elim

theorem sound_plain (h : plain a b n r = true) : Scheduled a b n r := by
  obtain ⟨L,hL,_⟩ := rows_plain h
  exact ⟨Fin n,inferInstance,L,Fintype.card_fin _,hL⟩

end Check

end RankCompetition.TR05.Jet.Twin
