module

public import RankCompetition.TR05.JetTerminalRemain
public import RankCompetition.TR05.JetTerminalPlain
public import RankCompetition.TR05.JetTerminalShelf
public import RankCompetition.TR05.JetTerminalHidden

/-!
Construct one trial with surjective first projection and the required kernel dimension.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
variable {s j v : ℕ}

theorem use_corner {J : Type} [Fintype J] {M : Desk (Fin a) (Fin b) N}
    (ha : 0<a) (hb : 0<b) (hk : k≤a-j) (hl : L≤b)
    (h : Stock (back M) r (fun x t => a-j ≤ x.val ∨ L ≤ t.val))
    (x : J → Grid (Fin a) (Fin b)) (hx : ∀ l, x l ∈ back M)
    (hi : LinearIndependent ℝ (fun l => fun p : Fin k × Fin L =>
      x l (early ha 0 p.1.val, early hb 0 p.2.val))) :
    r + Fintype.card J ≤ finrank ℝ (back M) := by
  refine gain _ h x (fun p : Fin k × Fin L => (early ha 0 p.1.val,early hb 0 p.2.val)) hx ?_ hi
  intro p
  simp only [early,zero_add,Nat.mod_eq_of_lt (by omega : p.1.val<a),
    Nat.mod_eq_of_lt (by omega : p.2.val<b)]
  omega

theorem one_trial (ha : 0<a) (hb : 0<b) (hs : 0<s) (hsa : s<a) (hj : j<a)
    (hl : L+s+j=b) (he : v=s-(a-j)) (hd : a≤s+j)
    (hN : N=(a-s)+u) (hk : k=min (a-s) (a-j))
    (hp : u=0 → N≤(a-j)*L) (hm : 0<u → u<k ∧ N*u+1≤k*L) :
    ∃ z y w : Seed (Fin a) (Fin b), front (trial N s j u v z y w)=⊤ ∧
      finrank ℝ (Aux (Fin a) N) +
       ((a*b-(a-j)*(b-j)) + (if v=0 then s+(s-1)^2 else (a-j)*s) +
          (if u=0 then N else N*u+1)) ≤ finrank ℝ (trial N s j u v z y w) := by
  obtain ⟨y,w,hy,hw⟩ := shelf ha hb hs hsa hj hl he hd
  by_cases hu : u=0
  · subst u
    obtain ⟨z,hz⟩ := plain ha hb (by omega : 0<a-j) (by omega) (by omega) (hp rfl)
    have ht := base N s j 0 v z y w
    refine ⟨z,y,w,ht.simple,?_⟩
    rw [balance,ht.simple,finrank_top,ite_eq_left rfl]
    have H := use_corner ha hb (le_refl (a-j)) (by omega : L≤b) (hw ht)
      (fun p : Fin N => line z p.val) (fun p => ht.radial p.val p.isLt) hz
    rw [Fintype.card_fin] at H
    exact Nat.add_le_add_left H _
  obtain ⟨hu',hroom⟩ := hm (by omega)
  obtain ⟨z,d,hd',h₀,h₁,h₂,h₃⟩ := hidden ha hb (by omega : k≤s) hsa (by omega) hN
    (by omega) hu' (by omega) hroom
  have ht := base N s j u v z y w
  have hF := ht.full hy (by omega) h₀ h₂
  refine ⟨z,y,w,hF,?_⟩
  rw [balance,hF,finrank_top,ite_eq_right hu]
  have H := use_corner ha hb (by omega : k≤a-j) (by omega : L≤b) (hw ht) (piece z N d)
    (ht.pieces hy (by omega) h₀ (by omega) d hd' h₁) h₃
  have e : Fintype.card (Index N u) = N*u+1 := by
    simp only [Index,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.sub_add_cancel (by omega),mul_comm u]
  rw [e] at H
  exact Nat.add_le_add_left H _

end Terminal

end RankCompetition.TR05.Jet
