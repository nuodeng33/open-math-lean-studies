import QuestBoard
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin

namespace Quest

theorem rotation {q x : Nat} (hq : 0 < q) (hx : Nat.Coprime q x)
    (a r : Nat) (hr : r < q) :
    ∃ k : Nat, (a+k*x)%q = r := by
  let f : Fin q → Fin q := fun i => ⟨(a+i.val*x)%q,Nat.mod_lt _ hq⟩
  have hi : Function.Injective f := by
    intro i j eq
    have h : a+i.val*x ≡ a+j.val*x [MOD q] := congrArg Fin.val eq
    have h' := Nat.ModEq.cancel_right_of_coprime hx (h.add_left_cancel' a)
    exact Fin.ext (h'.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective hi (⟨r,hr⟩ : Fin q)
  exact ⟨k.val,congrArg Fin.val hk⟩

theorem centered {q x m : Nat} (hq : 2 ≤ q) (hm : 0 < m) (hx : Nat.Coprime q x)
    (t : Nat) :
    ∃ s, s ≡ t [MOD m] ∧ 0 < s*x%(m*q) ∧ s*x%(m*q) ≤ m := by
  let r := if t*x%m=0 then 1 else 0
  have hr : r < q := by unfold r;split <;> omega
  obtain ⟨k,hk⟩ := rotation (by omega : 0 < q) hx (t*x/m) r hr
  refine ⟨t+m*k, Nat.add_mul_mod_self_left _ _ _,?_⟩
  rw [Nat.mod_mul,Nat.add_mul,Nat.mul_assoc m, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hm,hk]
  have := Nat.mod_lt (t*x) hm
  unfold r
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

def blocks (m a b c q x : Nat) : Prop :=
  ∀ s : Nat, 0 < s*a%m → 0 < s*b%m → 0 < s*c%m → 0 < s*x%(m*q) →
    m*q ≤ (s*a%m+s*b%m+s*c%m)*q + s*x%(m*q)

theorem small {m a b c q x t : Nat} (hm : 0 < m) (hx : Nat.Coprime q x)
    (hit : narrow m a b c t) (h : blocks m a b c q x) : q ≤ 2 := by
  by_contra hb
  obtain ⟨s,hs,hpos,hlim⟩ := centered (by omega : 2 ≤ q) hm hx t
  obtain ⟨ha,hb',hc,hu⟩ := hit
  have req := h s ((hs.mul_right a).symm ▸ ha) ((hs.mul_right b).symm ▸ hb')
    ((hs.mul_right c).symm ▸ hc) hpos
  have ha' : s*a%m=t*a%m := hs.mul_right a
  have hb'' : s*b%m=t*b%m := hs.mul_right b
  have hc' : s*c%m=t*c%m := hs.mul_right c
  rw [ha',hb'',hc'] at req
  let u := t*a%m+t*b%m+t*c%m
  have hup : u < m := by unfold u;omega
  have ineq := Nat.mul_le_mul_left (m-u) (by omega : 3 ≤ q)
  rw [Nat.sub_mul,Nat.sub_mul] at ineq
  unfold u at ineq
  omega


theorem quotient {D r w q x : Nat}
    (per : (D=6 ∧ r=1 ∧ (w=1 ∨ w=2)) ∨ (D=12 ∧ r=2 ∧ (w=1 ∨ w=7)))
    (i j : Fin 19) (hx : Nat.Coprime q x)
    (h : blocks (19*D) D (r+D*i.val) (w+D*j.val) q x) : q ≤ 2 := by
  rcases per with ⟨rfl,rfl,h1|h2⟩ | ⟨rfl,rfl,h1|h2⟩
  · subst w
    exact small (by decide) hx (board0 i j) h
  · subst w
    exact small (by decide) hx (board1 i j) h
  · subst w
    exact small (by decide) hx (board2 i j) h
  · subst w
    exact small (by decide) hx (board3 i j) h

end Quest
