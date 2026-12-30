import TidePile

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

variable {I : Type} [Fintype I]

theorem in_block {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) (hn : 9*p^2 ≤ n)
    (b : I) (i : ZMod n) (z : ℚ) (hz : z=1 ∨ z= -1) :
    ∃ u v w : I → Vec n, feasible p c u v w ∧ exclusive p c u v w ∧
       u b=weight p (spot i z) ∧ v b= -pressure p c (spot i z) ∧ w b=0 ∧
       bundle u v w = limit p c := by
  classical
  let x := spot i z
  let u := fun j => if j=b then weight p x else 0
  let v := fun j => if j=b then -pressure p c x else 0
  let w := fun _ : I => (0:Vec n)
  have hu : u b=weight p x := by simp [u]
  have hv : v b= -pressure p c x := by simp [v]
  have ha : atom x := ⟨i,by simpa [x,spot] using hz,fun j hj => by simp [x,spot,hj]⟩
  have he : exclusive p c u v w :=
    ⟨b,⟨x,ha,hu,hv,rfl⟩,fun j hj => by simp [u,v,w,hj]⟩
  refine ⟨u,v,w,?_,he,hu,hv,rfl,(exclusive_cost hp hc hn he).1⟩
  intro j
  by_cases hj : j=b
  · subst j
    rw [hu,hv]
    have hh := (attained hp hc hn i z hz).1
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
  · simp only [u,v,w,hj,ite_false]
    have hw : integral (0 : Vec n) := fun _ => whole_nul
    refine ⟨?_,hw,hw,hw⟩
    unfold relation
    rw [sub_zero,smul_zero,zero_add,map_zero,add_zero]
    funext k
    simp [lap,shift]

theorem shortest {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) (hn : 9*p^2 ≤ n)
    [Nonempty I] :
    IsLeast {L | ∃ u v w : I → Vec n, feasible p c u v w ∧ ¬(u=w ∧ v=w) ∧ bundle u v w=L}
      (limit p c) ∧
    ∀ u v w : I → Vec n, feasible p c u v w →
    ((¬(u=w ∧ v=w) ∧ bundle u v w ≤ limit p c) ↔ exclusive p c u v w) := by
  constructor
  · constructor
    · obtain ⟨b⟩ := (inferInstance : Nonempty I)
      obtain ⟨u,v,w,hf,he,_,_,_,hl⟩ := in_block hp hc hn b 0 1 (Or.inl rfl)
      exact ⟨u,v,w,hf,(exclusive_cost hp hc hn he).2,hl⟩
    · rintro L ⟨u,v,w,hf,hne,rfl⟩
      rcases le_total (limit p c) (bundle u v w) with h|h
      · exact h
      exact (exclusive_cost hp hc hn ((only hp hc hn hf h).resolve_left hne)).1.ge
  · intro u v w hf
    constructor
    · exact fun h => (only hp hc hn hf h.2).resolve_left h.1
    intro he
    have hx := exclusive_cost hp hc hn he
    exact ⟨hx.2,hx.1.le⟩

theorem short_81 (I : Type) [Fintype I] [Nonempty I] :
    IsLeast {L | ∃ u v w : I → Vec 81, feasible 3 2 u v w ∧ ¬(u=w ∧ v=w) ∧ bundle u v w=L}
      45 := by
  have h := (shortest (I:=I) (n:=81) (p:=3) (c:=2) (by decide) (by decide) (by decide)).1
  rw [show limit 3 2 = 45 by norm_num [limit]] at h
  exact h

end
end ShortLevel
