import HeptSplit

namespace Heptad
open Polynomial
noncomputable section

def compose (a b c : P) := ∃ x y i j p q : P, AB x y ∧ AC i p ∧ BC j q ∧
    a = x+i ∧ b = y+j ∧ c = p+q

theorem compose_ok {a b c : P} (h : compose a b c) : ok a b c := by
  obtain ⟨x,y,i,j,p,q,h1,h2,h3,rfl,rfl,rfl⟩ := h
  have w := plus (plus h1 h2) h3
  simpa using w

theorem compose_read {a b c : P} (h : compose a b c) : (3:ℤ) ∣ c.eval (-1) := by
  obtain ⟨x,y,i,j,p,q,h1,h2,h3,rfl,rfl,rfl⟩ := h
  have z := (read h2).2
  have w := (read h3).1
  simp only [eval_zero,zero_sub,dvd_neg] at z w
  rw [eval_add]
  exact dvd_add z w

theorem compose_exact (a b c : P) :
    compose a b c ↔ ok a b c ∧ (3:ℤ) ∣ c.eval (-1) := by
  refine ⟨fun h => ⟨compose_ok h,compose_read h⟩,?_⟩
  rintro ⟨ha,h⟩
  obtain ⟨i,j,p,q,hp,hq,rfl⟩ := split_last h
  have hb := minus ha (plus hp hq)
  simp only [add_zero,zero_add,sub_self] at hb
  exact ⟨a-i,b-j,i,j,p,q,hb,hp,hq,(sub_add_cancel ..).symm,(sub_add_cancel ..).symm,rfl⟩

theorem triple_cost (a : ℤ) :
    compose (C a) (C a) (C a) ↔ (3 : ℤ) ∣ a := by
  rw [compose_exact,eval_C]
  exact ⟨And.right,fun h => ⟨diagonal _,h⟩⟩

end
end Heptad
