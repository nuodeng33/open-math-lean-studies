import DyadReduce

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

def Joint (x : ι → ℕ → G) (y : ι → ℕ → H) (a : G) (b : H) : Prop :=
  ∃ (n : ℕ) (z : ι → ℤ), a = row x n z ∧ b = row y n z


theorem joint_join {a c : G} {b d : H} (hx : Test P x) (hy : Live P y)
    (ha : Joint x y a b) (hc : Joint x y c d) : Joint x y (a+c) (b+d) := by
  obtain ⟨i,z,rfl,rfl⟩ := ha
  obtain ⟨j,w,rfl,rfl⟩ := hc
  refine ⟨i+j,(fun a => z a * 2^j)+(fun a => w a * 2^i),?_,?_⟩
  · rw [addRow,raiseRow hx.live.1,Nat.add_comm i j,raiseRow hx.live.1]
  · rw [addRow,raiseRow hy.1,Nat.add_comm i j,raiseRow hy.1]

theorem joint_negative {a : G} {b : H} (h : Joint x y a b) : Joint x y (-a) (-b) := by
  obtain ⟨i,z,rfl,rfl⟩ := h
  exact ⟨i,-z,by rw [negRow],by rw [negRow]⟩

variable [Nonempty ι]

theorem joint_single {b : H} (hx : Test P x) (hy : Live P y)
    (hd : Joint x y 0 b) : b = 0 := by
  obtain ⟨i,z,e,rfl⟩ := hd
  exact preserve hx hy e.symm

theorem joint_uniqueValue {a : G} {b c : H} (hx : Test P x) (hy : Live P y)
    (hb : Joint x y a b) (hc : Joint x y a c) : b = c := by
  have hle := joint_join hx hy hb (joint_negative hc)
  rw [add_neg_cancel] at hle
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact joint_single hx hy hle)

omit [Nonempty ι] in
def joint_domain (hx : Test P x) (hy : Live P y) : AddSubgroup G where
  carrier := {a | ∃ b, Joint x y a b}
  zero_mem' := ⟨0, 0,0, by simp [row],by simp [row]⟩
  add_mem' := by
    rintro a c ⟨b,hb⟩ ⟨d,hd⟩
    exact ⟨b+d,joint_join hx hy hb hd⟩
  neg_mem' := by
    rintro a ⟨b,hb⟩
    exact ⟨-b,joint_negative hb⟩

def joint_graphMap (hx : Test P x) (hy : Live P y) : joint_domain hx hy →+ H where
  toFun a := Classical.choose a.property
  map_zero' := joint_single hx hy (Classical.choose_spec (0 : joint_domain hx hy).property)
  map_add' a b := joint_uniqueValue hx hy (Classical.choose_spec (a+b).property)
    (joint_join hx hy (Classical.choose_spec a.property) (Classical.choose_spec b.property))

end Dyad
