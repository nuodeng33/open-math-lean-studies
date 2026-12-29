import DyadRoot

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def Link (x : ℕ → G) (y : ℕ → H) (a : G) (b : H) : Prop :=
  ∃ (n : ℕ) (z : ℤ), a = z • x n ∧ b = z • y n

variable {x : ℕ → G} {y : ℕ → H}

theorem join {a c : G} {b d : H} (hx : Chain x) (hy : Chain y)
    (ha : Link x y a b) (hc : Link x y c d) : Link x y (a+c) (b+d) := by
  obtain ⟨i,z,rfl,rfl⟩ := ha
  obtain ⟨j,w,rfl,rfl⟩ := hc
  refine ⟨i+j,z*2^j+w*2^i,?_,?_⟩
  · rw [add_smul,mul_smul,mul_smul,shift hx i j,Nat.add_comm i j,shift hx j i]
  · rw [add_smul,mul_smul,mul_smul,shift hy i j,Nat.add_comm i j,shift hy j i]

theorem negative {a : G} {b : H} (h : Link x y a b) : Link x y (-a) (-b) := by
  obtain ⟨i,z,rfl,rfl⟩ := h
  exact ⟨i,-z,by rw [neg_smul],by rw [neg_smul]⟩

theorem single {b : H} (hx : Chain x) (hy : Chain y) (h : x 0 ≠ 0)
    (hd : Link x y 0 b) : b = 0 := by
  obtain ⟨i,z,e,rfl⟩ := hd
  have hz := addOrderOf_dvd_iff_zsmul_eq_zero.mpr e.symm
  rw [exactOrder hx h i] at hz
  have hv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (killed hy i)
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mp ((Int.natCast_dvd_natCast.mpr hv).trans hz)

theorem uniqueValue {a : G} {b c : H} (hx : Chain x) (hy : Chain y) (h : x 0 ≠ 0)
    (hb : Link x y a b) (hc : Link x y a c) : b = c := by
  have hle := join hx hy hb (negative hc)
  rw [add_neg_cancel] at hle
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact single hx hy h hle)

def domain (hx : Chain x) (hy : Chain y) : AddSubgroup G where
  carrier := {a | ∃ b, Link x y a b}
  zero_mem' := ⟨0, 0,0, by rw [zero_smul],by rw [zero_smul]⟩
  add_mem' := by
    rintro a c ⟨b,hb⟩ ⟨d,hd⟩
    exact ⟨b+d,join hx hy hb hd⟩
  neg_mem' := by
    rintro a ⟨b,hb⟩
    exact ⟨-b,negative hb⟩

def graphMap (hx : Chain x) (hy : Chain y) (h : x 0 ≠ 0) : domain hx hy →+ H where
  toFun a := Classical.choose a.property
  map_zero' := single hx hy h (Classical.choose_spec (0 : domain hx hy).property)
  map_add' a b := uniqueValue hx hy h (Classical.choose_spec (a+b).property)
    (join hx hy (Classical.choose_spec a.property) (Classical.choose_spec b.property))

end Dyad
