import FermatWordUniform

namespace FermatWord
noncomputable section

variable {d : ℕ} [NeZero d] {I : Type} [Fintype I]

abbrev Words (d : ℕ) := ZMod d → ℤ

def atomAt (a : ZMod d) : Words d := fun x => if x = a ∧ a ≠ 0 then 1 else 0

def generators (d : ℕ) [NeZero d] : Set (Words d) :=
  {z | ∃ a : ZMod d, a ≠ 0 ∧
    (z = atomAt a + atomAt (-a) ∨
     (2 • a = 0 ∧ z = atomAt a) ∨
     ∃ p : ℕ, p.Prime ∧ p * addOrderOf a ∣ d ∧ z = atomAt a - push p atomAt a)}

def standard (d : ℕ) [NeZero d] : AddSubgroup (Words d) :=
  AddSubgroup.closure (generators d)

def Deleted (a : I → ZMod d) : Prop :=
  ∃ S : Finset I, S.Nonempty ∧ (∑ i ∈ S, atomAt (a i)) ∈ standard d

def residueClass (a : ZMod d) : Words d ⧸ standard d :=
  QuotientAddGroup.mk' (standard d) (atomAt a)

theorem zero_rule {z : Words d} (hz : z ∈ generators d) :
    QuotientAddGroup.mk' (standard d) z = 0 :=
  (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.subset_closure hz)

theorem full_order (a : ZMod d) (p : ℕ) (hd : p ∣ d) (ha : p ∣ a.val) :
    p * addOrderOf a ∣ d := by
  have h : addOrderOf a = d / d.gcd a.val := by
    simpa using (ZMod.addOrderOf_coe a.val (NeZero.ne d))
  rw [h]
  obtain ⟨r,hr⟩ := Nat.dvd_gcd hd ha
  refine ⟨r,?_⟩
  calc
    d = (d / d.gcd a.val) * d.gcd a.val :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    _ = p * (d / d.gcd a.val) * r := by
      conv_lhs => rhs; rw [hr]
      ac_rfl

theorem residue_odd (a : ZMod d) : residueClass (-a) = -residueClass a := by
  by_cases h : a = 0
  · have h0 : atomAt (0:ZMod d) = 0 := by ext x; simp [atomAt]
    simp [h,residueClass,h0]
  · have hp : atomAt a + atomAt (-a) ∈ generators d :=
      ⟨a,h,Or.inl rfl⟩
    have hh := zero_rule hp
    rw [map_add,add_comm] at hh
    exact eq_neg_of_add_eq_zero_left hh

theorem residue_dist : Distributed (residueClass (d := d)) := by
  intro p hp hpd a hne hpa
  have hg : atomAt a - push p atomAt a ∈ generators d :=
    ⟨a,hne,Or.inr (Or.inr ⟨p,hp,full_order a p hpd hpa,rfl⟩)⟩
  have h := zero_rule hg
  rw [map_sub,sub_eq_zero] at h
  unfold residueClass
  rw [h]
  simp only [push,map_sum,apply_ite (QuotientAddGroup.mk' _),map_zero]

omit [Fintype I] in
theorem deleted_of_removable {a : I → ZMod d} (hr : Removable a) : Deleted a := by
  obtain ⟨S,hs,h⟩ := hr
  have hm := h _ residueClass residue_dist residue_odd
  unfold residueClass at hm
  rw [← map_sum] at hm
  exact ⟨S,hs,(QuotientAddGroup.eq_zero_iff _).mp hm⟩

def conductor (a : I → ZMod d) : ℕ := Finset.univ.lcm (fun i => addOrderOf (a i))

theorem reduced_bound (I : Type) [Fintype I] :
    ∃ D : ℕ, 0 < D ∧ ∀ {d : ℕ} [NeZero d] (a : I → ZMod d),
      (∀ i, a i ≠ 0) → Raw a → ¬ Deleted a → conductor a ∣ D := by
  obtain ⟨D,hD,h⟩ := finite_denominator I
  refine ⟨D,hD,?_⟩
  intro d _ a hn hb hx
  have hy := h a hn hb (fun hh => hx (deleted_of_removable hh))
  apply Finset.lcm_dvd
  intro i _
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul]
  have ht := (ZMod.natCast_eq_zero_iff _ d).mpr (hy i)
  rwa [Nat.cast_mul,ZMod.natCast_zmod_val] at ht

end
end FermatWord
