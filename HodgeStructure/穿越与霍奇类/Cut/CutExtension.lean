import CutReduction

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

def capDomain (hx : ∀ i, Chain (x i)) (hy : ∀ i, Chain (y i)) : AddSubgroup G where
  carrier := {a | ∃ b, Joint x y a b}
  zero_mem' := ⟨0, 0,0, by simp [row],by simp [row]⟩
  add_mem' := by
    rintro a c ⟨b,hb⟩ ⟨d,hd⟩
    exact ⟨b+d,closedJoint hx hy hb hd⟩
  neg_mem' := by
    rintro a ⟨b,hb⟩
    exact ⟨-b,joint_negative hb⟩

def capMap (hx : Cap P t x) (hy : ∀ i, Chain (y i)) (g : SumBefore P t y) :
    capDomain hx.chains hy →+ H where
  toFun a := Classical.choose a.property
  map_zero' := capUnique hx hy g (Classical.choose_spec (0 : capDomain hx.chains hy).property)
    ⟨0,0,by simp [row],by simp [row]⟩
  map_add' a b := capUnique hx hy g (Classical.choose_spec (a+b).property)
    (closedJoint hx.chains hy (Classical.choose_spec a.property) (Classical.choose_spec b.property))

theorem realizeCap [IsDivisibleBy H ℕ] (h : Cap P t x) (hy : ∀ i, Chain (y i))
    (g : SumBefore P t y) : ∃ f : G →+ H, ∀ i n, f (x i n) = y i n := by
  classical
  obtain ⟨f,hf⟩ := (Module.Baer.of_isDivisibleBy H).extension_property_addMonoidHom
    (capDomain h.chains hy).subtype (capDomain h.chains hy).subtype_injective (capMap h hy g)
  refine ⟨f,fun i n => ?_⟩
  have v : Joint x y (x i n) (y i n) :=
    ⟨n,(fun j => if j=i then 1 else 0),(oneRow x i n).symm,(oneRow y i n).symm⟩
  let a : capDomain h.chains hy := ⟨x i n,y i n,v⟩
  change (f.comp (capDomain h.chains hy).subtype) a = _
  rw [hf]
  exact capUnique h hy g (Classical.choose_spec a.property) v

theorem cap_iff [IsDivisibleBy H ℕ] (h : Cap P t x) (hy : ∀ i, Chain (y i)) :
    (∃ f : G →+ H, ∀ i n, f (x i n) = y i n) ↔ SumBefore P t y := by
  refine ⟨?_,realizeCap h hy⟩
  rintro ⟨f,hf⟩ hp n hn
  simp_rw [←hf]
  rw [←map_sum,h.start hp n hn,map_zero]

theorem omitCap [IsDivisibleBy H ℕ] (h : Cap P t x) (hy : ∀ i, Chain (y i)) (j : ι) :
    ∃ f : G →+ H, ∀ i, i ≠ j → ∀ n, f (x i n) = y i n := by
  classical
  let z : ι → ℕ → H := fun i n => y i n - (if i=j then ∑ a, y a n else 0)
  have hz : ∀ i, Chain (z i) := by
    intro i
    by_cases e : i = j
    · simpa [z,e] using minusChain (hy i) (totalChain hy)
    · simpa only [z,ite_eq_right e,sub_zero] using hy i
  have hs : SumBefore P t z := by
    intro _ n _
    simp [z,Finset.sum_sub_distrib]
  obtain ⟨f,hf⟩ := realizeCap h hz hs
  refine ⟨f,fun i hi n => ?_⟩
  simpa [z,hi] using hf i n

end Dyad
