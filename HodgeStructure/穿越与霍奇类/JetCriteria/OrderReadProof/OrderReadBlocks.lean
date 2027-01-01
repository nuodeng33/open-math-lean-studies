import OrderReadCore

noncomputable section
namespace OrderRead

variable {W D C : Type*}
    [AddCommGroup W] [Module ℚ W] [AddCommGroup D] [Module ℚ D]
    [AddCommGroup C] [Module ℚ C]

abbrev Double (D C : Type*) := (D × D) × C × C

def srcLeft : Double D C →ₗ[ℚ] D × C × C where
  toFun x := (x.1.1,x.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def srcRight : Double D C →ₗ[ℚ] D × C × C where
  toFun x := (x.1.2,x.2.2,-x.2.1)
  map_add' := by intros; simp [add_comm]
  map_smul' := by intros; simp

def turnBoth : Double D C →ₗ[ℚ] Double D C where
  toFun x := ((x.1.2,-x.1.1),x.2.2,-x.2.1)
  map_add' := by intros; simp [add_comm]
  map_smul' := by intros; simp

def single : D →ₗ[ℚ] D × C × C where
  toFun x := (x,0,0)
  map_add' := by intros; simp
  map_smul' := by intros; simp

variable (i : (D × C × C) →ₗ[ℚ] W)

def by_pairs (hi : Function.Injective i) : Rows (i.comp srcLeft) (i.comp srcRight) where
  rot := turnBoth
  first := by intros; rfl
  second := by rintro ⟨⟨x,y⟩,u,v⟩; simp [turnBoth,srcRight,srcLeft,← map_neg]
  separate := by
    rintro ⟨⟨x,y⟩,u,v⟩ ⟨⟨x',y'⟩,u',v'⟩ hx hy
    obtain ⟨rfl,h⟩ := Prod.mk.inj (hi hx)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (hi hy)
    rfl

theorem all_image : (i.comp srcLeft).range = i.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨⟨x,u,v⟩,rfl⟩
    exact ⟨((x,0),u,v),rfl⟩

theorem marked_image (hi : Function.Injective i) :
    (fixed (i.comp srcLeft) (i.comp srcRight)).range = (i.comp single).range := by
  ext y
  rw [fixed_mem]
  constructor
  · rintro ⟨⟨⟨x,a⟩,u,v⟩,rfl,h⟩
    have z := hi (h.trans (map_zero i).symm)
    simp [srcRight] at z
    obtain ⟨rfl,rfl,rfl⟩ := z
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨((x,0),0,0),rfl,by simp [srcRight]; exact map_zero i⟩

theorem preserved (B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (g : C →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (form : ∀ x y u v a b, B (i (x,u,v)) (i (y,a,b)) = g u b - g v a) :
    ∀ x y, B ((i.comp srcLeft) x) ((i.comp srcLeft) y) =
      B ((i.comp srcRight) x) ((i.comp srcRight) y) := by
  rintro ⟨⟨x,x'⟩,u,v⟩ ⟨⟨y,y'⟩,a,b⟩
  simp [srcLeft,srcRight,form,sub_eq_add_neg,add_comm]

end OrderRead
