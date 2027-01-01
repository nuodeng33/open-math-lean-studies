import NodeBranch

namespace NodalTransfer

variable {R : Type*} [Ring R]

theorem join (a b : R) (ab : a*b=0) (ba : b*a=0) :
    let X := xval a + xval b
    let Y := yval a + revY b
    X*Y=Y*X ∧ Y^2=X*Y-X^3 := by
  obtain ⟨xx,xy,yx,yy⟩ := xy_cross a b ab
  obtain ⟨xx',xy',yx',yy'⟩ := yx_cross a b ba
  obtain ⟨c,e⟩ := branch a
  obtain ⟨c',e'⟩ := branch_rev b
  have add3 : (xval a+xval b)^3=(xval a)^3+(xval b)^3 := by
    simp only [pow_succ,pow_zero,one_mul,mul_add,add_mul,xx,xx',zero_add,add_zero,
       mul_assoc (xval a), mul_assoc (xval b),mul_zero]
  dsimp
  constructor
  · simp only [add_mul,mul_add,xy,xy',yx,yx',c,c',add_zero,zero_add]
  · rw [add3, pow_two,add_mul,mul_add,mul_add,yy,yy',zero_add,add_zero,
        ←pow_two,←pow_two,e,e']
    noncomm_ring [xy,yx']

end NodalTransfer
