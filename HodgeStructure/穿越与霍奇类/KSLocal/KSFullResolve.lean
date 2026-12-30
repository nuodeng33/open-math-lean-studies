import KSFullRegular

namespace KSKoszul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {f g : R × R}

theorem clearMid (h : Sequence f g M) (x : Both M) (hx : product f g x = 0)
    (hz : x 0 = 0) :
    ∃ z : Both M, (x - product f g z) 0 = 0 ∧ (x - product f g z) 1 = 0 ∧
       (x - product f g z) 2 = 0 := by
  have h₁ : -(f.2 • x 0) + D g (x 1) = 0 := congrFun hx 1
  have h₂ : f.1 • x 0 + D g (x 2) = 0 := congrFun hx 2
  have h₃ : f.1 • x 1 + f.2 • x 2 - D g (x 3) = 0 := congrFun hx 3
  simp only [hz,smul_zero,neg_zero,zero_add] at h₁ h₂
  have e : f.1 • x 1 3 + f.2 • x 2 3 = D g (x 3) 3 := congrFun (sub_eq_zero.mp h₃) 3
  obtain ⟨t,ha,hb⟩ := relative h (x 1 3) (x 2 3) (by rw [e]; exact Dideal _ _)
  have p : D g (x 1 + f.2 • bottom t) = 0 := by
    rw [plusD,h₁,scaleD,restrictClosed,smul_zero,zero_add]
  have q : D g (x 2 - f.1 • bottom t) = 0 := by
    rw [minusD,h₂,scaleD,restrictClosed,smul_zero,sub_zero]
  obtain ⟨a,ea⟩ := coboundary h.start _ p ha
  obtain ⟨b,eb⟩ := coboundary h.start _ q hb
  refine ⟨![bottom t,a,b,0],?_,?_,?_⟩
  · change x 0 - -D g (bottom t) = 0
    rw [hz,restrictClosed,neg_zero,sub_zero]
  · change x 1 - (-(f.2 • bottom t) + D g a) = 0
    rw [ea]
    abel
  · change x 2 - (f.1 • bottom t + D g b) = 0
    rw [eb]
    abel

theorem lastLayer (h : Sequence f g M) (x : Both M) (hx : product f g x = 0)
    (hz : x 0 = 0) (hu : x 1 = 0) (hv : x 2 = 0) :
    ∃ z : Both M, ∃ t, x = product f g z + bottom (bottom t) := by
  have e : f.1 • x 1 + f.2 • x 2 - D g (x 3) = 0 := congrFun hx 3
  simp only [hu,hv,smul_zero,zero_add,zero_sub,neg_eq_zero] at e
  obtain ⟨b,hb⟩ := normal h.start _ e
  refine ⟨![0,0,0,-b],x 3 3,?_⟩
  funext i
  fin_cases i
  · change x 0 = -D g 0 + 0
    rw [Dzero,hz,neg_zero,zero_add]
  · change x 1 = -(f.2 • (0:Box M)) + D g 0 + 0
    rw [hu,smul_zero,neg_zero,Dzero,zero_add,zero_add]
  · change x 2 = f.1 • (0:Box M) + D g 0 + 0
    rw [hv,smul_zero,Dzero,zero_add,zero_add]
  · change x 3 = f.1 • (0:Box M) + f.2 • 0 - D g (-b) + bottom (x 3 3)
    rw [smul_zero,smul_zero,zero_add,zero_sub,Dneg,neg_neg]
    exact hb

theorem fromCycle (h : Sequence f g M) (x : Both M) (hx : product f g x = 0) :
    ∃ z : Both M, ∃ t, x = product f g z + bottom (bottom t) := by
  obtain ⟨a,ha⟩ := clearTop h _ hx
  have q : product f g (x-product f g a) = 0 := by
    rw [productSub,hx,productSquare,sub_zero]
  obtain ⟨b,hb,hc,hd⟩ := clearMid h _ q ha
  have w : product f g (x-product f g a - product f g b) = 0 := by
    rw [productSub,q,productSquare,sub_zero]
  obtain ⟨c,t,e⟩ := lastLayer h _ w hb hc hd
  refine ⟨a+b+c,t,?_⟩
  rw [productAdd,productAdd,add_assoc,add_assoc,←e]
  abel

def combined (f g : R × R) (t : M) :=
  ∃ a b c d : M, t = f.1 • a + f.2 • b + g.1 • c + g.2 • d

theorem residue (f g : R × R) (t : M) :
    (∃ z : Both M, product f g z = bottom (bottom t)) ↔ combined f g t := by
  constructor
  · rintro ⟨z,e⟩
    have k : f.1 • z 1 3 + f.2 • z 2 3 - (-(g.1 • z 3 1)-g.2 • z 3 2) = t :=
      congrFun (congrFun e 3) 3
    exact ⟨z 1 3,z 2 3,z 3 1,z 3 2,by rw [←k]; abel⟩
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨![0,bottom a,bottom b,![0,c,d,0]],?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [product,D,bottom]
    abel

end KSKoszul
