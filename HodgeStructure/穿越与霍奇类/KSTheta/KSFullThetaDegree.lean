import KSFullThetaIsogeny

namespace KSSeed
open Complex KSTorus
open scoped Matrix
noncomputable section

def indexLambda : Period →+ Period where
  toFun p := (act (2,2) p.1,act (2,0) p.2)
  map_zero' := by simp
  map_add' := by intro a b; simp

theorem linearLambda (a : Period) : lambda (displacement a) = displacement (indexLambda a) := by
  change ((2+2*I)*toC a.1,2*toC a.2) = (toC (act (2,2) a.1),toC (act (2,0) a.2))
  rw [actVal,actVal]
  norm_num [toC]

def invLambda (x : Pair) : Pair := (x.1/(2+2*I),x.2/2)

theorem lambdaNonzero : 2 + 2*I ≠ 0 := by
  intro h
  have a := congrArg Complex.re h
  norm_num at a

theorem lambdaLeft (x : Pair) : invLambda (lambda x) = x := by
  simp [invLambda,lambda,mul_div_cancel_left₀ _ lambdaNonzero]

theorem lambdaRight (x : Pair) : lambda (invLambda x) = x := by
  simp [invLambda,lambda,mul_div_cancel₀ _ lambdaNonzero,mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]

theorem lambdaSub (x y : Pair) : lambda (x-y) = lambda x-lambda y := by
  apply Prod.ext <;> simp [lambda,mul_sub]

abbrev Residues := Fin 4 × Fin 2 × Fin 2 × Fin 2

def code (a : Period) : Residues :=
  (⟨((a.1.1-a.1.2)%4).toNat,by omega⟩,⟨(a.1.2%2).toNat,by omega⟩,
   ⟨(a.2.1%2).toNat,by omega⟩,⟨(a.2.2%2).toNat,by omega⟩)

def decode (u : Residues) : Period :=
  ((u.1.val+u.2.1.val,u.2.1.val),(u.2.2.1.val,u.2.2.2.val))

theorem codeDecode (u : Residues) : code (decode u) = u := by
  rcases u with ⟨i,j,k,l⟩
  simp only [code,decode]
  ext <;> simp only <;> omega

theorem congruent (a b : Period) : code a = code b ↔ ∃ p, indexLambda p = a-b := by
  rcases a with ⟨⟨x,y⟩,z,w⟩
  rcases b with ⟨⟨r,s⟩,t,u⟩
  constructor
  · intro h
    simp [code,Fin.ext_iff] at h
    refine ⟨(((x+y-r-s)/4,(y-x+r-s)/4),((z-t)/2,(w-u)/2)),?_⟩
    ext <;> simp [indexLambda,act] <;> omega
  rintro ⟨⟨⟨i,j⟩,k,l⟩,h⟩
  simp [indexLambda,act] at h
  ext <;> simp [code] <;> omega

def atIndex (a : Period) : (induce Z).ker :=
  ⟨quotient (invLambda (displacement a)),by
    rw [AddMonoidHom.mem_ker,lambdaOnCover,lambdaRight,quotientKernel]
    exact ⟨a,rfl⟩⟩

theorem sameIndex (a b : Period) : atIndex a = atIndex b ↔ code a = code b := by
  rw [←Subtype.val_inj]
  change quotient (invLambda (displacement a)) = quotient (invLambda (displacement b)) ↔ _
  rw [←sub_eq_zero,←map_sub,quotientKernel,congruent]
  apply exists_congr
  intro p
  rw [(Function.LeftInverse.injective lambdaLeft).eq_iff.symm,linearLambda,
      lambdaSub,lambdaRight,lambdaRight]
  have e : displacement (a-b) = displacement a - displacement b := by
    rw [eq_sub_iff_add_eq,←displace,sub_add_cancel]
  rw [←e,displacementInjective.eq_iff]

theorem allIndices : Function.Surjective atIndex := by
  rintro ⟨y,hy⟩
  obtain ⟨x,h⟩ : ∃ x, quotient x = y := ⟨localZ y y,projects (P.source y)⟩
  rw [AddMonoidHom.mem_ker,←h,lambdaOnCover,quotientKernel] at hy
  obtain ⟨a,ha⟩ := hy
  refine ⟨a,Subtype.ext ?_⟩
  change quotient (invLambda (displacement a)) = y
  rw [ha,lambdaLeft,h]

def labels : Residues ≃ (induce Z).ker :=
  Equiv.ofBijective (atIndex ∘ decode) (by
    constructor
    · intro i j e
      have t := (sameIndex _ _).mp e
      simpa [codeDecode] using t
    intro y
    obtain ⟨a,rfl⟩ := allIndices y
    exact ⟨code a,(sameIndex _ _).mpr (codeDecode _)⟩)

theorem thirtyTwo : Nat.card (induce Z).ker = 32 := by
  rw [←Nat.card_congr labels,Nat.card_eq_fintype_card]
  simp [Residues]

end
end KSSeed