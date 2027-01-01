import PrymBlow
open PrymEuler PrymBlow

namespace PrymCounts

theorem localCost (d tail rational contracted contribution : Nat)
    (dpos : 0<d) (terminal : tail=3)
    (chain : rational=(d-1)+1+tail)
    (loss : contracted=(d-1)/2)
    (localFormula : contribution+contracted = rational+2) :
    contribution = cost d := by
  unfold cost
  omega

theorem singularOrbit (n r branch : Nat)
    (smoothEuler : (4:Int)=(-8:Int)+n)
    (free : n=4*r) (oneTrivial : r=branch+1) :
    branch=2 := by omega

theorem glue (z δ a b d e f alpha μ ν c p : Nat)
    (hd : 0<d) (he : 0<e) (hf : 0<f)
    (halpha : alpha+(d-1)/2 = ((d-1)+1+3)+2)
    (hμ : μ+(e-1)/2 = ((e-1)+1+3)+2)
    (hν : ν+(f-1)/2 = ((f-1)+1+3)+2)
    (main : a=2+6+2)
    (n r : Nat) (smoothEuler : (4:Int)=(-8:Int)+n)
    (free : n=4*r) (oneTrivial : r=b+1)
    (globalCount : z+4=alpha+μ+ν+a+b+δ)
    (l : List Nat) (ok : ∀ m ∈ l, 0 < m)
    (noether : c+z = 24+l.length) (adjunction : p+l.sum = 2) :
    z = 26 ∧ c = 0 ∧ p = 0 ∧ l = [1,1] ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ δ = 0 := by
  rw [localCost d 3 _ _ _ hd rfl rfl rfl halpha, localCost e 3 _ _ _ he rfl rfl rfl hμ,
    localCost f 3 _ _ _ hf rfl rfl rfl hν, main,
    singularOrbit n r b smoothEuler free oneTrivial] at globalCount
  exact sharp d e f z δ c p hd he hf globalCount l ok noether adjunction

end PrymCounts