import KSFullLabels
import NineProbe

namespace KSGrid
open NineTable Finset

def common (v : List ℤ) : ℕ :=
  v.foldr (fun x g => Nat.gcd x.natAbs g) 0

/-- GCD of all maximal minors of up to four support rows. -/
def index : List Vec4 → ℕ
  | [] => 1
  | [x] => common [x.a,x.b,x.c,x.d]
  | [x,y] => common [x.a*y.b-x.b*y.a,x.a*y.c-x.c*y.a,x.a*y.d-x.d*y.a,
                       x.b*y.c-x.c*y.b,x.b*y.d-x.d*y.b,x.c*y.d-x.d*y.c]
  | [x,y,z] => common [det x y z ⟨1,0,0,0⟩,det x y z ⟨0,1,0,0⟩,
                         det x y z ⟨0,0,1,0⟩,det x y z ⟨0,0,0,1⟩]
  | [x,y,z,t] => (det x y z t).natAbs
  | _ => 0

def li (i : V) := index ((normals i).map leftMap)
def ri (i : V) := index ((normals i).map rightMap)

def combined (i j : V) :=
   index (((normals i).map leftMap) ++ ((normals j).map rightMap))

def degree (i j : V) := (normals i).length + (normals j).length

theorem indices :
    (∀ i, li i = 1) ∧
    (∀ i, ri i = if i.val < 6 then 1 else 2) ∧
    (∀ i, 32^(normals i).length * (li i)^4 = sizes 1 (shape i)) ∧
    (∀ j, 32^(normals j).length * (ri j)^4 = sizes 16 (shape j)) ∧
    (∀ i j, degree i j ≤ 4 ∧ 0 < combined i j ∧
                  combined i j % (li i * ri j) = 0) := by
  decide +kernel

def branchSize (i j : V) := (32^(degree i j)) * (li i * ri j)^4

theorem geometryCounts (i j : V) :
    Fintype.card (Component (i,j)) = branchSize i j := by
  simp only [Component,Fintype.card_prod,cardPart]
  rw [←indices.2.2.1 i,←indices.2.2.2.1 j,branchSize,degree,pow_add,mul_pow]
  ring

theorem geometryTotal :
    ∑ i, ∑ j, branchSize i j = 71651844 := by
  have h := branchCount
  rw [Fintype.card_sigma,Fintype.sum_prod_type] at h
  simpa only [geometryCounts] using h

def euler (i j : V) (s t : ℕ) : ℤ :=
  (8:ℤ)^(4-degree i j) * normSq i j s t / ((li i * ri j:ℕ):ℤ)^4

def branchRank (i j : V) : ℤ :=
  ((List.range (numSigns i)).map fun s =>
       ((List.range (numSigns j)).map fun t => euler i j s t).sum).sum

def test (i j : V) : Bool :=
  let n : ℤ := ((li i * ri j:ℕ):ℤ)^4
  decide ((branchSize i j : ℤ) * branchRank i j = mass i j * 16^2) &&
    (List.range (numSigns i)).all fun s =>
      (List.range (numSigns j)).all fun t =>
        decide (0 < euler i j s t ∧
           euler i j s t * n = (8:ℤ)^(4-degree i j) * normSq i j s t)

end KSGrid
