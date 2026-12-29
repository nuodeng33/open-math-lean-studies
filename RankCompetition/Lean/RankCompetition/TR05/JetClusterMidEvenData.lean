module

public import RankCompetition.TR05.JetClusterBatch

/-!
A low row sends blocks of lengths m and m+1 to private receivers. One
triple from the high row joins this shipment or goes to a shared row.
The predecessors of private receivers may send extra pairs onward.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven

structure Range (A q s : ℕ) : Prop where
  six : 6 ≤ A
  wide : 42 ≤ q
  inner : A ≤ 2*q
  outer : q < 3*A
  pos : 0 < s
  sparse : 9*s ≤ 2*A
  room : 4*s ≤ q
  one : A < 5*s → 2*A ≤ q+2
  two : A < 6*s → A ≤ q+1
  three : A < 7*s → 2*A ≤ 3*q+2

structure High (q s : ℕ) where
  a : ℕ
  b : ℕ
  mass : 2*a+3*b+3 = q+1
  save : s ≤ 3*b+4
  pay : a+4*b+s ≤ q

structure Supply (A q s k : ℕ) where
  m : ℕ
  u : Fin k → ℕ
  v : Fin k → ℕ
  w : Fin k → ℕ
  x : ℕ
  z : ℕ
  e : ℕ
  low : 2 ≤ m
  top : m ≤ 4
  spread : 3*s+k*s ≤ A
  distinct : 0 < x → 2 ≤ k*s
  shared : 0 < z+e → 2*(A-(3*s+k*s)) ≥ s
  part : (∑ j, w j) + e = 1
  mass : (∑ j, (u j*m + v j*(m+1))) + z*3 = q
  save : 2*q+A+s ≤ (∑ j, (u j*m^2 + v j*(m+1)^2)) + z*9 + 3
  inside : 2*x ≤ q
  space : ∀ j, u j*m + v j*(m+1) + w j*3 + 2*x ≤ q ∧
    u j*(m-1)^2 + v j*m^2 + w j*4 + s ≤ q+x
  extra : 2*((z+e)*3) ≤ q ∧ 2*((z+e)*4)+s ≤ q

variable {A q s k : ℕ}

theorem Range.high (H : Range A q s) : Nonempty (High q s) := by
  let r := (s+1)/3-1
  let b := r + (q-2-3*r)%2
  have hp := H.pos
  have hq := H.wide
  have hs := H.room
  have hr : s ≤ 3*r+4 ∧ 3*r+1 ≤ s := by dsimp [r];omega
  have hb : s ≤ 3*b+4 ∧ 3*b ≤ s+2 := by dsimp [b];omega
  have he : 2*((q-2-3*b)/2)+3*b+3 = q+1 := by dsimp [b];omega
  exact ⟨⟨(q-2-3*b)/2,b,he,hb.1,by omega⟩⟩

theorem Range.shared (H : Range A q s) (h : A < 5*s) : Nonempty (Supply A q s 1) := by
  let y := (A+s-1)/3
  let v := y + (q-3*y)%2
  let u := (q-3*v)/2
  let z := (u+4*v+s+3-q)/4
  have h₀ := H.one h
  have h₁ := H.sparse
  have h₂ := H.wide
  have h₃ := H.six
  have h₄ := H.pos
  have hy : A+s ≤ 3*y+3 ∧ 3*y+1 ≤ A+s := by dsimp [y];omega
  have hv : A+s ≤ 3*v+3 ∧ 3*v ≤ A+s+2 := by dsimp [v];omega
  have hu : 2*u+3*v=q := by dsimp [u,v];omega
  have hz : z ≤ v ∧ u+4*v+s ≤ q+4*z ∧ 8*(z+1)+s ≤ q := by dsimp [z];omega
  refine ⟨⟨2,fun _ => u,fun _ => v-z,fun _ => 0,0,z,1,
    by decide,by decide,by omega,by omega,by omega,by simp,?_,?_,by omega,?_,?_⟩⟩
  · simp
    omega
  · norm_num
    omega
  · intro j
    norm_num
    omega
  omega

end RankCompetition.TR05.Jet.Cluster.MidEven
