import PFColumns

namespace PFInt

def high (x : Cross) : ℤ := x.ac - x.aw - x.bc + x.bw

def last (q : ℤ) (x : Cross) : ℤ := x.cw-q*(x.bc+x.aw)+q^2*x.ab

def representative (q : ℤ) (f g t : ℤ) : Cross :=
  ⟨0,t,t,0,f,q*t+g⟩

def complement (x : Cross) : Rad :=
  ⟨x.ab, 0, x.bc, x.aw-x.ac+x.bc⟩

def plus (x y : Cross) : Cross :=
  ⟨x.ab+y.ab,x.ac+y.ac,x.aw+y.aw,x.bc+y.bc,x.bw+y.bw,x.cw+y.cw⟩

def times (t : ℤ) (x : Cross) : Cross :=
  ⟨t*x.ab,t*x.ac,t*x.aw,t*x.bc,t*x.bw,t*x.cw⟩

theorem decompose (q : ℤ) (x : Cross) :
    x = plus (byTwo ⟨1,1,q,q⟩ (complement x))
      (representative q (high x) (last q x) (read q x)) := by
  cases x
  simp only [plus,byTwo,complement,representative,high,last,read,Cross.mk.injEq]
  repeat' constructor
  all_goals ring

theorem liftRepresentation (q f g t : ℤ) :
    let x := representative q f g t
    high x = f ∧ last q x = g ∧ read q x = t := by
  simp [representative,high,last,read]

theorem vanishHigh (q : ℤ) (x : Rad) : high (byTwo ⟨1,1,q,q⟩ x) = 0 := by
  simp only [high,byTwo]
  ring

theorem vanishLast (q : ℤ) (x : Rad) : last q (byTwo ⟨1,1,q,q⟩ x) = 0 := by
  simp only [last,byTwo]
  ring

theorem residualGenerator (q t : ℤ) :
    representative q 0 0 t = times t (residualInts q) := by
  simp [times,representative,residualInts,mul_comm]

def lies (q N : ℤ) (x : Cross) : Prop :=
  ∃ r y, x = plus (byTwo ⟨1,1,q,q⟩ r) (times N y)

theorem exactTable (q N : ℤ) (x : Cross) :
    lies q N x ↔
      N ∣ high x ∧ N ∣ last q x ∧ (Int.gcd (2*q) N : ℤ) ∣ read q x := by
  rw [← solveCongruence]
  constructor
  · rintro ⟨r,y,rfl⟩
    refine ⟨⟨high y,?_⟩,⟨last q y,?_⟩,-r.b,read q y,?_⟩
    · rw [← zero_add (N*high y),← vanishHigh q r]
      unfold high plus times
      ring
    · rw [← zero_add (N*last q y),← vanishLast q r]
      unfold last plus times
      ring
    · rw [show 2*q*(-r.b) = read q (byTwo ⟨1,1,q,q⟩ r) by rw [fourColumns];ring]
      unfold read plus times
      ring
  · rintro ⟨⟨f,hf⟩,⟨g,hg⟩,k,t,h⟩
    let r := complement x
    refine ⟨⟨r.a+k,r.b-k,r.c+q*k,r.w+q*k⟩,representative q f g t,?_⟩
    calc
      x = _ := decompose q x
      _ = _ := by
        rw [hf,hg,h]
        change plus (byTwo _ r) _ = _
        simp only [representative,byTwo,plus,times,Cross.mk.injEq]
        repeat' constructor
        all_goals ring

theorem exactResidual (q N t : ℤ) :
    lies q N (times t (residualInts q)) ↔ realizes q t N := by
  rw [← residualGenerator,exactTable,real_exact]
  obtain ⟨h,g,r⟩ := liftRepresentation q 0 0 t
  rw [h,g,r]
  simp

variable {M : Type} [AddCommGroup M]

/-- An arbitrary target with an integral probe and a displayed upper relation. -/
theorem actual_precision (P : M → Prop) (a N q : ℤ) (x : M) (pick : M →+ ℤ)
    (unit : pick x=1)
    (image : ∀ y, P y → ∃ r : Rad, pick y=read q (byTwo ⟨1,1,q,q⟩ r))
    (reach : ∀ k : ℤ, P ((2*q*k) • x)) :
    Fits P x a N ↔ realizes q a N := by
  rw [real_exact]
  apply exact P x a N _ pick unit _ reach
  intro y hy
  obtain ⟨r,hr⟩ := image y hy
  rw [hr,fourColumns]
  exact ⟨-r.b,by ring⟩

theorem actual_pair (P : M → Prop) (a N g : ℤ) (x : M) (pick : M →+ ℤ)
    (unit : pick x=1)
    (image : ∀ y, P y → ∃ u v w t, pick y=readK3 (columnK3 g u v w t))
    (reach : ∀ k : ℤ, P ((g*k) • x)) :
    Fits P x a N ↔ pairRealizes g a N := by
  rw [pair_exact]
  apply exact P x a N _ pick unit _ reach
  intro y hy
  obtain ⟨u,v,w,t,hr⟩ := image y hy
  rw [hr,probeK3]
  exact ⟨-u,by ring⟩

end PFInt
