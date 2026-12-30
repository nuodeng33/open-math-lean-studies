import BranchMoment.Sums

namespace BranchMoment

variable {R : Type} [Lean.Grind.Field R]
variable {ι : Type}

theorem invert (u v : ι → R) (D : List ι) :
    total (fun i => -u i*(v i-u i)) D =
      total (fun i => (u i)^2) D - total (fun i => u i*v i) D := by
  induction D with
  | nil => simp only [total]; grind
  | cons i is ih =>
    simp only [total, ih]
    grind

theorem rescale (u v : ι → R) (D : List ι) (x : R) :
    total (fun i => (x+u i)*(x+v i)) D =
      x^2*count R D + x*(total u D+total v D) + total (fun i => u i*v i) D := by
  unfold count
  induction D with
  | nil => simp only [total]; grind
  | cons i is ih =>
    simp only [total, ih]
    grind

def pairWitness (s x : R) : Prop :=
    ∃ (D : List ι) (u v : ι → R),
        count R D = -1 ∧ total u D = 0 ∧ total v D = 0 ∧
        total (fun i => (u i)^2) D = 0 ∧
        total (fun i => -u i*(v i-u i)) D = total (fun i => u i*v i) D ∧
        s = total (fun i => (x+u i)*(x+v i)) D

theorem pair_eval (two : (2:R) ≠ 0) (s x : R)
    (h : pairWitness (ι:=ι) s x) : s = -x^2 := by
  obtain ⟨D,u,v,l,m,n,o,i,t⟩ := h
  rw [invert, o] at i
  rw [rescale, l, m, n] at t
  grind

def logTable (D : List ι) (u v w : ι → R) (x y : R) : Prop :=
  total u D+x = 0 ∧ total v D+y = 0 ∧ total w D+x+y = 0 ∧
  total (fun i => (u i)^2) D+x^2 = 0 ∧
  total (fun i => (v i)^2) D+y^2 = 0 ∧
  total (fun i => (w i)^2) D+x^2+y^2 = 0 ∧
  pairWitness (ι:=ι) (total (fun i => u i*v i) D+x*y) 0 ∧
  pairWitness (ι:=ι) (total (fun i => u i*w i) D) x ∧
  pairWitness (ι:=ι) (total (fun i => v i*w i) D) y

theorem log_eval (two : (2:R) ≠ 0) (D : List ι) (u v w : ι → R) (x y : R)
    (h : logTable D u v w x y) : three u v w D x y := by
  obtain ⟨s,t,a,b,c,d,e,f,g⟩ := h
  have E := pair_eval two _ _ e
  have F := pair_eval two _ _ f
  have G := pair_eval two _ _ g
  unfold three
  grind

def reading (a b c x y S : R) : Prop :=
    ∃ (D : List ι) (u v w : ι → R),
      count R D = -2 ∧ logTable D u v w x y ∧ 2*S = doubled (combo a b c u v w) D

theorem from_reading (two : (2:R) ≠ 0) (a b c x y S : R)
    (h : reading (ι:=ι) a b c x y S) : S = form a b c x y := by
  obtain ⟨D,u,v,w,hc,ht,hS⟩ := h
  rw [trace_coeff a b c x y u v w D (log_eval two D u v w x y ht) hc] at hS
  grind

theorem keyed (two : (2:R) ≠ 0) (a b c d x y z X Y Z : R)
    (hd : d = -a-b-c) (hne : -16*a*b*c*d ≠ 0)
    (hxy : x*Y = X*y) (hyz : y*Z = Y*z)
    (hx : reading (ι:=ι) a b c 1 0 (disc x y z))
    (hy : reading (ι:=ι) a b c 0 1 (disc X Y Z))
    (hs : reading (ι:=ι) a b c 1 1 (disc (x+X) (y+Y) (z+Z))) :
    False := by
  apply cm_obstruction a b c d x y z X Y Z hd hne hxy hyz
  · rw [moments]
    exact from_reading two _ _ _ _ _ _ hx
  · rw [moments]
    exact from_reading two _ _ _ _ _ _ hy
  · rw [moments]
    exact from_reading two _ _ _ _ _ _ hs

end BranchMoment
