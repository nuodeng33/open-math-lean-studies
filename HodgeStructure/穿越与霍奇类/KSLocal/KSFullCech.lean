import KSFullVertical

namespace KSKoszul

namespace Atlas
variable {A : Atlas} {p : ℕ}

theorem singleZero (A : Atlas) (p n : ℕ) : single n (0:A.Row p) := by
  intro i
  funext j k
  simp [part]

theorem signZero (A : Atlas) (p : ℕ) : sign (0:A.Row p) = 0 := by
  funext i j k
  simp [sign]

theorem vSquare (x : A.Row p) : A.vertical p (A.vertical p x) = 0 :=
   funext fun _ => productSquare _ _ _

theorem vPlus {x : A.Total} {n : ℕ} (h : A.hom n x) :
    A.hom (n+1) (fun q => A.vertical q (x q)) := by
  intro q i j k e
  by_cases f : q ≤ n
  · exact (singleUp (A.rowHom h q f) i).vanish (by omega)
  change A.vertical q (x q) i j k = 0
  rw [A.vanished h _ (by omega),A.initialVertical]
  rfl

end Atlas

namespace Nerve
open Atlas
variable {A : Atlas} (N : Nerve A)

theorem preservation (p n t : ℕ) (ht : t ≤ p+2) {x : A.Row p} (h : single n x) :
    single n (N.slice p t x) := by
  induction t with
  | zero => simpa [slice] using singleZero A (p+1) n
  | succ t ih =>
    rw [N.succ,AddMonoidHom.add_apply]
    intro i
    apply (ih (by omega) i).add
    have q := N.preserve p t (by omega) n x h i
    unfold alt
    split
    · exact q
    simpa only [AddMonoidHom.neg_apply,Pi.neg_apply,Pi.zero_apply,zero_sub] using (singleZero A (p+1) n i).sub q

def delta (x : A.Total) : A.Total
  | 0 => 0
  | p+1 => sign (N.horizontal p (x p))

theorem deltaDeg {x : A.Total} {n : ℕ} (h : A.hom n x) :
    A.hom (n+1) (N.delta x) := by
  intro p i j k e
  cases p with
  | zero => rfl
  | succ q =>
    rw [delta]
    by_cases f : q ≤ n
    · have t := N.preservation q _ _ le_rfl (A.rowHom h q f) i
      have z : N.horizontal q (x q) i j k = 0 := t.vanish (by omega)
      simp [sign,z]
    rw [A.vanished h _ (by omega),map_zero,signZero]
    rfl

theorem deltaSq (x : A.Total) : N.delta (N.delta x) = 0 := by
  funext p
  cases p with
  | zero => rfl
  | succ q =>
    rw [delta]
    cases q with
    | zero => rw [delta,map_zero,signZero]; rfl
    | succ r =>
      rw [delta,horizontal,(N.sliceChain _ _ le_rfl _).1,twice]
      exact N.pairZero r _

theorem deltaAnti (x : A.Total) (p : ℕ) :
    A.vertical p (N.delta x p) + N.delta (fun q => A.vertical q (x q)) p = 0 := by
  cases p with
  | zero => rw [delta,delta,A.initialVertical,add_zero]
  | succ q =>
    rw [delta,delta,verticalSign,horizontal,(N.sliceChain _ _ le_rfl _).2,neg_add_cancel]

theorem deltaAdd (x y : A.Total) : N.delta (x+y) = N.delta x + N.delta y := by
  funext p
  cases p <;> simp [delta,signAdd]

def total : A.Total →+ A.Total where
  toFun x := (fun p => A.vertical p (x p)) + N.delta x
  map_zero' := by
    funext p
    cases p <;> simp [delta,signZero,A.initialVertical]
  map_add' := by
    intro x y
    funext p
    simp only [Pi.add_apply,verticalAdd,N.deltaAdd]
    abel

theorem totalSq (x : A.Total) : N.total (N.total x) = 0 := by
  funext p
  change A.vertical p (A.vertical p (x p) + N.delta x p) +
     N.delta ((fun q => A.vertical q (x q)) + N.delta x) p = 0
  rw [verticalAdd,vSquare,zero_add,N.deltaAdd,N.deltaSq,add_zero,N.deltaAnti]

def cech : Descent A where
  D := N.total
  square := N.totalSq
  degree _ _ h := A.homAdd (vPlus h) (N.deltaDeg h)
  leading := by
    intro p x h
    cases p with
    | zero => exact add_zero _
    | succ q =>
      change A.vertical _ _ + N.delta x (q+1) = _
      rw [delta,h q (by omega),map_zero,signZero,add_zero]

theorem firstOverlap (a : A.Row 0) (h : single 4 a) :
    N.cech.D (A.one 0 a) 1 = N.r 0 0 a - N.r 0 1 a := by
  change A.vertical 1 (A.one 0 a 1) + N.delta (A.one 0 a) 1 = _
  rw [delta,A.selfOne,A.otherOne 0 1 a (by decide),A.initialVertical,zero_add,
    horizontal,signPure (N.preservation _ _ _ le_rfl h)]
  simp [slice,Finset.sum_range_succ,alt,sub_eq_add_neg]

end Nerve
end KSKoszul
