import PolarRank

namespace Polar

abbrev Point := ℕ × ℕ × ℕ
def mons (n : ℕ) : List Point :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (n+1-i)).map fun j => (i,j,n-i-j)

def F : Row := [1,14,6,19,18,11,26,1,0,0,0,0,0,2,0,0,0,0,17,0,0,0,16,0,0,12,0,26]
def A : Row := [22,22,12,24,16,0,27,30,2,4]
def B : Row := [13,23,14,26,20,24,13,24,15,22]
def Q : Row := [23,9,30,4,26,1,26,20,3,21,6,24,29,23,23,9,5,26,17,17,19,11,10,0,7,19,28,0,6,4,6,15,13,8,15,1,16]
def RX : Row := [9,10,11,12,22]
def RY : Row := [14,18,19,21,28]
def D : List Point := RX.flatMap fun x => RY.map fun y => (x,y,1)
def T : List Point := [(16,11,1),
  (5,23,1),
  (7,30,1),
  (6,22,1),
  (6,13,1),
  (14,9,1),
  (0,18,1),
  (3,6,1),
  (8,18,1),
  (19,26,1),
  (2,28,1),
  (29,19,1),
  (17,2,1),
  (2,12,1),
  (16,14,1)]
def mark : Point := (1,2,0)

def monsG := (mons 6).filter fun (i,j,_) => i < 5 && j < 5
def ap (X : List Point) (p : Point) : Row :=
  X.map fun (i,j,k) => p.1^i*p.2.1^j*p.2.2^k % 31

def diff (j : ℕ) (a : Point) : Point × ℕ :=
  let (x,y,z) := a
  if j=0 then ((x-1,y,z),x)
  else if j=1 then ((x,y-1,z),y)
  else ((x,y,z-1),z)

def dval (v : Row) (s : List Point) (p : Point) : ℕ := inner v (ap s p) % 31

def grad (j : ℕ) (v : Row) (s : List Point) (p : Point) : ℕ :=
  let rows := s.map (diff j)
  dval (v.zipWith (· * ·) (rows.map Prod.snd)) (rows.map Prod.fst) p

def fval := dval F (mons 6)
def aval := dval A (mons 3)
def bval := dval B (mons 3)
def fx := grad 0 F (mons 6)
def fy := grad 1 F (mons 6)
def field (i j : ℕ) :=
  let rows := (mons 6).map (diff i)
  grad j (F.zipWith (· * ·) (rows.map Prod.snd)) (rows.map Prod.fst)

def cval (p : Point) := (aval p * fx p + bval p * fy p) % 31
def Nrow (p : Point) : Row :=
  (ap (mons 4) p).map (fun a => fx p*a % 31) ++
  (ap monsG p).map (fun a => bval p*a % 31)

def nval (p : Point) := inner Q (Nrow p) % 31
def jacC (j : ℕ) (p : Point) :=
  (grad j A (mons 3) p * fx p + aval p * field 0 j p +
   grad j B (mons 3) p * fy p + bval p * field 1 j p) % 31
def jacN (j : ℕ) (p : Point) :=
  (field 0 j p * dval (Q.take 15) (mons 4) p + fx p * grad j (Q.take 15) (mons 4) p +
   grad j B (mons 3) p * dval (Q.drop 15) monsG p + bval p * grad j (Q.drop 15) monsG p) % 31

def support : Bool :=
  D.Nodup && D.length == 25 && T.Nodup && T.length == 15 &&
  D.all (fun p => fx p == 0 && fy p == 0 && fval p != 0 &&
    field 0 1 p == 0 && field 0 0 p != 0 && field 1 1 p != 0 &&
    bval p != 0 && nval p != 0) &&
  T.all (fun p => cval p == 0 && fx p != 0 && bval p != 0 && fval p != 0 && nval p == 0 &&
    (jacC 0 p * jacN 1 p) % 31 == (jacC 1 p * jacN 0 p) % 31) &&
  cval mark == 0 && fval mark != 0 && fx mark != 0 && nval mark != 0 &&
  jacC 1 mark != 0 && (jacC 2 mark + 2*jacC 1 mark) % 31 == 0

def inv4 : Mat := [[12,0,1,18,15,8,12,13,16,5,3,7,26,15,14],
  [4,10,7,16,15,29,1,21,4,24,15,6,8,14,10],
  [2,25,29,23,29,12,19,14,10,23,19,15,0,12,9],
  [21,11,12,9,29,15,28,13,1,21,10,6,11,15,5],
  [4,28,27,0,23,11,24,12,4,29,12,7,17,28,9],
  [21,15,16,16,1,7,13,3,15,3,25,23,5,9,10],
  [27,10,11,27,9,27,16,4,7,4,12,7,14,23,20],
  [2,30,27,12,21,11,20,30,4,25,15,11,11,29,13],
  [10,15,5,2,20,5,29,10,17,10,9,2,6,18,1],
  [2,9,1,6,17,30,9,12,20,29,0,21,18,30,28],
  [23,15,29,11,28,1,26,19,23,28,20,8,29,26,14],
  [9,18,12,11,23,17,25,16,11,20,5,8,15,19,29],
  [2,16,3,15,29,11,18,13,21,1,30,25,30,26,3],
  [23,27,14,22,23,1,19,6,5,22,17,17,14,23,25],
  [25,19,23,29,28,1,20,0,28,4,25,23,13,23,27]]
def Q4 := T.map (ap (mons 4))
set_option maxRecDepth 2500
set_option maxHeartbeats 2500000

theorem values : support = true := by decide +kernel
theorem quartic : isRight Q4 inv4 15 = true := by decide +kernel
theorem quartic_rank : Indep Q4 15 := independent quartic

end Polar
