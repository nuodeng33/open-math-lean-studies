import FirstPoleTiedCentralAux

/-! Eliminate both unbounded products by taking minors before reduction. The two choices of normalization give the same scaled product. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K F : Type} [CommRing K] [CommRing F]

def State.comp (z : State K) (n : K) (i : Fin 3) :=
  3240*z.ev (intercept (lowRow i))+n*z.ev (colX i)-
    20*(z.ev I5*z.ev (colB i)+z.ev I6*z.ev (colD i))

theorem State.comp_map (z : State K) (φ : K →+* F) (n : K) (i : Fin 3) :
    φ (z.comp n i)=(z.map φ).comp (φ n) i := by
  simp only [comp,map_sub,map_mul,map_add,map_ofNat,ev_map]

structure Relations (z : State K) (n : K) : Prop where
  base : z.ev I0=0
  quo : ∀ i,z.ev (intercept (quotRow i))=0
  fourth : z.ev I4=z.w 0*n
  seventh : 2*z.ev I7=z.N*n
  minors : ∀ i j,z.comp n i*z.ev (colM j)=z.comp n j*z.ev (colM i)

def State.numer (z : State K) (flag : Bool) : K :=
  if flag then z.ev I4 else 2*z.ev I7-z.L*z.ev I4

theorem State.numer_map (z : State K) (φ : K →+* F) (flag : Bool) :
    φ (z.numer flag)=(z.map φ).numer flag := by
  cases flag <;> simp only [numer,Bool.false_eq_true,ite_true,ite_false,map_sub,
    map_mul,map_ofNat,L_map,ev_map]

theorem State.relations (z : State K) (flag : Bool)
    (choice : if flag then z.w 0=1 else z.H=1)
    (c : K) (e : ∀ j,z.row c j) : Relations z (z.numer flag) := by
  obtain ⟨h0,hq⟩ := z.Izero c e
  have h4 : z.ev I4+c*z.ev J4=0 := e 4
  have h5 : z.ev I5+c*z.ev J5=0 := e 5
  have h6 : z.ev I6+c*z.ev J6=0 := e 6
  have h7 : z.ev I7+c*z.ev J7=0 := e 7
  rw [split4] at h4
  rw [split5] at h5
  rw [split6] at h6
  have eh := split7 z
  rw [h0,add_zero] at eh
  rw [eh] at h7
  have a : z.ev I4=z.w 0*(3240*c*z.w 5) := by linear_combination h4
  have b : 2*z.ev I7=z.N*(3240*c*z.w 5) := by linear_combination 2*h7
  have n : z.numer flag=3240*c*z.w 5 := by
    cases flag
    · change z.H=1 at choice
      change 2*z.ev I7-z.L*z.ev I4=_
      rw [b,a,N,choice]
      ring
    · change z.w 0=1 at choice
      change z.ev I4=_
      rw [a,choice,one_mul]
  rw [n]
  refine ⟨h0,hq,a,b,?_⟩
  have m (i : Fin 3) : z.comp (3240*c*z.w 5) i =
      -(3240*c*(z.w 7-2*z.w 6))*z.ev (colM i) := by
    have u := split_row z i
    rw [hq i,add_zero] at u
    have v := e (lowRow i)
    rw [row,u] at v
    unfold comp
    linear_combination 3240*v-20*(z.ev (colB i)*h5+z.ev (colD i)*h6)
  intro i j
  rw [m i,m j]
  ring

theorem Relations.map {z : State K} {n : K} (h : Relations z n) (φ : K →+* F) :
    Relations (z.map φ) (φ n) := by
  constructor
  · rw [←State.ev_map,h.base,map_zero]
  · intro i
    rw [←State.ev_map,h.quo,map_zero]
  · rw [←State.ev_map,h.fourth,map_mul];rfl
  · rw [←State.ev_map,←State.N_map,←map_mul,←h.seventh,map_mul,map_ofNat]
  · intro i j
    rw [←State.comp_map,←State.comp_map,←State.ev_map,←State.ev_map,
      ←map_mul,h.minors i j,map_mul]

theorem Relations.pull {z : State K} {n : K} (φ : K →+* F)
    (inj : Function.Injective φ) (h : Relations (z.map φ) (φ n)) :
    Relations z n := by
  constructor
  · apply inj
    rw [State.ev_map,h.base,map_zero]
  · intro i
    apply inj
    rw [State.ev_map,h.quo,map_zero]
  · apply inj
    rw [State.ev_map,h.fourth,map_mul];rfl
  · apply inj
    rw [map_mul,map_ofNat,State.ev_map,h.seventh,map_mul,State.N_map]
  · intro i j
    apply inj
    rw [map_mul,map_mul,State.comp_map,State.comp_map,State.ev_map,State.ev_map,h.minors i j]

#print axioms State.comp_map
#print axioms State.numer_map
#print axioms State.relations
#print axioms Relations.map
#print axioms Relations.pull
end
end MultiplicationBudget.BReflection.Balanced.Compensated
