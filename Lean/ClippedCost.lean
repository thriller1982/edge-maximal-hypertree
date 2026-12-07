module

public import LinearGraph

@[expose] public section

namespace Hypertree.GraphCount

/-- The degree-exact pair comparison in the high--high case. -/
theorem exact_pair_cost {a b A B Q:Nat} (a0:5≤a) (b0:5≤b)
    (B0:A*a=Q) (B1:B*b=Q) :
    4*(Q*Q)+5*(a*(B*B)+b*(A*A))≤2*Q*(a*B+b*A)+5*Q*(A+B) := by
  have ra:0<a := by omega
  have rb:0<b := by omega
  let r:=A*b+B*a-2*Q
  have U:=reciprocal_Nat ra rb B0 B1
  have H0:a*B+b*A=2*Q+r := by
    rw [Nat.mul_comm a B,Nat.mul_comm b A,Nat.add_comm]
    unfold r
    omega
  have H1:a*(B*B)+b*(A*A)=Q*(A+B)+(A+B)*r := energy_pair_identity ra rb B0 B1
  have AA:=Nat.mul_le_mul_left A a0
  have BB:=Nat.mul_le_mul_left B b0
  rw [B0,Nat.mul_comm A 5] at AA
  rw [B1,Nat.mul_comm B 5] at BB
  have R:=Nat.mul_le_mul_right r (show 5*(A+B)≤2*Q by rw [Nat.mul_add]; omega)
  rw [H0,H1]
  rw [Nat.mul_assoc 5 (A+B) r,Nat.mul_assoc 2 Q r] at R
  simp only [Nat.mul_add,Nat.mul_assoc]
  have H : 2*(Q*(2*Q))=4*(Q*Q) := by
    calc
      _=(2*2)*(Q*Q) := by ac_rfl
      _=_ := rfl
  rw [H]
  omega

theorem constant_weight_side {d S T Q:Nat}
    (p:0<d) (L:5*S=Q) (R:T*d=Q) :
    2*(Q*Q)≤d*(5*(S*S))+5*Q*T := by
  have E:d*(10*S)≤d*(d*S+5*T) := by
    have t := Nat.mul_le_mul_right S (square_cross d 5)
    have H0 : d*(10*S)=(2*(d*5))*S := by
      calc
        _=d*((2*5)*S) := rfl
        _=_ := by ac_rfl
    have H1 : d*(d*S+5*T)=(d*d+5*5)*S := by
      rw [Nat.mul_add,Nat.add_mul,←Nat.mul_assoc d d, Nat.mul_left_comm d 5,
        Nat.mul_comm d T,R,←L,←Nat.mul_assoc 5 5]
    rwa [H0,H1]
  have U:=Nat.le_of_mul_le_mul_left E p
  have M:=Nat.mul_le_mul_left (5*S) U
  rw [Nat.mul_add,L] at M
  have m1:Q*(10*S)=2*(Q*Q) := by
    calc
      _=Q*((2*5)*S) := rfl
      _=Q*(2*(5*S)) := by rw [Nat.mul_assoc 2 5]
      _=2*(Q*Q) := by rw [L]; ac_rfl
  have m2:Q*(d*S)=d*(5*(S*S)) := by
    rw [←L]
    ac_rfl
  have m3:Q*(5*T)=5*Q*T := by ac_rfl
  rwa [m1,m2,m3] at M

theorem both_small_cost {a b S U V Q:Nat} (a0:0<a) (b0:0<b)
    (S0:5*S=Q) (U0:U*a=Q) (V0:V*b=Q) :
    4*(Q*Q)+5*(a*(S*S)+b*(S*S))≤2*Q*(a*S+b*S)+5*Q*(U+V) := by
  have A:=constant_weight_side a0 S0 U0
  have B:=constant_weight_side b0 S0 V0
  have align (t:Nat) : 2*Q*(t*S)=2*(t*(5*(S*S))) := by rw [←S0]; ac_rfl
  have z (t:Nat) : 5*(t*(S*S))=t*(5*(S*S)) := by ac_rfl
  rw [Nat.mul_add 5,Nat.mul_add (2*Q),Nat.mul_add (5*Q),align a,align b,z a,z b]
  omega

theorem mixed_small_high_cost {a b S B A Q:Nat} (aPos:0<a) (aSmall:a≤5) (bLarge:5≤b)
    (SQ:5*S=Q) (BQ:B*b=Q) (AQ:A*a=Q) :
    4*(Q*Q)+5*(a*(B*B)+b*(S*S))≤2*Q*(a*B+b*S)+5*Q*(A+B) := by
  have exact := exact_pair_cost (a:=5) (A:=S) (B:=B) (by decide) bLarge (by rwa [Nat.mul_comm]) BQ
  let d:=5-a
  let u:=A-S
  have A0:S≤A := by
    by_cases h:S≤A
    · exact h
    · have R:=Nat.mul_lt_mul_of_pos_right (show A<S by omega) aPos
      have B:=Nat.mul_le_mul_left S aSmall
      rw [AQ] at R
      rw [Nat.mul_comm S 5,SQ] at B
      omega
  have A1:A=S+u := by unfold u; omega
  have a1:a+d=5 := by unfold d; omega
  have con:S*d=a*u := by
    have X := congrArg (S*·) a1
    have Y := congrArg (·*a) A1
    change S*(a+d)=S*5 at X
    change A*a=(S+u)*a at Y
    rw [Nat.mul_add,Nat.mul_comm S 5,SQ] at X
    rw [AQ,Nat.add_mul,Nat.mul_comm u a] at Y
    omega
  have con' : Q*(S*d)≤5*Q*u := by
    rw [con]
    have T := Nat.mul_le_mul_right u aSmall
    have U:=Nat.mul_le_mul_left Q T
    rwa [Nat.mul_left_comm Q 5,←Nat.mul_assoc 5 Q] at U
  have extra : 2*Q*B≤5*(B*B)+Q*S := by
    have Y:=Nat.mul_le_mul_left 5 (square_cross S B)
    rw [←SQ]
    have E0:2*(5*S)*B=5*(2*(S*B)) := by ac_rfl
    have E1:(5*S)*S=5*(S*S) := Nat.mul_assoc ..
    rw [E0,E1,Nat.add_comm (5*(B*B)),←Nat.mul_add]
    exact Y
  have extra' := Nat.mul_le_mul_right d extra
  have e1:(2*Q*B)*d=2*Q*(d*B) := by ac_rfl
  have e2:(5*(B*B))*d=5*(d*(B*B)) := by ac_rfl
  have e3:(Q*S)*d=Q*(S*d) := Nat.mul_assoc ..
  rw [Nat.add_mul,e1,e2,e3] at extra'
  have ext0 : 2*Q*(d*B)≤5*(d*(B*B))+5*Q*u := by omega
  have Y1 : 5*(B*B)=a*(B*B)+d*(B*B) := by rw [←Nat.add_mul,a1]
  have Y2 : 5*B=a*B+d*B := by rw [←Nat.add_mul,a1]
  rw [Y1,Y2] at exact
  simp only [Nat.mul_add] at exact ⊢
  rw [A1,Nat.mul_add (5*Q) S u]
  omega

theorem clipped_pair_cost {a b A B U V Q:Nat} (a0:0<a) (b0:0<b)
    (AA:A*max 5 a=Q) (BB:B*max 5 b=Q) (UU:U*a=Q) (VV:V*b=Q) :
    4*(Q*Q)+5*(a*(B*B)+b*(A*A))≤2*Q*(a*B+b*A)+5*Q*(U+V) := by
  by_cases ha:5≤a <;> by_cases hb:5≤b
  · rw [Nat.max_eq_right ha] at AA
    rw [Nat.max_eq_right hb] at BB
    have E : A=U := Nat.eq_of_mul_eq_mul_left a0 (by rw [Nat.mul_comm a A,Nat.mul_comm a U,AA,UU])
    have F : B=V := Nat.eq_of_mul_eq_mul_left b0 (by rw [Nat.mul_comm b B,Nat.mul_comm b V,BB,VV])
    rw [←E,←F]
    exact exact_pair_cost ha hb AA BB
  · have hB:b≤5 := by omega
    rw [Nat.max_eq_left hB] at BB
    rw [Nat.max_eq_right ha] at AA
    have E : A=U := Nat.eq_of_mul_eq_mul_left a0 (by rw [Nat.mul_comm a A,Nat.mul_comm a U,AA,UU])
    rw [←E]
    have T:=mixed_small_high_cost b0 hB ha (B:=A) (S:=B) (A:=V) (by rwa [Nat.mul_comm]) AA VV
    simpa [Nat.add_comm] using T
  · have hA:a≤5 := by omega
    rw [Nat.max_eq_left hA] at AA
    rw [Nat.max_eq_right hb] at BB
    have F : B=V := Nat.eq_of_mul_eq_mul_left b0 (by rw [Nat.mul_comm b B,Nat.mul_comm b V,BB,VV])
    rw [←F]
    exact mixed_small_high_cost a0 hA hb (by rwa [Nat.mul_comm]) BB UU
  · have hA:a≤5 := by omega
    have hB:b≤5 := by omega
    rw [Nat.max_eq_left hA] at AA
    rw [Nat.max_eq_left hB] at BB
    have E:A=B := Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
      (by rw [Nat.mul_comm 5 A,Nat.mul_comm 5 B,AA,BB])
    subst A
    exact both_small_cost a0 b0 (by rwa [Nat.mul_comm]) UU VV

end Hypertree.GraphCount
