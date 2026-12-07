module

public import LinearGraph

@[expose] public section

namespace Hypertree.Weighted

theorem two_capped_product {A B Q:Nat} (ha:A≤Q) (hb:B≤Q) :
    Q*(A+B)≤Q*Q+A*B := by
  let u:=Q-A
  have hq : Q=A+u := by omega
  have h1 : Q*Q=Q*A+Q*u := by
    calc
      Q*Q=Q*(A+u) := congrArg (Nat.mul Q) hq
      _=Q*A+Q*u := Nat.mul_add ..
  have h2 : Q*B=A*B+u*B := by
    calc
      Q*B=(A+u)*B := congrArg (fun x=>x*B) hq
      _=A*B+u*B := Nat.add_mul ..
  have h3:=Nat.mul_le_mul_left u hb
  rw [Nat.mul_comm u Q] at h3
  rw [Nat.mul_add,h1,h2]
  omega

theorem local_excess {t S Q A F:Nat}
    (ht:2≤t) (hs:S≤4*t+2) (hA:A≤Q*S)
    (hsmall:5*A≤(t-2)*(Q*S)) (hzero:t=2→A=0)
    (hp:2*(Q*A)≤(Q*Q)*S+(t-2)*F) :
    2*(Q*(4*(Q*S)+A))≤40*((Q*Q)*t)+5*F := by
  let K:=Q*Q
  have hs' : Q*S≤Q*(4*t+2) := Nat.mul_le_mul_left Q hs
  have hsq : K*S≤K*(4*t+2) := Nat.mul_le_mul_left K hs
  rw [Nat.mul_add,Nat.mul_left_comm Q 4,Nat.mul_comm Q 2] at hs'
  rw [Nat.mul_add,Nat.mul_left_comm K 4,Nat.mul_comm K 2] at hsq
  change 2*(Q*A)≤K*S+(t-2)*F at hp
  by_cases hst : t≤4
  · have htcase : t=2 ∨ t=3 ∨ t=4 := by omega
    have hbase : 4*(Q*S)+A≤20*(Q*t) := by
      obtain rfl|rfl|rfl := htcase
      · have hz:=hzero rfl
        rw [Nat.mul_comm Q 2]
        omega
      · rw [Nat.mul_comm Q 3]
        have hb := Nat.mul_le_mul_left Q (show S≤14 by omega)
        rw [Nat.mul_comm Q 14] at hb
        omega
      · rw [Nat.mul_comm Q 4]
        have hb := Nat.mul_le_mul_left Q (show S≤18 by omega)
        rw [Nat.mul_comm Q 18] at hb
        omega
    have h := Nat.mul_le_mul_left Q hbase
    rw [Nat.mul_left_comm Q 20,←Nat.mul_assoc Q Q] at h
    omega
  · rw [Nat.mul_add,Nat.mul_left_comm Q 4,←Nat.mul_assoc Q Q]
    change 2*(4*(K*S)+Q*A)≤40*(K*t)+5*F
    have hQa := Nat.mul_le_mul_left Q hA
    rw [←Nat.mul_assoc] at hQa
    change Q*A≤K*S at hQa
    by_cases he : 4*(K*S)+Q*A≤20*(K*t)
    · omega
    · let E:=4*(K*S)+Q*A-20*(K*t)
      let j:=t-5
      have htj : t-2=j+3 := by omega
      have he1 : 4*(K*S)+Q*A=20*(K*t)+E := by omega
      have he2 : E≤10*K := by omega
      have he3 : 2*E+4*(K*t)≤(j+3)*F+18*K := by
        rw [←htj]
        omega
      have hnum : 20*j+90≤20*t := by omega
      have hJ := Nat.mul_le_mul_left j he2
      have hNum := Nat.mul_le_mul_right K hnum
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm t K,Nat.mul_comm j K] at hNum
      rw [Nat.mul_left_comm j 10,Nat.mul_comm j K] at hJ
      have hEJ : 2*(j*E)+90*K≤20*(K*t) := by omega
      have htri:=Nat.mul_le_mul_left 5 he3
      simp only [Nat.mul_add,←Nat.mul_assoc 5 4,←Nat.mul_assoc 5 2,←Nat.mul_assoc 5 18] at htri
      have hh : 2*((j+3)*E)≤5*((j+3)*F) := by
        rw [Nat.add_mul j 3]
        omega
      rw [Nat.mul_left_comm 2 (j+3),Nat.mul_left_comm 5 (j+3)] at hh
      have heF := Nat.le_of_mul_le_mul_left hh (by omega : 0<j+3)
      omega

end Hypertree.Weighted
