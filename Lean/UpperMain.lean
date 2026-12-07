module

public import PortDegree
public import LinearMain

@[expose] public section

namespace Hypertree.Portal

def DeckOrder (j r e:Nat) := 4*r+3*PortalCount j e+2

theorem skeleton_completion {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    ∃ H, EdgeMaximal (DeckOrder j r e) H ∧ H.length≤
      2*r*r+18*(deckWidth j*deckWidth j)+4*(deckWidth j*2^(j+1))+6*r+
      PortalCount j e*(2*(4*r)) + PortalCount j e*(2^(j+1)*2^(j+1))+
      2*(3*PortalCount j e)*(4*r+3*PortalCount j e)+(4*r+3*PortalCount j e) := by
  have hP : 0<PortalCount j e := by unfold PortalCount; omega
  obtain ⟨H,hH,L⟩ := sparse_completion (by omega : 0<4*r+3*PortalCount j e)
    (skeleton_wf B) (skeleton_cycleFree B) (skeleton_old_sealed B)
    (denseDegree_exact B)
  have M:=skeleton_size (e:=e) B
  rw [deck_ports_length,digit_card] at M
  have e1 : 2*(3*deckWidth j*(3*deckWidth j))=18*(deckWidth j*deckWidth j) := by
    calc
      _ = (2*3*3)*(deckWidth j*deckWidth j) := by ac_rfl
      _ = _ := rfl
  have e2 : (2*(3^(j+1)*2^(j+1)))*2=4*(deckWidth j*2^(j+1)) := by
    unfold deckWidth
    rw [Nat.mul_comm _ 2]
    simp only [←Nat.mul_assoc]
  rw [e1,e2] at M
  exact ⟨H,hH,by omega⟩

theorem parametric_upper {j r e n:Nat} (B:r≤deckWidth j*deckSize j) (E:e≤3)
    (N:n=DeckOrder j r e) (S:2^(j+1)*2^(j+1)≤4*n) :
    ∃ H, EdgeMaximal n H ∧ 8*H.length≤n*n+2048*(deckWidth j*n) := by
  subst n
  let n:=DeckOrder j r e
  let k:=deckWidth j
  let P:=PortalCount j e
  let s:=2^(j+1)
  have nk : k≤n := by unfold n k DeckOrder PortalCount; omega
  have step (i:Nat) : 2^i≤3^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      exact Nat.mul_le_mul ih (by decide)
  have ks : s≤k := step (j+1)
  have kg : 3≤k := by unfold k deckWidth; rw [Nat.pow_succ]; have h:0<3^j:=Nat.pow_pos (by decide); omega
  have pmax:P≤16*k := by unfold P PortalCount; omega
  have ng : 4*r+3*P≤n := by unfold n DeckOrder P; omega
  have nr : 4*r≤n := by omega
  have T0 := Nat.mul_le_mul_left k nk
  have T1 := Nat.mul_le_mul_left k (Nat.le_trans ks nk)
  have T2 := Nat.mul_le_mul pmax (show 2*(4*r)≤2*n by omega)
  have T3 := Nat.mul_le_mul pmax S
  have T4 := Nat.mul_le_mul (show 2*(3*P)≤96*k by omega) ng
  have T5 := Nat.mul_le_mul_right n (show 1≤k by omega)
  simp only [Nat.one_mul] at T5
  have Q : (4*r)*(4*r)≤n*n := Nat.mul_le_mul nr nr
  have eq0:(4*r)*(4*r)=8*(2*r*r) := by
    calc
      _ = (4*4)*(r*r) := by ac_rfl
      _ = (8*2)*(r*r) := rfl
      _ = _ := by ac_rfl
  have eq1:(16*k)*(2*n)=32*(k*n) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm k 2 n,←Nat.mul_assoc]
  have eq2:(16*k)*(4*n)=64*(k*n) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm k 4 n,←Nat.mul_assoc]
  have eq4:(96*k)*n=96*(k*n) := Nat.mul_assoc .. 
  rw [eq0] at Q
  rw [eq1] at T2
  rw [eq2] at T3
  rw [eq4] at T4
  obtain ⟨H,H0,HM⟩:=skeleton_completion (e:=e) B
  change H.length≤2*r*r+18*(k*k)+4*(k*s)+6*r+
    P*(2*(4*r))+P*(s*s)+2*(3*P)*(4*r+3*P)+(4*r+3*P) at HM
  change P*(s*s)≤64*(k*n) at T3
  change ∃ H, EdgeMaximal n H ∧ 8*H.length≤n*n+2048*(k*n)
  exact ⟨H,H0,by omega⟩

theorem six_scale (n:Nat) (H:0<n) : ∃ j, 6^j≤n ∧ n<6^(j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases A:n=0
    · subst n
      exact ⟨0,by decide,by decide⟩
    · obtain ⟨j,L,U⟩:=ih (by omega)
      by_cases e:n+1<6^(j+1)
      · exact ⟨j,by omega,e⟩
      · refine ⟨j+1,by omega,?_⟩
        rw [Nat.pow_succ (m:=j+1)]
        omega

theorem two_pow_ge_succ (j:Nat) : j+1≤2^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

theorem width_size (j:Nat) : deckWidth j*deckSize j=3*6^j := by
  unfold deckWidth deckSize
  rw [digit_card,Nat.pow_succ]
  change (3^j*3)*2^j=3*(3*2)^j
  rw [Nat.mul_pow,Nat.mul_comm (3^j) 3,Nat.mul_assoc]

theorem squared_digits_le {j n:Nat} (H:6^j≤n) : 2^(j+1)*2^(j+1)≤4*n := by
  have Q:4^j≤6^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ,Nat.pow_succ]; omega
  have E:2^(j+1)*2^(j+1)=4*(4^j) := by
    rw [←Nat.mul_pow]
    change 4^(j+1)=4*(4^j)
    rw [Nat.pow_succ,Nat.mul_comm]
  rw [E]
  omega

theorem choose_order {j n:Nat} (H:2000*deckWidth j≤n) (U:n<6^(j+1)) :
    ∃ r e, r≤deckWidth j*deckSize j ∧ e≤3 ∧ n=DeckOrder j r e := by
  let k:=deckWidth j
  let P:=14*k+1
  let t:=(n-(3*P+2))%4
  let e:=(3*t)%4
  let r:=(n-(3*(P+e)+2))/4
  have kpos:0<k := Nat.pow_pos (by decide)
  have e0:e≤3 := by unfold e; omega
  have N:n=DeckOrder j r e := by
    unfold DeckOrder PortalCount
    change n=4*r+3*(P+e)+2
    unfold r e t P at *
    omega
  have cap:r≤deckWidth j*deckSize j := by
    rw [width_size]
    rw [Nat.pow_succ] at U
    unfold DeckOrder at N
    omega
  exact ⟨r,e,cap,e0,N⟩

/-- Rational form of the upper asymptotic at every sufficiently large order. -/
theorem eventual_upper (C:Nat) :
    ∃ threshold, ∀ n≥threshold, ∃ H, EdgeMaximal n H ∧ 8*C*H.length≤(C+1)*(n*n) := by
  let J:=6144*(C+1)
  refine ⟨6^J,?_⟩
  intro n Hn
  have npos:0<n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) Hn
  obtain ⟨j,L,U⟩:=six_scale n npos
  have le:J≤j := by
    by_cases Q:J≤j
    · exact Q
    · have Q':j+1≤J := by omega
      have X:=Nat.pow_le_pow_right (n:=6) (by decide) Q'
      omega
  have T := two_pow_ge_succ j
  have M:6144*(C+1)≤2^j := by unfold J at le; omega
  have HQ:2048*(C+1)*deckWidth j≤n := by
    have A:=Nat.mul_le_mul_right (3^j) M
    have E:6^j=2^j*(3^j) := by rw [←Nat.mul_pow]
    rw [E] at L
    unfold deckWidth
    rw [Nat.pow_succ]
    calc
      _ = (2048*3)*(C+1)*3^j := by ac_rfl
      _ ≤ n := Nat.le_trans A L
  have F : 2000*deckWidth j≤n := by
    have H:=Nat.mul_le_mul_right (deckWidth j) (show 2000≤2048*(C+1) by omega)
    exact Nat.le_trans H HQ
  obtain ⟨r,e,B,E,N⟩:=choose_order F U
  obtain ⟨H,HH,M⟩:=parametric_upper B E N (squared_digits_le L)
  have lhs:=Nat.mul_le_mul_left C M
  have strong:2048*C*deckWidth j≤n := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2048*C≤2048*(C+1) by omega)) HQ
  have grad:=Nat.mul_le_mul_right n strong
  refine ⟨H,HH,?_⟩
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm C 8] at lhs
  have align : C*(2048*(deckWidth j*n))=(2048*C*deckWidth j)*n := by ac_rfl
  rw [align] at lhs
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Hypertree.Portal
