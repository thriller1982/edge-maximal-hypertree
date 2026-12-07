module

public import DiagonalDegree
public import QuantitativeUpper

@[expose] public section

namespace Hypertree.Portal.Reuse

def DiagonalOrder (X:DiagWidth) (r e:Nat) := 4*r+3*PortalCount X e+2

theorem diag_skeleton_completion {X:DiagWidth} {r e:Nat} (B:r≤width X*width X) :
    ∃ H, EdgeMaximal (DiagonalOrder X r e) H ∧ H.length≤
      2*r*r+26*(width X*width X)+6*r+
      PortalCount X e*(2*(4*r)) + PortalCount X e*((99*width X)*(99*width X))+
      2*(3*PortalCount X e)*(4*r+3*PortalCount X e)+(4*r+3*PortalCount X e) := by
  have hP : 0<PortalCount X e := by unfold PortalCount; omega
  obtain ⟨H,hH,L⟩ := sparse_completion (by omega : 0<4*r+3*PortalCount X e)
    (skeleton_wf B) (skeleton_cycleFree B) (skeleton_old_sealed B) (denseDegree B)
  have M:=skeleton_size (e:=e) B
  rw [deck_ports_length] at M
  let k:=width X
  have e1 : 2*(3*k*(3*k))=18*(k*k) := by
    calc
      _ = (2*3*3)*(k*k) := by ac_rfl
      _ = _ := rfl
  have e2 : (2*(k*(2*k)))*2=8*(k*k) := by
    calc
      _ = (2*2*2)*(k*k) := by ac_rfl
      _ = _ := rfl
  change _≤2*r*r+2*(3*k*(3*k))+(2*(k*(2*k)))*2+2*r*3 at M
  rw [e1,e2] at M
  dsimp only [k] at M
  exact ⟨H,hH,by omega⟩

theorem choose_diag_order {X:DiagWidth} {n:Nat}
    (H:50*width X≤n) (U:n≤width X*width X) :
    ∃ r e,r≤width X*width X ∧ e≤3 ∧ n=DiagonalOrder X r e := by
  let k:=width X
  let P:=14*k+1
  let t:=(n-(3*P+2))%4
  let e:=(3*t)%4
  let r:=(n-(3*(P+e)+2))/4
  have K:3≤k := by
    have j:0<k := X.positive
    by_cases hh:3≤k
    · exact hh
    · have E:k=1∨k=2 := by omega
      obtain E|E:=E <;> change 50*k≤n at H <;> change n≤k*k at U <;> rw [E] at H U <;> omega
  have E:e≤3 := by unfold e; omega
  have N:n=DiagonalOrder X r e := by
    unfold DiagonalOrder PortalCount
    change n=4*r+3*(P+e)+2
    unfold r e t P at *
    omega
  have cap:r≤width X*width X := by unfold DiagonalOrder at N; omega
  exact ⟨r,e,cap,E,N⟩

theorem diagonal_width_budget {X:DiagWidth} {n:Nat}
    (H:50*width X≤n) (W:n≤width X*width X) :
    ∃ H, EdgeMaximal n H ∧ 8*H.length≤n*n+2000000*(width X)^3 := by
  obtain ⟨r,e,B,E,N⟩:=choose_diag_order H W
  let k:=width X
  let P:=PortalCount X e
  have kg:2≤k := by
    have j:0<k:=X.positive
    by_cases x:2≤k
    · exact x
    · have t:k=1 := by omega
      change 50*k≤n at H
      change n≤k*k at W
      rw [t] at H W
      omega
  have pmax:P≤16*k := by unfold P PortalCount; omega
  have ng:4*r+3*P≤n := by unfold DiagonalOrder at N; omega
  have nr:4*r≤n := by omega
  have wn:n≤k*k := W
  have kk:k*k≤k*k*k :=
    by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (k*k) (show 1≤k by omega)
  have nka : k*n≤k*k*k := by
    have E:= Nat.mul_le_mul_left k wn
    rwa [←Nat.mul_assoc] at E
  have T2 := Nat.mul_le_mul pmax (show 2*(4*r)≤2*n by omega)
  have T3 := Nat.mul_le_mul_right ((99*k)*(99*k)) pmax
  have T4 := Nat.mul_le_mul (show 2*(3*P)≤96*k by omega) ng
  have Q : (4*r)*(4*r)≤n*n := Nat.mul_le_mul nr nr
  have eq0:(4*r)*(4*r)=8*(2*r*r) := by
    calc
      _ = (4*4)*(r*r) := by ac_rfl
      _ = (8*2)*(r*r) := rfl
      _ = _ := by ac_rfl
  have eq1:(16*k)*(2*n)=32*(k*n) := by
    rw [Nat.mul_assoc,Nat.mul_left_comm k 2 n,←Nat.mul_assoc]
  have E3:(16*k)*((99*k)*(99*k))=156816*(k*k*k) := by
    calc
      _=(16*99*99)*(k*k*k) := by ac_rfl
      _=_ := rfl
  rw [eq0] at Q
  rw [eq1] at T2
  rw [E3] at T3
  rw [Nat.mul_assoc 96 k n] at T4
  obtain ⟨H,H0,HM⟩:=diag_skeleton_completion (e:=e) B
  change H.length≤2*r*r+26*(k*k)+6*r+
    P*(2*(4*r))+P*((99*k)*(99*k))+2*(3*P)*(4*r+3*P)+(4*r+3*P) at HM
  refine ⟨H,N.symm ▸ H0,?_⟩
  change 8*H.length≤n*n+2000000*k^3
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
  omega

private theorem exists_least_nat (p:Nat→Prop) (em:∃ v,p v) :
    ∃ v,p v ∧ ∀ u<v,¬p u := by
  classical
  obtain ⟨v,hv⟩:=em
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases H:∃ x,x<v ∧ p x
    · obtain ⟨x,X,hx⟩:=H
      exact ih x X hx
    · exact ⟨v,hv,fun x a b=>H ⟨x,a,b⟩⟩

theorem square_scale (n:Nat) (H:2601<n) :
    ∃ k,52≤k ∧ (k-1)*(k-1)<n ∧ n≤k*k := by
  have hn : 1≤n := by omega
  have E:∃ k,n≤k*k := by
    refine ⟨n,?_⟩
    have T:=Nat.mul_le_mul_left n hn
    simpa using T
  obtain ⟨k,B,L⟩:=exists_least_nat _ E
  have K : 52≤k := by
    by_cases h:52≤k
    · exact h
    · have p:k≤51 := by omega
      have q:=Nat.mul_le_mul p p
      omega
  have low := L (k-1) (by omega : k-1<k)
  exact ⟨k,K,by omega,B⟩

/-- Exact square-root-scale upper bound, with no progression-free set input. -/
theorem diagonal_sqrt_upper (n:Nat) (H:2601<n) :
    ∃ k,k*k≤4*n ∧ ∃ H,EdgeMaximal n H ∧
      8*H.length≤n*n+2000000*k^3 := by
  obtain ⟨k,K,lo,hi⟩:=square_scale n H
  let X : DiagWidth := ⟨k,by omega⟩
  have Lower : 50*k≤n := by
    let z:=k-1
    have T:z≥51 := by unfold z; omega
    have Z:=Nat.mul_le_mul_right z T
    change z*z<n at lo
    have E : 50*(z+1)≤51*z := by rw [Nat.mul_add]; omega
    have eq:k=z+1 := by unfold z; omega
    omega
  have Upper:k*k≤4*n := by
    have hk:k≤2*(k-1) := by omega
    have hK:=Nat.mul_le_mul hk hk
    have conv:(2*(k-1))*(2*(k-1))=4*((k-1)*(k-1)) := by
      calc
        _=(2*2)*((k-1)*(k-1)) := by ac_rfl
        _=_ := rfl
    rw [conv] at hK
    omega
  exact ⟨k,Upper,diagonal_width_budget (X:=X) Lower hi⟩


theorem square_scale_error {n k m C:Nat} (P:k*k≤4*n) (M:8*m≤n*n+C*k^3) :
    (8*m-n*n)^2≤(8*C)^2*n^3 := by
  have A:8*m-n*n≤C*k^3 := by omega
  have B:=pow_comparison (i:=2) A
  rw [Nat.mul_pow C (k^3) 2,pow_swap k 2 3] at B
  have D : k^2=k*k := by rw [Nat.pow_succ,Nat.pow_one]
  rw [D] at B
  have T:=pow_comparison (i:=3) P
  rw [Nat.mul_pow 4 n 3] at T
  have R:=Nat.mul_le_mul_left (C^2) T
  have eq : C^2*(4^3*n^3)=(8*C)^2*n^3 := by
    rw [Nat.mul_pow 8 C 2]
    calc
      _=4^3*C^2*n^3 := by ac_rfl
      _=_ := rfl
  rw [eq] at R
  exact Nat.le_trans B R

/-- End-to-end integer certificate for f(n)≤n²/8+O(n^(3/2)). -/
theorem diagonal_power_upper (n:Nat) (H:2601<n) :
    ∃ H,EdgeMaximal n H ∧ (8*H.length-n*n)^2≤16000000^2*n^3 := by
  obtain ⟨k,P,H,E,M⟩:=diagonal_sqrt_upper n H
  have R:=square_scale_error (C:=2000000) P M
  exact ⟨H,E,R⟩

end Hypertree.Portal.Reuse
