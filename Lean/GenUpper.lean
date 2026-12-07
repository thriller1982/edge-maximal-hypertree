module

public import GenPortDegree

@[expose] public section

namespace Hypertree.Portal.APSupply

def DeckOrder (X:APSet) (r e:Nat) := 4*r+3*PortalCount X e+2

theorem skeleton_completion {X:APSet} {r e:Nat} (B:r≤deckWidth X*deckSize X) :
    ∃ H, EdgeMaximal (DeckOrder X r e) H ∧ H.length≤
      2*r*r+18*(deckWidth X*deckWidth X)+4*(deckWidth X*(2*deckSize X))+6*r+
      PortalCount X e*(2*(4*r)) + PortalCount X e*((2*deckSize X)*(2*deckSize X))+
      2*(3*PortalCount X e)*(4*r+3*PortalCount X e)+(4*r+3*PortalCount X e) := by
  have hP : 0<PortalCount X e := by unfold PortalCount; omega
  obtain ⟨H,hH,L⟩ := sparse_completion (by omega : 0<4*r+3*PortalCount X e)
    (skeleton_wf B) (skeleton_cycleFree B) (skeleton_old_sealed B)
    (denseDegree_exact B)
  have M:=skeleton_size (e:=e) B
  rw [deck_ports_length,digit_card] at M
  have e1 : 2*(3*deckWidth X*(3*deckWidth X))=18*(deckWidth X*deckWidth X) := by
    calc
      _ = (2*3*3)*(deckWidth X*deckWidth X) := by ac_rfl
      _ = _ := rfl
  have e2 : (2*((deckWidth X)*(2*deckSize X)))*2=4*(deckWidth X*(2*deckSize X)) := by
    rw [Nat.mul_comm _ 2]
    simp only [←Nat.mul_assoc]
  rw [e1,e2] at M
  exact ⟨H,hH,by omega⟩



theorem cap_pos (X:APSet) : 0<X.cap := by
  obtain ⟨a,ha⟩:=List.exists_mem_of_length_pos X.pos
  have b:=X.bound a ha
  omega

theorem deck_size_bound (X:APSet) : deckSize X≤X.cap := by
  have h:=length_le_mem X.digits (List.range X.cap) X.nodup (by
    intro a ha
    exact List.mem_range.mpr (X.bound _ ha))
  simpa [deckSize] using h

theorem choose_order {X:APSet} {n:Nat}
    (H:50*deckWidth X≤n) (U:n≤4*(deckWidth X*deckSize X)) :
    ∃ r e,r≤deckWidth X*deckSize X ∧ e≤3 ∧ n=DeckOrder X r e := by
  let k:=deckWidth X
  let P:=14*k+1
  let t:=(n-(3*P+2))%4
  let e:=(3*t)%4
  let r:=(n-(3*(P+e)+2))/4
  have K:3≤k := by unfold k deckWidth; have h:=cap_pos X; omega
  have E:e≤3 := by unfold e; omega
  have N:n=DeckOrder X r e := by
    unfold DeckOrder PortalCount
    change n=4*r+3*(P+e)+2
    unfold r e t P at *
    omega
  have cap:r≤deckWidth X*deckSize X := by unfold DeckOrder at N; omega
  exact ⟨r,e,cap,E,N⟩

theorem width_budget {X:APSet} {n:Nat}
    (H:50*deckWidth X≤n) (U:n≤4*(deckWidth X*deckSize X))
    (W:n≤deckWidth X*deckWidth X) :
    ∃ H, EdgeMaximal n H ∧ 8*H.length≤n*n+2048*(deckWidth X)^3 := by
  obtain ⟨r,e,B,E,N⟩:=choose_order H U
  let k:=deckWidth X
  let P:=PortalCount X e
  let s:=2*deckSize X
  have kg:3≤k := by unfold k deckWidth; have h:=cap_pos X; omega
  have pmax:P≤16*k := by unfold P PortalCount; omega
  have sk:s≤k := by
    have h:=deck_size_bound X
    unfold s k deckWidth
    omega
  have ng:4*r+3*P≤n := by unfold DeckOrder at N; omega
  have nr:4*r≤n := by omega
  have wn:n≤k*k := W
  have kk:k*k≤k*k*k :=
    by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (k*k) (show 1≤k by omega)
  have nka : k*n≤k*k*k := by
    have E:= Nat.mul_le_mul_left k wn
    rwa [←Nat.mul_assoc] at E
  have wax : k*s≤k*k := Nat.mul_le_mul_left k sk
  have T2 := Nat.mul_le_mul pmax (show 2*(4*r)≤2*n by omega)
  have T3 := Nat.mul_le_mul pmax (Nat.mul_le_mul sk sk)
  have T4 := Nat.mul_le_mul (show 2*(3*P)≤96*k by omega) ng
  have Q : (4*r)*(4*r)≤n*n := Nat.mul_le_mul nr nr
  have eq0:(4*r)*(4*r)=8*(2*r*r) := by
    calc
      _ = (4*4)*(r*r) := by ac_rfl
      _ = (8*2)*(r*r) := rfl
      _ = _ := by ac_rfl
  have eq1:(16*k)*(2*n)=32*(k*n) := by
    rw [Nat.mul_assoc,Nat.mul_left_comm k 2 n,←Nat.mul_assoc]
  rw [eq0] at Q
  rw [eq1] at T2
  rw [Nat.mul_assoc 96 k n] at T4
  obtain ⟨H,H0,HM⟩:=skeleton_completion (e:=e) B
  change H.length≤2*r*r+18*(k*k)+4*(k*s)+6*r+
    P*(2*(4*r))+P*(s*s)+2*(3*P)*(4*r+3*P)+(4*r+3*P) at HM
  change P*(s*s)≤16*k*(k*k) at T3
  have E3:(16*k)*(k*k)=16*(k*k*k) := by ac_rfl
  rw [E3] at T3
  refine ⟨H,N.symm ▸ H0,?_⟩
  change 8*H.length≤n*n+2048*k^3
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
  omega

end Hypertree.Portal.APSupply
