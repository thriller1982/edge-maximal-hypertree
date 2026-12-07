module

public import SphereDigits
public import GenUpper

@[expose] public section

namespace Hypertree.Portal.APSupply

def widthExponent (t:Nat) := t*(t+1)
def capacityExponent (t:Nat) := 2*t*(t-1)

theorem sphere_size {t:Nat} (T:3≤t) :
    ∃ X:APSet,deckWidth X=3*2^widthExponent t ∧
      2^(t*(t-3))≤deckSize X := by
  let h:=2^t
  have hp:0<h := Nat.pow_pos (by decide)
  obtain ⟨X,Xcap,H⟩:=exists_sphere_set h t hp
  have denom : t*(h*h)+1≤2^(3*t) := by
    have HT:t+1≤h := two_pow_ge_succ t
    have D := Nat.mul_le_mul_right (h*h) HT
    have SH:1≤h*h := Nat.mul_pos hp hp
    rw [Nat.succ_mul] at D
    have eq : h*(h*h)=2^(3*t) := by
      unfold h
      rw [←Nat.pow_add,←Nat.pow_add]
      congr 1
      omega
    rw [eq] at D
    omega
  have Q:=Nat.le_trans H (Nat.mul_le_mul_right X.digits.length denom)
  have XQ : h^t=2^(3*t)*2^(t*(t-3)) := by
    unfold h
    rw [←Nat.pow_mul,←Nat.pow_add]
    have e := congrArg (t*·) (show 3+(t-3)=t by omega)
    change t*(3+(t-3))=t*t at e
    rw [Nat.mul_add,Nat.mul_comm t 3] at e
    rw [e]
  rw [XQ] at Q
  have LC:=Nat.le_of_mul_le_mul_left Q (Nat.pow_pos (a:=2) (by decide))
  refine ⟨X,?_,LC⟩
  unfold deckWidth widthExponent
  rw [Xcap]
  congr 1
  unfold h
  rw [show 2=2^1 by decide,←Nat.pow_add,←Nat.pow_mul,Nat.add_comm 1 t,Nat.mul_comm]

theorem sphere_capacity {t:Nat} (Z:3≤t) {X:APSet}
    (K:deckWidth X=3*2^widthExponent t) (D:2^(t*(t-3))≤deckSize X) :
    2^capacityExponent t≤4*(deckWidth X*deckSize X) := by
  have E : widthExponent t+t*(t-3)=capacityExponent t := by
    have A := congrArg (t*·) (show 3+(t-3)=t by omega)
    have B := congrArg (t*·) (show 1+(t-1)=t by omega)
    simp only [Nat.mul_add,Nat.mul_one] at A B
    unfold widthExponent capacityExponent
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  have H:=Nat.mul_le_mul_left (2^widthExponent t) D
  rw [←Nat.pow_add,E] at H
  rw [K,Nat.mul_assoc]
  exact Nat.le_trans H (by omega)

theorem capacity_mono {s t:Nat} (H:s≤t) : capacityExponent s≤capacityExponent t :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 2 H) (Nat.sub_le_sub_right H 1)

theorem exists_least_nat (p:Nat→Prop) (em:∃ v,p v) :
    ∃ v,p v ∧ ∀ u<v,¬p u := by
  classical
  obtain ⟨v,hv⟩:=em
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases H:∃ x,x<v ∧ p x
    · obtain ⟨x,X,hx⟩:=H
      exact ih x X hx
    · exact ⟨v,hv,fun x a b=>H ⟨x,a,b⟩⟩

theorem sphere_scale (n T:Nat) (A:2^capacityExponent T<n) :
    ∃ t,T<t ∧ 2^capacityExponent (t-1)<n ∧ n≤2^capacityExponent t := by
  have E : ∃ t,n≤2^capacityExponent t := by
    refine ⟨n+2,?_⟩
    have C : (n+2)≤capacityExponent (n+2) := by
      have h:1≤n+2-1 := by omega
      have h2:=Nat.mul_le_mul_left (2*(n+2)) h
      rw [Nat.mul_one] at h2
      unfold capacityExponent
      omega
    exact Nat.le_trans (by have R:=two_pow_ge_succ (n+2); omega)
      (Nat.pow_le_pow_right (n:=2) (by decide) C)
  obtain ⟨t,lo,least⟩:=exists_least_nat _ E
  have up:T<t := by
    by_cases ht:T<t
    · exact ht
    · have can := Nat.pow_le_pow_right (n:=2) (by decide) (capacity_mono (show t≤T by omega))
      omega
  have e := least (t-1) (by omega)
  exact ⟨t,up,by omega,lo⟩

theorem width_expand (z:Nat) : widthExponent (z+2)=z*z+5*z+6 := by
  unfold widthExponent
  simp only [Nat.mul_add,Nat.add_mul]
  have e : z*(2+1)=3*z := by rw [Nat.mul_comm]
  -- After distributivity, all nonconstant terms are either z or z*z.
  omega

theorem previous_capacity_expand (z:Nat) :
    capacityExponent (z+2-1)=2*(z*z)+2*z := by
  unfold capacityExponent
  have m:z+2-1=z+1 := by omega
  rw [m,show z+1-1=z by omega]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one]

theorem width_margin {t:Nat} (H:25≤t) :
    widthExponent t+8≤capacityExponent (t-1) := by
  let z:=t-2
  have E:t=z+2 := by unfold z; omega
  have Z:23≤z := by unfold z; omega
  rw [E,width_expand,previous_capacity_expand]
  have M:=Nat.mul_le_mul_right z (show 23≤z by omega)
  omega

theorem width_comparison {u v t:Nat} (H:u<2*v) (LL:11*u+3≤t) :
    u*widthExponent t≤v*capacityExponent (t-1) := by
  let z:=t-2
  have E:t=z+2 := by unfold z; omega
  have Z:11*u+1≤z := by unfold z; omega
  rw [E,width_expand,previous_capacity_expand]
  have H1: u+1≤2*v := by omega
  have HM := Nat.mul_le_mul_right (z*z) H1
  have R:=Nat.mul_le_mul_right z (show 11*u≤z by omega)
  have Z1:1≤z := by omega
  have Ug : u≤u*z := by
    have S:=Nat.mul_le_mul_left u Z1
    rwa [Nat.mul_one] at S
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at HM ⊢
  have e1 : u*(5*z)=5*(u*z) := by ac_rfl
  have e2 : v*(2*(z*z))=2*(v*(z*z)) := by ac_rfl
  have e3 : u*6=6*u := Nat.mul_comm ..
  have e4 : 11*u*z=11*(u*z) := Nat.mul_assoc ..
  rw [e1,e2,e3]
  rw [e4] at R
  omega

theorem sphere_completed {T n:Nat} (T0:25≤T) (H:2^capacityExponent T<n) :
    ∃ t,T<t ∧ 2^capacityExponent (t-1)<n ∧ n≤2^capacityExponent t ∧
      ∃ H,EdgeMaximal n H ∧ 8*H.length≤n*n+55296*2^(3*widthExponent t) := by
  obtain ⟨t,Tt,prev,next⟩:=sphere_scale n T H
  obtain ⟨X,K,D⟩:=sphere_size (show 3≤t by omega)
  have Fit := Nat.le_trans next (sphere_capacity (by omega : 3≤t) K D)
  have Lower : 50*deckWidth X≤n := by
    rw [K]
    calc
      _=150*2^widthExponent t := by simp only [←Nat.mul_assoc]
      _≤2^(widthExponent t+8) := by
        rw [Nat.pow_add,Nat.mul_comm (2^widthExponent t)]
        exact Nat.mul_le_mul_right _ (by decide)
      _≤2^capacityExponent (t-1) :=
        Nat.pow_le_pow_right (n:=2) (by decide) (width_margin (by omega : 25≤t))
      _≤n := Nat.le_of_lt prev
  have Upper : n≤deckWidth X*deckWidth X := by
    have ev : capacityExponent t≤widthExponent t+widthExponent t := by
      unfold capacityExponent widthExponent
      rw [Nat.mul_assoc 2 t,←Nat.two_mul]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t (by omega))
    have V := Nat.pow_le_pow_right (n:=2) (by decide) ev
    rw [Nat.pow_add] at V
    have E : 2^widthExponent t≤deckWidth X := by rw [K]; omega
    exact Nat.le_trans next (Nat.le_trans V (Nat.mul_le_mul E E))
  obtain ⟨J,JH,JM⟩:=width_budget Lower Fit Upper
  have EQ : 2048*(deckWidth X)^3=55296*2^(3*widthExponent t) := by
    rw [K,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (widthExponent t) 3,←Nat.mul_assoc]
  rw [EQ] at JM
  exact ⟨t,Tt,prev,next,J,JH,JM⟩

/-- Every rational exponent strictly above 3/2 bounds the one-sided error.
    For u=2q, v=q+1 the right-hand exponent divided by u is 3/2+3/(2q). -/
theorem sphere_power_upper {u v:Nat} (P:u<2*v) :
    ∃ threshold, ∀ n≥threshold, ∃ H, EdgeMaximal n H ∧
      (8*H.length-n*n)^u≤55296^u*n^(3*v) := by
  let T:=25+(11*u+3)
  refine ⟨2^capacityExponent T+1,?_⟩
  intro n hn
  obtain ⟨t,Tt,prev,next,H,H0,E⟩:=sphere_completed (n:=n) (T:=T)
    (by unfold T; omega) (by omega)
  have A:=pow_comparison (i:=u) (show 8*H.length-n*n≤55296*2^(3*widthExponent t) by omega)
  rw [Nat.mul_pow,←Nat.pow_mul] at A
  have C := width_comparison P (show 11*u+3≤t by unfold T at Tt; omega)
  have LC:=Nat.mul_le_mul_left 3 C
  have L0 : (3*widthExponent t)*u≤capacityExponent (t-1)*(3*v) := by
    have R0:(3*widthExponent t)*u=3*(u*widthExponent t) := by ac_rfl
    have R1:capacityExponent (t-1)*(3*v)=3*(v*capacityExponent (t-1)) := by ac_rfl
    rwa [R0,R1]
  have Mon := Nat.pow_le_pow_right (n:=2) (by decide) L0
  rw [Nat.pow_mul 2 (capacityExponent (t-1)) (3*v)] at Mon
  have R:=Nat.le_trans Mon (pow_comparison (i:=3*v) (Nat.le_of_lt prev))
  exact ⟨H,H0,Nat.le_trans A (Nat.mul_le_mul_left _ R)⟩



/-- Converting the integer scale to a squared one-sided error bound,
    with a symbolic multiplicative constant throughout. -/
theorem squared_scale_bound {n s t m c:Nat} (T:2≤t)
    (prev:2^capacityExponent (t-1)<n) (U:n≤2^(s*s))
    (JM:8*m≤n*n+c*2^(3*widthExponent t)) :
    (8*m-n*n)^2≤c^2*(n^3*2^(24*s+36)) := by
  let z:=t-2
  have te : t=z+2 := by unfold z; omega
  have L : z≤s := by
    by_cases E:z≤s
    · exact E
    · have ZZ:=Nat.mul_le_mul (show s≤z by omega) (show s≤z by omega)
      have W:z*z≤capacityExponent (t-1) := by
        rw [te,previous_capacity_expand]
        omega
      have V:=Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_trans ZZ W)
      omega
  have exp_comp : (3*widthExponent t)*2≤(capacityExponent (t-1))*3+(24*s+36) := by
    rw [te,width_expand,previous_capacity_expand]
    simp only [Nat.mul_add,Nat.add_mul]
    have M:=Nat.mul_le_mul_left 24 L
    omega
  have JA:8*m-n*n≤c*2^(3*widthExponent t) := by omega
  have A : (8*m-n*n)^2≤(c*2^(3*widthExponent t))^2 :=
    pow_comparison JA
  rw [Nat.mul_pow,←Nat.pow_mul] at A
  have V:=Nat.pow_le_pow_right (n:=2) (by decide) exp_comp
  rw [Nat.pow_add 2 (capacityExponent (t-1)*3) (24*s+36),
    Nat.pow_mul 2 (capacityExponent (t-1)) 3] at V
  have W:=pow_comparison (i:=3) (Nat.le_of_lt prev)
  have E := Nat.mul_le_mul_right (2^(24*s+36)) W
  have F : 2^((3*widthExponent t)*2)≤n^3*2^(24*s+36) := Nat.le_trans V E
  exact Nat.le_trans A (Nat.mul_le_mul_left (c^2) F)

theorem sphere_subexp_error {n s:Nat}
    (H:2^capacityExponent 25<n) (U:n≤2^(s*s)) :
    ∃ H, EdgeMaximal n H ∧
      (8*H.length-n*n)^2≤55296^2*(n^3*2^(24*s+36)) := by
  obtain ⟨t,Tt,prev,_,J,JH,JM⟩:=sphere_completed (T:=25) (n:=n) (Nat.le_refl 25) H
  have T:2≤t := by omega
  have R := squared_scale_bound (n:=n) (s:=s) (t:=t) (m:=J.length) (c:=55296) T prev U JM
  exact ⟨J,JH,R⟩

end Hypertree.Portal.APSupply
