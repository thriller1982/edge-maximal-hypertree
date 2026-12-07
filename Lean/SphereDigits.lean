module

public import GenDigits

@[expose] public section

namespace Hypertree.Portal.APSupply

def box (h:Nat) : Nat→List (List Nat)
  | 0=>[[]]
  | t+1=>(List.range h).flatMap fun a=>(box h t).map (a::·)

theorem box_mem_succ {h t:Nat} {L:List Nat} :
    L∈box h (t+1) ↔ ∃ a<h,∃ M∈box h t,L=a::M := by
  simp only [box,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨a,H,M,U,rfl⟩
    exact ⟨a,H,M,U,rfl⟩
  · rintro ⟨a,H,M,U,rfl⟩
    exact ⟨a,H,M,U,rfl⟩

theorem box_mem_len {h t:Nat} {L:List Nat} (H:L∈box h t) : L.length=t := by
  induction t generalizing L with
  | zero => simp [box] at H; simp [H]
  | succ t ih =>
    obtain ⟨a,ha,M,Mh,rfl⟩:=box_mem_succ.mp H
    simp [ih Mh]

theorem box_length (h t:Nat) : (box h t).length=h^t := by
  induction t with
  | zero => simp [box]
  | succ t ih =>
    change ((List.range h).flatMap (fun a=>(box h t).map (a::·))).length=h^(t+1)
    rw [flatmap_const_length (List.range h) (fun a=>(box h t).map (a::·)) (box h t).length (by intros; simp),
      List.length_range,ih,Nat.pow_succ,Nat.mul_comm]

theorem box_nodup (h t:Nat) : (box h t).Nodup := by
  induction t with
  | zero => simp [box]
  | succ t ih =>
    have H : ∀ A:List Nat,A.Nodup →
        (A.flatMap (fun a=>(box h t).map (a::·))).Nodup := by
      intro A nd
      induction A with
      | nil => simp
      | cons a l il =>
        obtain ⟨hd,hl⟩:=List.nodup_cons.mp nd
        rw [List.flatMap_cons]
        apply List.pairwise_append.mpr
        refine ⟨List.pairwise_map.mpr (ih.imp (fun h e=>h (List.cons.inj e).2)),il hl,?_⟩
        intro x hx y hy eq
        obtain ⟨b,hb,H⟩:=List.mem_flatMap.mp hy
        obtain ⟨u,_,rfl⟩:=List.mem_map.mp hx
        obtain ⟨v,_,rfl⟩:=List.mem_map.mp H
        exact hd ((List.cons.inj eq).1.symm ▸ hb)
    exact H _ (List.nodup_range (n := h))

def embed (B:Nat) : List Nat→Nat
  | []=>0
  | a::l=>a+B*(embed B l)

def norm : List Nat→Nat
  | []=>0
  | a::l=>a*a+norm l

theorem embed_bound {h t:Nat} {L:List Nat} (H:L∈box h t) :
    embed (2*h) L<(2*h)^t := by
  induction t generalizing L with
  | zero => simp [box] at H; simp [H,embed]
  | succ t ih =>
    obtain ⟨a,ha,M,Hm,rfl⟩:=box_mem_succ.mp H
    have m := ih Hm
    change a+(2*h)*embed (2*h) M<(2*h)^(t+1)
    rw [Nat.pow_succ,Nat.mul_comm ((2*h)^t)]
    have e := Nat.mul_le_mul_left (2*h) (show embed (2*h) M+1≤(2*h)^t by omega)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega

theorem norm_bound {h t:Nat} {L:List Nat} (H:L∈box h t) :
    norm L≤t*(h*h) := by
  induction t generalizing L with
  | zero => simp [box] at H; simp [H,norm]
  | succ t ih =>
    obtain ⟨a,ha,M,Hm,rfl⟩:=box_mem_succ.mp H
    have m := ih Hm
    have e := Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt ha)
    change a*a+norm M≤(t+1)*(h*h)
    rw [Nat.succ_mul]
    omega

inductive Midpoint : List Nat→List Nat→List Nat→Prop where
  | nil : Midpoint [] [] []
  | cons {a b c:Nat} {x y z:List Nat} :
      a+b=2*c → Midpoint x y z → Midpoint (a::x) (b::y) (c::z)

theorem encoded_midpoint {h t:Nat} {L M N:List Nat}
    (hL:L∈box h t) (hM:M∈box h t) (hN:N∈box h t)
    (E:embed (2*h) L+embed (2*h) M=2*embed (2*h) N) : Midpoint L M N := by
  induction t generalizing L M N with
  | zero =>
    simp [box] at hL hM hN
    subst L;subst M;subst N
    exact Midpoint.nil
  | succ t ih =>
    obtain ⟨a,ha,L,hl,rfl⟩:=box_mem_succ.mp hL
    obtain ⟨b,hb,M,hm,rfl⟩:=box_mem_succ.mp hM
    obtain ⟨c,hc,N,hn,rfl⟩:=box_mem_succ.mp hN
    let B:=2*h
    let x:=embed B L
    let y:=embed B M
    let z:=embed B N
    change a+B*x+(b+B*y)=2*(c+B*z) at E
    have eq : a+b+B*(x+y)=2*c+B*(2*z) := by
      calc
        _=a+B*x+(b+B*y) := by rw [Nat.mul_add]; ac_rfl
        _=2*(c+B*z) := E
        _=_ := by rw [Nat.mul_add]; ac_rfl
    have e := congrArg (fun a=>a%B) eq
    simp only [Nat.add_mul_mod_self_left] at e
    have L0:a+b<B := by unfold B; omega
    have R0:2*c<B := by unfold B; omega
    have H:a+b=2*c := by
      rw [Nat.mod_eq_of_lt L0,Nat.mod_eq_of_lt R0] at e
      exact e
    rw [H] at eq
    have E0 := Nat.eq_of_mul_eq_mul_left (show 0<B by unfold B; omega) (Nat.add_left_cancel eq)
    exact Midpoint.cons H (ih hl hm hn E0)

theorem midpoint_self {L M:List Nat} (H:Midpoint L L M) : L=M := by
  induction L generalizing M with
  | nil => cases H; rfl
  | cons a l ih =>
    cases H with
    | cons E T =>
      have h := ih T
      rw [h]
      congr 1
      omega

theorem embed_injective {h t:Nat} {L M:List Nat} (H:L∈box h t) (I:M∈box h t)
    (E:embed (2*h) L=embed (2*h) M) : L=M := by
  exact midpoint_self (encoded_midpoint H H I (by omega))

theorem convex_square_helper (a u:Nat) :
    a*a+(a+2*u)*(a+2*u)=2*((a+u)*(a+u))+2*(u*u) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  have swap:a*(u*a)=u*(a*a) := by ac_rfl
  have eq1:a*(2*u)=2*(a*u) := by ac_rfl
  have eq2:u*a=a*u := Nat.mul_comm ..
  have eq3:u*(2*u)=2*(u*u) := by ac_rfl
  omega

theorem convex_square_le {a b c:Nat} (H:a+b=2*c) :
    2*(c*c)≤a*a+b*b := by
  rcases Nat.le_total a b with ab|ab
  · let u:=c-a
    have e1:c=a+u := by unfold u; omega
    have e2:b=a+2*u := by unfold u; omega
    rw [e1,e2,convex_square_helper]
    omega
  · let u:=c-b
    have e1:c=b+u := by unfold u; omega
    have e2:a=b+2*u := by unfold u; omega
    rw [Nat.add_comm (a*a),e1,e2,convex_square_helper]
    omega

theorem convex_square_equal {a b c:Nat} (H:a+b=2*c) (E:a*a+b*b=2*(c*c)) :
    a=b ∧ b=c := by
  rcases Nat.le_total a b with ab|ab
  · let u:=c-a
    have e1:c=a+u := by unfold u; omega
    have e2:b=a+2*u := by unfold u; omega
    rw [e1,e2,convex_square_helper] at E
    have h:u=0 := by
      by_cases h:u=0
      · exact h
      · have U:=Nat.mul_pos (show 0<u by omega) (show 0<u by omega)
        omega
    omega
  · let u:=c-b
    have e1:c=b+u := by unfold u; omega
    have e2:a=b+2*u := by unfold u; omega
    rw [Nat.add_comm (a*a),e1,e2,convex_square_helper] at E
    have h:u=0 := by
      by_cases h:u=0
      · exact h
      · have U:=Nat.mul_pos (show 0<u by omega) (show 0<u by omega)
        omega
    omega

theorem norm_midpoint_le {x y z:List Nat} (H:Midpoint x y z) :
    2*norm z≤norm x+norm y := by
  induction H with
  | nil => decide
  | cons E T ih =>
    have p:=convex_square_le E
    simp only [norm,Nat.mul_add]
    omega

theorem norm_midpoint_equal {x y z:List Nat} (H:Midpoint x y z)
    (E:norm x+norm y=2*norm z) : x=y ∧ y=z := by
  induction H with
  | nil => simp
  | @cons a b c x y z Q T ih =>
    simp only [norm,Nat.mul_add] at E
    have A:=convex_square_le Q
    have B:=norm_midpoint_le T
    obtain ⟨A0,A1⟩:=convex_square_equal Q (by omega)
    obtain ⟨B0,B1⟩:=ih (by omega)
    exact ⟨by rw [A0,B0],by rw [A1,B1]⟩

def normLayer (h t r:Nat) := (box h t).filter fun x=>decide (norm x=r)

theorem largest_index (F:Nat→Nat) (k:Nat) : ∃ r≤k, ∀ s≤k,F s≤F r := by
  induction k with
  | zero =>
    refine ⟨0,by omega,?_⟩
    intro s h
    have e:s=0:=by omega
    simp [e]
  | succ k ih =>
    obtain ⟨r,R,H⟩:=ih
    rcases Nat.le_total (F r) (F (k+1)) with le|le
    · refine ⟨k+1,by omega,?_⟩
      intro s S
      by_cases E:s=k+1
      · simp [E]
      · exact Nat.le_trans (H s (by omega)) le
    · refine ⟨r,by omega,?_⟩
      intro s S
      by_cases E:s=k+1
      · rwa [E]
      · exact H s (by omega)

theorem largest_layer (h t:Nat) :
    ∃ r, h^t≤(t*(h*h)+1)*(normLayer h t r).length := by
  obtain ⟨r,R,H⟩:=largest_index (fun r=>(normLayer h t r).length) (t*(h*h))
  let B:=t*(h*h)+1
  let V:=(List.range B).flatMap (normLayer h t)
  have L : ∀ x∈box h t,x∈V := by
    intro x hx
    have R:norm x<B := by have G:=norm_bound hx; unfold B; omega
    apply List.mem_flatMap.mpr
    exact ⟨norm x,List.mem_range.mpr R,List.mem_filter.mpr ⟨hx,decide_eq_true rfl⟩⟩
  have m1:=length_le_mem (box h t) V (box_nodup h t) L
  have m2:=flatmap_uniform_bound (xs:=List.range B) (F:=normLayer h t)
    (k:=(normLayer h t r).length) (by
      intro s hs
      have hs':s<B := List.mem_range.mp hs
      exact H s (by unfold B at hs'; omega))
  rw [List.length_range] at m2
  rw [box_length] at m1
  exact ⟨r,Nat.le_trans m1 m2⟩

theorem exists_sphere_set (h t:Nat) (POS:0<h) :
    ∃ X:APSet, X.cap=(2*h)^t ∧ h^t≤(t*(h*h)+1)*X.digits.length := by
  obtain ⟨r,H⟩:=largest_layer h t
  let V:=normLayer h t r
  let D:=V.map (embed (2*h))
  have L : ∀ x∈V,x∈box h t ∧ norm x=r := by
    intro x hx
    have ⟨h1,h2⟩ := List.mem_filter.mp hx
    exact ⟨h1,of_decide_eq_true h2⟩
  have Pos : 0<D.length := by
    simp only [D,List.length_map]
    by_cases Z:0<V.length
    · exact Z
    · have V0 : (normLayer h t r).length=0 := by change ¬0<(normLayer h t r).length at Z; omega
      have EP:0<h^t := Nat.pow_pos POS
      rw [V0,Nat.mul_zero] at H
      omega
  have nd : V.Nodup := (box_nodup h t).filter _
  have ND : D.Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun a b hne G=>hne (embed_injective (L _ a).1 (L _ b).1 G)))
  have Bound : ∀ x∈D,x<(2*h)^t := by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact embed_bound (L _ hy).1
  have AP : ∀ a∈D,∀ b∈D,∀ c∈D,a+b=2*c→a=b ∧ b=c := by
    intro a ha b hb c hc E
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hb
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hc
    obtain ⟨lx,nx⟩:=L _ hx
    obtain ⟨ly,ny⟩:=L _ hy
    obtain ⟨lz,nz⟩:=L _ hz
    have P:=encoded_midpoint lx ly lz E
    obtain ⟨he,hf⟩:=norm_midpoint_equal P (by omega)
    exact ⟨congrArg _ he,congrArg _ hf⟩
  refine ⟨⟨(2*h)^t,D,Pos,Bound,ND,AP⟩,rfl,?_⟩
  simpa only [D,V,List.length_map] using H

end Hypertree.Portal.APSupply
