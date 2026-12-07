module

public import Main

@[expose] public section

namespace Hypertree.GraphCount

theorem tally_square_cauchy (L:List Nat) (f:Nat→Nat) :
    (tally L f)*(tally L f) ≤ L.length*tally L (fun x=>f x*f x) := by
  induction L with
  | nil => simp [tally]
  | cons a l ih =>
    let y:=f a
    let T:=tally l f
    let U:=tally l (fun x=>f x*f x)
    let k:=l.length
    change (y+T)*(y+T)≤(k+1)*(y*y+U)
    have h : tally l (fun x=>2*(y*f x))≤tally l (fun x=>y*y+f x*f x) :=
      tally_mono l _ _ (fun x _=>square_cross y (f x))
    rw [tally_mul,tally_mul,tally_add,tally_const] at h
    change 2*(y*T) ≤ k*(y*y)+U at h
    change T*T ≤ k*U at ih
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    have hcomm:=Nat.mul_comm T y
    omega

def slack (L:List Nat) (g:Nat→Nat→Bool) (s:Nat→Nat) (d Q a b:Nat) : Nat :=
  if gHigh L g d a b then s a*degree L g b+s b*degree L g a-2*Q else 0

def sharpPair (L:List Nat) (g:Nat→Nat→Bool) (s:Nat→Nat) (a b:Nat) : Nat :=
  if a=b then 0 else codeg L g a b*(s a*s b)

theorem sum_square_common (L:List Nat) (g:Nat→Nat→Bool) (s:Nat→Nat)
    (symm:∀ a b,g a b=g b a) :
    tally L (fun a=>tally L (fun b=>codeg L g a b*(s a*s b))) =
      tally L (fun x=>tally (L.filter (g x)) s * tally (L.filter (g x)) s) := by
  have hrep (a b:Nat) :
      codeg L g a b*(s a*s b)=tally L (fun x=>if g a x && g b x then s a*s b else 0) := by
    rw [tally_select,tally_const]
    rfl
  rw [tally_ext L _ _ (fun a _=>tally_ext L _ _ (fun b _=>hrep a b))]
  rw [tally_ext L _ _ (fun a _=>tally_swap L L (fun b x=>if g a x && g b x then s a*s b else 0)),
    tally_swap]
  apply tally_ext
  intro x _
  have he (a:Nat) :
      tally L (fun b=>if g a x && g b x then s a*s b else 0)=
        if g x a then s a*tally (L.filter (g x)) s else 0 := by
    rw [symm a x]
    cases ha:g x a
    · simp [ha,tally_const]
    · simp only [ha,Bool.true_and,ite_true]
      have h := tally_ext L
        (fun b=>if g b x then s a*s b else 0)
        (fun b=>if g x b then s a*s b else 0) (fun b _=>by change (if g b x then s a*s b else 0)=(if g x b then s a*s b else 0); rw [symm b x])
      rw [h,tally_select,tally_mul]
  rw [tally_ext L _ _ (fun a _=>he a),tally_select]
  let C:=tally (L.filter (g x)) s
  have hh : tally (L.filter (g x)) (fun a=>s a*C)=C*tally (L.filter (g x)) s := by
    rw [tally_ext _ _ _ (fun a _=>Nat.mul_comm _ _),tally_mul]
  exact hh

theorem square_to_degrees (L:List Nat) (g:Nat→Nat→Bool) (s:Nat→Nat) :
    tally L (fun x=>tally (L.filter (g x)) s * tally (L.filter (g x)) s) ≤
      tally L (fun x=>tally L (fun a=>if g x a then degree L g x*(s a*s a) else 0)) := by
  apply tally_mono
  intro x _
  rw [tally_select,tally_mul]
  exact tally_square_cauchy (L.filter (g x)) s

theorem energy_pair_identity {a b A B Q:Nat} (ha:0<a) (hb:0<b)
    (hA:A*a=Q) (hB:B*b=Q) :
    a*(B*B)+b*(A*A)=Q*(A+B)+(A+B)*(A*b+B*a-2*Q) := by
  have hp:=reciprocal_Nat ha hb hA hB
  let r:=A*b+B*a-2*Q
  have hr : A*b+B*a=2*Q+r := by omega
  have hs : (A+B)*(A*b+B*a)=Q*(A+B)+(a*(B*B)+b*(A*A)) := by
    have h1 : A*(B*a)=Q*B := by rw [Nat.mul_left_comm A B a,hA,Nat.mul_comm]
    have h2 : B*(A*b)=Q*A := by rw [Nat.mul_left_comm B A b,hB,Nat.mul_comm]
    have h3 : A*(A*b)=b*(A*A) := by rw [Nat.mul_comm A b,Nat.mul_left_comm A b A]
    have h4 : B*(B*a)=a*(B*B) := by rw [Nat.mul_comm B a,Nat.mul_left_comm B a B]
    simp only [Nat.mul_add,Nat.add_mul,h1,h2,h3,h4]
    omega
  rw [hr,Nat.mul_add,Nat.mul_left_comm (A+B) 2,Nat.mul_comm (A+B) Q] at hs
  change _=Q*(A+B)+(A+B)*r
  omega

theorem degree_square_budget (L:List Nat) (g:Nat→Nat→Bool) (s:Nat→Nat) (d Q:Nat)
    (symm:∀ a b,g a b=g b a) (hd:0<d)
    (hs:∀ a∈L,high L g d a=true→s a*degree L g a=Q)
    (hz:∀ a∈L,high L g d a=false→s a=0) :
    d*tally L (fun x=>tally L (fun a=>if g x a then degree L g x*(s a*s a) else 0)) ≤
      d*((Q*Q)*L.length)+Q*tally L (fun a=>tally L (slack L g s d Q a)) := by
  let D:=degree L g
  let R := fun a b=>if g a b then D a*(s b*s b) else 0
  let B := fun a b=>if g a b then s a else 0
  let Γ := slack L g s d Q
  let t2 := fun (f:Nat→Nat→Nat)=>tally L (fun a=>tally L (f a))
  have hp (a:Nat) (ha:a∈L) : d*s a≤Q := by
    cases h:high L g d a
    · simp [hz a ha h]
    · have hh : d≤D a:=of_decide_eq_true h
      have hq:=Nat.mul_le_mul_left (s a) hh
      rw [show s a*D a=Q from hs a ha h,Nat.mul_comm (s a) d] at hq
      exact hq
  have hpoint (a b:Nat) (ha:a∈L) (hb:b∈L) :
      d*(R a b+R b a)≤d*Q*(B a b+B b a)+2*(Q*Γ a b) := by
    by_cases hg:g a b=true
    · have hgb := (symm a b).symm.trans hg
      cases h1:high L g d a <;> cases h2:high L g d b
      · simp [R,B,Γ,slack,gHigh,hg,hgb,h1,h2,hz a ha h1,hz b hb h2]
      · have hdeg : D a≤D b := by
          have hd1 : ¬d≤D a := of_decide_eq_false h1
          have hd2 : d≤D b := of_decide_eq_true h2
          omega
        simp only [R,B,Γ,slack,gHigh,hg,hgb,h1,h2,hz a ha h1,ite_true,ite_false,
          Bool.true_and,Bool.false_and,Bool.false_eq_true,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
        rw [Nat.mul_assoc d Q]
        apply Nat.mul_le_mul_left
        have hEq : D b*(s b*s b)=Q*s b := by
          rw [←Nat.mul_assoc,Nat.mul_comm (D b) (s b),show s b*D b=Q from hs b hb h2]
        exact Nat.le_trans (Nat.mul_le_mul_right (s b*s b) hdeg) (Nat.le_of_eq hEq)
      · have hdeg : D b≤D a := by
          have hd1 : d≤D a := of_decide_eq_true h1
          have hd2 : ¬d≤D b := of_decide_eq_false h2
          omega
        simp only [R,B,Γ,slack,gHigh,hg,hgb,h1,h2,hz b hb h2,ite_true,ite_false,
          Bool.true_and,Bool.and_false,Bool.false_eq_true,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
        rw [Nat.mul_assoc d Q]
        apply Nat.mul_le_mul_left
        have hEq : D a*(s a*s a)=Q*s a := by
          rw [←Nat.mul_assoc,Nat.mul_comm (D a) (s a),show s a*D a=Q from hs a ha h1]
        exact Nat.le_trans (Nat.mul_le_mul_right (s a*s a) hdeg) (Nat.le_of_eq hEq)
      · have hEa : 0<D a := Nat.lt_of_lt_of_le hd (of_decide_eq_true h1)
        have hEb : 0<D b := Nat.lt_of_lt_of_le hd (of_decide_eq_true h2)
        have hE := energy_pair_identity hEa hEb (hs a ha h1) (hs b hb h2)
        have heq : R a b+R b a= Q*(B a b+B b a)+(B a b+B b a)*Γ a b := by
          simpa [R,B,Γ,slack,gHigh,hg,hgb,h1,h2,D] using hE
        rw [heq,Nat.mul_add,←Nat.mul_assoc d Q]
        apply Nat.add_le_add_left
        rw [←Nat.mul_assoc d, ←Nat.mul_assoc 2 Q]
        apply Nat.mul_le_mul_right
        simp only [B,hg,hgb,ite_true,Nat.mul_add, Nat.mul_assoc]
        have h1' := hp a ha
        have h2' := hp b hb
        omega
    · have hga:g a b=false := by cases hh:g a b <;> simp_all
      have hgb := (symm a b).symm.trans hga
      simp [R,B,Γ,slack,gHigh,hga,hgb]
  have hadd (f k:Nat→Nat→Nat) : t2 (fun a b=>f a b+k a b)=t2 f+t2 k := by
    dsimp [t2]
    rw [tally_ext L _ _ (fun a _=>tally_add L (f a) (k a)),tally_add]
  have hmul (q:Nat) (f:Nat→Nat→Nat) : t2 (fun a b=>q*f a b)=q*t2 f := by
    dsimp [t2]
    rw [tally_ext L _ _ (fun a _=>tally_mul L q (f a)),tally_mul]
  have hflip (f:Nat→Nat→Nat) : t2 (fun a b=>f b a)=t2 f := (tally_swap L L f).symm
  have hsum : t2 (fun a b=>d*(R a b+R b a)) ≤
      t2 (fun a b=>d*Q*(B a b+B b a)+2*(Q*Γ a b)) :=
    tally_mono L _ _ (fun a ha=>tally_mono L _ _ (fun b hb=>hpoint a b ha hb))
  rw [hmul,hadd,hflip,hadd,hmul,hadd,hflip,hmul,hmul] at hsum
  have hB : t2 B≤Q*L.length := by
    have hm : t2 B=tally L (fun a=>s a*D a) := by
      apply tally_ext
      intro a _
      unfold B
      rw [tally_select,tally_const,Nat.mul_comm]
      rfl
    rw [hm,Nat.mul_comm]
    apply tally_bound
    intro a ha
    cases h:high L g d a
    · simp [hz a ha h]
    · simp [D,hs a ha h]
  have hB' := Nat.mul_le_mul_left (d*Q) hB
  simp only [Nat.mul_assoc] at hB' ⊢
  change d*t2 R≤d*(Q*(Q*L.length))+Q*t2 Γ
  have eq (k v:Nat) : k*(v+v)=2*(k*v) := by simp [Nat.mul_add,Nat.two_mul]
  rw [hflip B,eq,Nat.mul_assoc d Q,eq Q,Nat.mul_left_comm d 2] at hsum
  change 2*(d*t2 R)≤2*(d*(Q*t2 B))+2*(Q*t2 Γ) at hsum
  omega

theorem sharp_energy_bound (L:List Nat) (g:Nat→Nat→Bool) (s:Nat→Nat) (d Q:Nat)
    (symm:∀ a b,g a b=g b a) (hd:0<d)
    (hs:∀ a∈L,high L g d a=true→s a*degree L g a=Q)
    (hz:∀ a∈L,high L g d a=false→s a=0) :
    d*tally L (fun a=>tally L (sharpPair L g s a)) ≤
      d*((Q*Q)*L.length)+Q*tally L (fun a=>tally L (slack L g s d Q a)) := by
  have h1 : tally L (fun a=>tally L (sharpPair L g s a)) ≤
      tally L (fun a=>tally L (fun b=>codeg L g a b*(s a*s b))) := by
    apply tally_mono
    intro a _
    apply tally_mono
    intro b _
    by_cases h:a=b <;> simp [h,sharpPair]
  rw [sum_square_common L g s symm] at h1
  have h2:=square_to_degrees L g s
  exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.le_trans h1 h2))
    (degree_square_budget L g s d Q symm hd hs hz)

theorem high_loss_less (L : List Nat) (g : Nat→Nat→Bool) (d:Nat)
    (symm : ∀ a b, g a b=g b a) :
    tally L (degree L g) ≤ tally L (degree L (gHigh L g d)) + 2*(L.length*(d-1)) := by
  let bad := fun a b => if g a b && !(high L g d a) then 1 else 0
  let good := fun a b => if gHigh L g d a b then 1 else 0
  let all := fun a b => if g a b then 1 else 0
  have hpoint : ∀ a b, all a b ≤ good a b+bad a b+bad b a := by
    intro a b
    unfold all good bad gHigh
    rw [←symm a b]
    cases g a b <;> cases high L g d a <;> cases high L g d b <;> decide
  have hsum : tally L (fun a=>tally L (all a)) ≤
      tally L (fun a=>tally L (fun b=>good a b+bad a b+bad b a)) := by
    apply tally_mono
    intro a _
    exact tally_mono L _ _ (fun b _ => hpoint a b)
  have heq : tally L (fun a=>tally L (fun b=>good a b+bad a b+bad b a)) =
      tally L (fun a=>tally L (good a))+tally L (fun a=>tally L (bad a))+
      tally L (fun a=>tally L (fun b=>bad b a)) := by
    rw [←tally_add,←tally_add]
    apply tally_ext
    intro a _
    rw [tally_add,tally_add]
  have hh : tally L (fun a=>tally L (bad a)) ≤ L.length*(d-1) := by
    apply tally_bound
    intro a _
    by_cases ha:high L g d a=true
    · have hf : tally L (bad a)=tally L (fun _=>0) :=
        tally_ext L _ _ (by intro x _; simp [bad,ha])
      rw [hf,tally_const,Nat.mul_zero]
      omega
    · have hb:high L g d a=false := by cases hh : high L g d a <;> simp_all
      have hf : tally L (bad a)=degree L g a := by
        rw [degree_tally]
        apply tally_ext
        intro x _
        simp [bad,hb]
      rw [hf]
      unfold high at ha
      simp at ha
      omega
  have h1 : tally L (fun a=>tally L (all a))=tally L (degree L g) :=
    tally_ext L _ _ (fun a _ => (degree_tally L g a).symm)
  have h2 : tally L (fun a=>tally L (good a))=tally L (degree L (gHigh L g d)) :=
    tally_ext L _ _ (fun a _ => (degree_tally L (gHigh L g d) a).symm)
  rw [heq,←tally_swap L L bad,h1,h2] at hsum
  omega

theorem wedges_graph_lower_plus (L : List Nat) (g : Nat→Nat→Bool) (s : Nat→Nat) (d Q : Nat)
    (symm : ∀ a b, g a b=g b a) (nd : L.Nodup) (hd:0<d)
    (hs : ∀ v∈L, high L g d v=true → s v*degree L g v=Q)
    (hz : ∀ v∈L, high L g d v=false → s v=0) :
    2*(Q*tally L (degree L g))+tally L (fun a=>tally L (slack L g s d Q a)) ≤
      2*tally L (fun a=>tally L (natWeight L g s a)) +
      2*(Q*L.length)+4*(Q*(L.length*(d-1))) := by
  let D:=degree L g
  let F:=fun a b => if g a b then s a*D b else 0
  let X:=tally L (fun a=>tally L (F a))
  let W:=tally L (fun a=>tally L (natWeight L g s a))
  let Y:=tally L (degree L (gHigh L g d))
  have hrow : W+tally L (fun a=>s a*D a)=X := by
    rw [←tally_add]
    apply tally_ext
    intro a ha
    have hrow := tally_weight_row L g s symm nd a ha
    have he : s a*tally (L.filter (g a)) D=tally L (F a) := by
      unfold F
      rw [tally_select,tally_mul]
    exact hrow.trans he
  have hdiag : tally L (fun a=>s a*D a) ≤ L.length*Q := by
    apply tally_bound
    intro a ha
    cases hh:high L g d a
    · simp [hz a ha hh]
    · simp [D,hs a ha hh]
  let Γ := tally L (fun a=>tally L (slack L g s d Q a))
  have hp : ∀ a∈L, ∀ b∈L,
      2*(if gHigh L g d a b then Q else 0)+slack L g s d Q a b≤F a b+F b a := by
    intro a ha b hb
    cases h:gHigh L g d a b
    · simp [h,slack]
    · have ⟨⟨hab,h1⟩,h2⟩ := Bool.and_eq_true_iff.mp h |>.imp Bool.and_eq_true_iff.mp id
      have hba : g b a=true := (symm a b).symm.trans hab
      have hd1 : 0<D a := Nat.lt_of_lt_of_le hd (of_decide_eq_true h1)
      have hd2 : 0<D b := Nat.lt_of_lt_of_le hd (of_decide_eq_true h2)
      simp only [h,ite_true,F,hab,hba,slack]
      have hp := reciprocal_Nat hd1 hd2 (hs a ha h1) (hs b hb h2)
      change 2*Q+(s a*D b+s b*D a-2*Q)≤s a*D b+s b*D a
      omega
  have hx : 2*(Q*Y)+Γ≤2*X := by
    have hx1 : tally L (fun a=>tally L (fun b=>2*(if gHigh L g d a b then Q else 0)+slack L g s d Q a b)) ≤
        tally L (fun a=>tally L (fun b=>F a b+F b a)) :=
      tally_mono L _ _ (fun a ha=>tally_mono L _ _ (fun b hb=>hp a ha b hb))
    have hleft_base : tally L (fun a=>tally L (fun b=>2*(if gHigh L g d a b then Q else 0)))=2*(Q*Y) := by
      have hh : ∀ a, tally L (fun b=>2*(if gHigh L g d a b then Q else 0)) =
          2*(Q*degree L (gHigh L g d) a) := by
        intro a
        rw [tally_mul,tally_select,tally_const,Nat.mul_comm _ Q]
        rfl
      rw [tally_ext L _ _ (fun a _=>hh a),tally_mul,tally_mul]
    have hl : tally L (fun a=>tally L (fun b=>2*(if gHigh L g d a b then Q else 0)+slack L g s d Q a b))=2*(Q*Y)+Γ := by
      rw [tally_ext L _ _ (fun a _=>tally_add L _ _),tally_add,hleft_base]
    have hr : tally L (fun a=>tally L (fun b=>F a b+F b a))=2*X := by
      rw [tally_ext L _ _ (fun a _=>tally_add L (F a) (fun b=>F b a)),
        tally_add,←tally_swap L L F]
      change X+X=2*X
      omega
    rwa [hl,hr] at hx1
  have loss := Nat.mul_le_mul_left Q (high_loss_less L g d symm)
  change Q*tally L (degree L g) ≤ Q*(Y+2*(L.length*(d-1))) at loss
  rw [Nat.mul_add,Nat.mul_left_comm Q 2] at loss
  have hcomm:=Nat.mul_comm L.length Q
  change 2*(Q*tally L (degree L g))+Γ≤2*W+2*(Q*L.length)+4*(Q*(L.length*(d-1)))
  omega

end Hypertree.GraphCount
