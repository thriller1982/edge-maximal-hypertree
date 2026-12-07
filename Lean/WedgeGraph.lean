module

public import ShadowCount

@[expose] public section

namespace Hypertree.GraphCount

theorem tally_mono (L : List Nat) (f g : Nat→Nat) (h : ∀ a∈L, f a≤g a) :
    tally L f≤tally L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ha:=h a (List.mem_cons_self)
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    change f a+tally l f ≤ g a+tally l g
    omega

theorem tally_mul (L : List Nat) (q : Nat) (f : Nat→Nat) :
    tally L (fun x=>q*f x)=q*tally L f := by
  induction L with
  | nil => simp [tally]
  | cons a l ih =>
    change q*f a+tally l (fun x => q*f x)=q*(f a+tally l f)
    rw [ih,Nat.mul_add]

theorem tally_select (L : List Nat) (g : Nat→Bool) (f : Nat→Nat) :
    tally L (fun x=>if g x then f x else 0)=tally (L.filter g) f := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h:g a <;> simp [tally,List.filter_cons,h] at * <;> omega

theorem tally_swap (L K : List Nat) (f : Nat→Nat→Nat) :
    tally L (fun x=>tally K (f x))=tally K (fun y=>tally L (fun x=>f x y)) := by
  induction L with
  | nil =>
    change 0=tally K (fun _=>0)
    rw [tally_const,Nat.mul_zero]
  | cons a l ih =>
    change tally K (f a)+tally l (fun x=>tally K (f x))=
      tally K (fun y=>f a y+tally l (fun x=>f x y))
    rw [tally_add,ih]

theorem reciprocal_Nat {a b A B Q : Nat} (ha:0<a) (hb:0<b)
    (hA:A*a=Q) (hB:B*b=Q) : 2*Q≤A*b+B*a := by
  have positive {u v U V : Nat} (hu:0<u) (h: u≤v)
      (hU:U*u=Q) (hV:V*v=Q) : 2*Q≤U*v+V*u := by
    have hle : V≤U := by
      by_cases hh:V≤U
      · exact hh
      · have hs : U*u<V*u := Nat.mul_lt_mul_of_pos_right (by omega) hu
        have ht := Nat.mul_le_mul_left V h
        omega
    let r:=U-V
    let s:=v-u
    have hUr : U=V+r := by omega
    have hvs : v=u+s := by omega
    rw [hUr] at hU ⊢
    rw [hvs] at hV ⊢
    simp only [Nat.add_mul,Nat.mul_add] at *
    omega
  by_cases h:a≤b
  · exact positive ha h hA hB
  · have he := positive hb (show b≤a by omega) hB hA
    omega

theorem common_multiple (L : List Nat) (f : Nat→Nat) :
    ∃ Q, Q>0 ∧ ∀ v∈L, 0<f v → ∃ q, q*f v=Q := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons a l ih =>
    obtain ⟨Q,hQ,h⟩ := ih
    let d:=max 1 (f a)
    have hd:0<d := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)
    refine ⟨Q*d,Nat.mul_pos hQ hd,?_⟩
    intro v hv hf
    obtain rfl | hl := List.mem_cons.mp hv
    · exact ⟨Q,congrArg (Nat.mul Q) (Nat.max_eq_right hf).symm⟩
    · obtain ⟨q,hq⟩ := h v hl hf
      refine ⟨q*d,?_⟩
      rw [Nat.mul_right_comm,hq]

def codeg (L : List Nat) (g : Nat→Nat→Bool) (a b : Nat) : Nat :=
  (L.filter (fun x=>g a x && g b x)).length

theorem degree_tally (L : List Nat) (g : Nat→Nat→Bool) (v : Nat) :
    degree L g v = tally L (fun w=>if g v w then 1 else 0) := by
  rw [tally_select,tally_const,Nat.mul_one]
  rfl

theorem codeg_tally (L : List Nat) (g : Nat→Nat→Bool) (a b : Nat) :
    codeg L g a b = tally L (fun w=>if g a w && g b w then 1 else 0) := by
  rw [tally_select,tally_const,Nat.mul_one]
  rfl

theorem sum_codeg_with_diagonal (L : List Nat) (g : Nat→Nat→Bool)
    (symm : ∀ a b, g a b=g b a) (v : Nat) :
    tally L (codeg L g v) = tally (L.filter (g v)) (degree L g) := by
  have hh : tally L (codeg L g v)=tally L (fun u=>tally L (fun w=>if g v w && g u w then 1 else 0)) :=
    tally_ext L _ _ (fun u _=>codeg_tally L g v u)
  rw [hh,tally_swap,←tally_select]
  apply tally_ext
  intro w hw
  cases h:g v w
  · simp [h,tally_const]
  · simp only [h,Bool.true_and,ite_true]
    rw [degree_tally]
    apply tally_ext
    intro a _
    rw [symm a w]

theorem codeg_diag (L : List Nat) (g : Nat→Nat→Bool) (v : Nat) :
    codeg L g v v=degree L g v := by
  simp [codeg,degree]

def high (L : List Nat) (g : Nat→Nat→Bool) (d v : Nat) : Bool :=
  d ≤ degree L g v

def gHigh (L : List Nat) (g : Nat→Nat→Bool) (d a b : Nat) : Bool :=
  g a b && high L g d a && high L g d b

def natWeight (L : List Nat) (g : Nat→Nat→Bool) (s : Nat→Nat) (v u : Nat) : Nat :=
  if v=u then 0 else s v*codeg L g v u

theorem tally_weight_row (L : List Nat) (g : Nat→Nat→Bool) (s : Nat→Nat)
    (symm : ∀ a b, g a b=g b a) (nd : L.Nodup) (v:Nat) (hv:v∈L) :
    tally L (natWeight L g s v)+s v * degree L g v =
      s v * tally (L.filter (g v)) (degree L g) := by
  have hh : tally L (fun u=>s v * codeg L g v u)=
      tally L (fun u=>if v==u then s v * degree L g v else 0) +
        tally L (natWeight L g s v) := by
    rw [←tally_add]
    apply tally_ext
    intro u _
    by_cases he:v=u
    · subst u
      simp [natWeight,codeg_diag]
    · simp [natWeight,he]
  rw [tally_select,filter_eq_singleton L v nd hv] at hh
  change _ = s v * degree L g v + tally L (natWeight L g s v) at hh
  rw [tally_mul,sum_codeg_with_diagonal L g symm] at hh
  omega

theorem high_loss (L : List Nat) (g : Nat→Nat→Bool) (d:Nat)
    (symm : ∀ a b, g a b=g b a) :
    tally L (degree L g) ≤ tally L (degree L (gHigh L g d)) + 2*(L.length*d) := by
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
  have hh : tally L (fun a=>tally L (bad a)) ≤ L.length*d := by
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

theorem wedges_graph_lower (L : List Nat) (g : Nat→Nat→Bool) (s : Nat→Nat) (d Q : Nat)
    (symm : ∀ a b, g a b=g b a) (nd : L.Nodup) (hd:0<d)
    (hs : ∀ v∈L, high L g d v=true → s v*degree L g v=Q)
    (hz : ∀ v∈L, high L g d v=false → s v=0) :
    Q*tally L (degree L g) ≤ tally L (fun a=>tally L (natWeight L g s a)) +
      Q*L.length+2*(Q*(L.length*d)) := by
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
  have hp : ∀ a∈L, ∀ b∈L, 2*(if gHigh L g d a b then Q else 0)≤F a b+F b a := by
    intro a ha b hb
    cases h:gHigh L g d a b
    · simp [h]
    · have ⟨⟨hab,h1⟩,h2⟩ := Bool.and_eq_true_iff.mp h |>.imp Bool.and_eq_true_iff.mp id
      have hba : g b a=true := (symm a b).symm.trans hab
      have hd1 : 0<D a := Nat.lt_of_lt_of_le hd (of_decide_eq_true h1)
      have hd2 : 0<D b := Nat.lt_of_lt_of_le hd (of_decide_eq_true h2)
      simp only [h,ite_true,F,hab,hba]
      exact reciprocal_Nat hd1 hd2 (hs a ha h1) (hs b hb h2)
  have hx : 2*(Q*Y)≤2*X := by
    have hx1 : tally L (fun a=>tally L (fun b=>2*(if gHigh L g d a b then Q else 0))) ≤
        tally L (fun a=>tally L (fun b=>F a b+F b a)) :=
      tally_mono L _ _ (fun a ha=>tally_mono L _ _ (fun b hb=>hp a ha b hb))
    have hl : tally L (fun a=>tally L (fun b=>2*(if gHigh L g d a b then Q else 0)))=2*(Q*Y) := by
      have hh : ∀ a, tally L (fun b=>2*(if gHigh L g d a b then Q else 0)) =
          2*(Q*degree L (gHigh L g d) a) := by
        intro a
        rw [tally_mul,tally_select,tally_const,Nat.mul_comm _ Q]
        rfl
      rw [tally_ext L _ _ (fun a _=>hh a),tally_mul,tally_mul]
    have hr : tally L (fun a=>tally L (fun b=>F a b+F b a))=2*X := by
      rw [tally_ext L _ _ (fun a _=>tally_add L (F a) (fun b=>F b a)),
        tally_add,←tally_swap L L F]
      change X+X=2*X
      omega
    rwa [hl,hr] at hx1
  have loss := Nat.mul_le_mul_left Q (high_loss L g d symm)
  change Q*tally L (degree L g) ≤ Q*(Y+2*(L.length*d)) at loss
  rw [Nat.mul_add,Nat.mul_left_comm Q 2] at loss
  have hcomm:=Nat.mul_comm L.length Q
  change Q*tally L (degree L g) ≤ W+Q*L.length+2*(Q*(L.length*d))
  omega

end Hypertree.GraphCount
