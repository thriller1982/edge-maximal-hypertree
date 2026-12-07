module

public import PairSets
public import WeightedBudget

@[expose] public section

namespace Hypertree
open GraphCount
abbrev Key := Nat×Nat

def psum (P:List Key) (f:Key→Nat) : Nat := (P.map f).sum

theorem psum_ext {P:List Key} (f g:Key→Nat) (h:∀ p∈P, f p=g p) :
    psum P f=psum P g := by
  unfold psum
  exact congrArg List.sum (List.map_congr_left h)

theorem psum_mono {P:List Key} (f g:Key→Nat) (h:∀ p∈P, f p≤g p) :
    psum P f≤psum P g := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    have h1:=h p (List.mem_cons_self)
    have h2:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    change f p+psum l f≤g p+psum l g
    omega

theorem psum_add (P:List Key) (f g:Key→Nat) :
    psum P (fun x=>f x+g x)=psum P f+psum P g := by
  induction P with
  | nil => rfl
  | cons a l ih =>
    change f a+g a+psum l (fun x=>f x+g x)=f a+psum l f+(g a+psum l g)
    rw [ih]
    omega

theorem psum_mul (P:List Key) (y:Nat) (f:Key→Nat) :
    psum P (fun x=>y*f x)=y*psum P f := by
  induction P with
  | nil => simp [psum]
  | cons a l ih =>
    change y*f a+psum l (fun x=>y*f x)=y*(f a+psum l f)
    rw [ih,Nat.mul_add]

theorem psum_const (P:List Key) (k:Nat) : psum P (fun _=>k)= k*P.length := by
  induction P with
  | nil => simp [psum]
  | cons a l ih =>
    change k+psum l (fun _=>k)=k*(l.length+1)
    rw [ih,Nat.mul_add,Nat.mul_one,Nat.add_comm]

theorem psum_select (P:List Key) (g:Key→Bool) (f:Key→Nat) :
    psum P (fun x=>if g x then f x else 0)=psum (P.filter g) f := by
  induction P with
  | nil => rfl
  | cons a l ih =>
    cases h:g a <;> simp [psum,List.filter_cons,h] at * <;> omega

theorem sum_append_nat (a b:List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons u t ih => simp [ih,Nat.add_assoc]

theorem psum_domain (L : List Nat) (f:Key→Nat) :
    psum (pairDomain L) f=tally L (fun a=>tally L (fun b=>f (a,b))) := by
  unfold pairDomain
  generalize L=K
  have hf (P:List Nat) :
      psum (P.flatMap (fun a=>K.map (fun b=>(a,b)))) f=tally P (fun a=>tally K (fun b=>f (a,b))) := by
    induction P with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons,psum,List.map_append,sum_append_nat,List.map_map,Function.comp_def] at *
      change _ + _ = tally K (fun b=>f (a,b))+tally l _
      rw [ih]
      rfl
  exact hf K

theorem codeg_le_degree (L : List Nat) (g:Nat→Nat→Bool) (a b:Nat) :
    codeg L g a b≤degree L g a := by
  rw [codeg_tally,degree_tally]
  apply tally_mono
  intro x _
  cases g a x <;> cases g b x <;> decide

noncomputable def pairVal (H:List Triple) (L:List Nat) (s:Nat→Nat) (Q:Nat) (p:Key) : Nat :=
  (if nonisoBool H p.1 p.2 then 3*Q else 0) + Q + natWeight L (fullCompl H) s p.1 p.2

noncomputable def account (H C:List Triple) (L:List Nat) (s:Nat→Nat) (Q:Nat) : Nat :=
  psum (pairSupport L C) (pairVal H L s Q)

theorem nonsingle_of_noniso {H:List Triple} {z:Triple} {a b:Nat}
    (hs:Shadow (comp H z) a b) (hn:NonIsoShadow H a b) :
    2≤(comp H z).length := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨c,f,hc,hadj⟩ := hn
  have r := mem_comp.mp hk.2
  have r' := reach_trans r (shared_reach ⟨hk.1,reach_end r⟩ hc)
  have r'' := reach_trans r' (adj_reach hadj)
  exact length_le_mem [canonical a b c,f] _ (by simp [hadj.1]) (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl | rfl := hx
    · exact mem_comp.mpr r'
    · exact mem_comp.mpr r'')

theorem local_account {H:List Triple} {n d Q:Nat} {z:Triple} {s:Nat→Nat}
    (hMax:SemicycleSaturated n H) (hz:z∈H) (hd:24≤d)
    (hH : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g d a=true → s a*degree L g a=Q)
    (hL : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g d a=false → s a=0) :
    d*account H (comp H z) (List.range n) s Q ≤
      20*((d*Q)*(comp H z).length)+40*(Q*(comp H z).length) := by
  let L:=List.range n
  let g:=fullCompl H
  let P:=pairSupport L (comp H z)
  let u:=d*Q
  let t:=(comp H z).length
  let S:=P.length
  let w:=fun p:Key=>natWeight L g s p.1 p.2
  let A:=psum P w
  have HS : S≤4*t+2 := pairSupport_bound L (List.nodup_range (n := n)) hMax.1.1 hz
  have ht : 0<t := List.length_pos_of_mem (mem_comp.mpr (TightReach.refl _ hz))
  have hpoint (p:Key) (hp:p∈P) :
      w p≤Q ∧ d*w p≤(t+2)*Q ∧ (t≤2→w p=0) ∧
        (t=1→nonisoBool H p.1 p.2=false) := by
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb,hs⟩ := mem_pairSupport.mp hp
    obtain ⟨c,hc⟩ := hs
    have hab:=hc.1.1
    have bw := codeg_of_component_bound hMax (List.mem_range.mp ha) (List.mem_range.mp hb) hab ⟨c,hc⟩
    have he : w (a,b) = s a*codeg L g a b := by simp [w,natWeight,hab]
    constructor
    · rw [he]
      cases h:high L g d a
      · simp [hL a ha h]
      · rw [←hH a ha h]
        exact Nat.mul_le_mul_left _ (codeg_le_degree L g a b)
    constructor
    · rw [he]
      cases hh:high L g d a
      · simp [hL a ha hh]
      · have h1 : d*s a≤Q := by
          have hdeg : d≤degree L g a := of_decide_eq_true hh
          have hh' := Nat.mul_le_mul_left (s a) hdeg
          rw [hH a ha hh,Nat.mul_comm (s a) d] at hh'
          exact hh'
        rw [←Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul h1 bw.1) (Nat.le_of_eq (Nat.mul_comm _ _))
    constructor
    · intro ht
      have hc : codeg L g a b=0 := by
        by_cases hh : 0<codeg L g a b
        · have := bw.2 hh
          omega
        · omega
      simp [he,hc]
    · intro ht
      cases hi:nonisoBool H a b
      · rfl
      · have hh := nonsingle_of_noniso ⟨c,hc⟩ ((noniso_iff H a b).1 hi)
        omega
  have hA : A≤Q*S := by
    unfold A
    rw [←psum_const P Q]
    exact psum_mono _ _ (fun p hp=>(hpoint p hp).1)
  have hDA : d*A≤(t+2)*(Q*S) := by
    unfold A
    rw [←psum_mul]
    have h := psum_mono (P:=P) (fun p=>d*w p) (fun _=>(t+2)*Q) (fun p hp=>(hpoint p hp).2.1)
    rw [psum_const,Nat.mul_assoc] at h
    exact h
  have hzA : t≤2→A=0 := by
    intro ht
    unfold A
    rw [psum_ext w (fun _=>0) (fun p hp=>(hpoint p hp).2.2.1 ht),psum_const,Nat.zero_mul]
  change d*psum P (pairVal H L s Q) ≤ 20*(u*t)+40*(Q*t)
  by_cases ht1 : t=1
  · have he : psum P (pairVal H L s Q) = Q*S := by
      rw [←psum_const P Q]
      exact psum_ext _ _ (by
        intro p hp
        unfold pairVal
        have hh := (hpoint p hp).2.2.2 ht1
        have hw := (hpoint p hp).2.2.1 (by omega)
        change (if nonisoBool H p.1 p.2 then 3*Q else 0)+Q+w p=Q
        simp [hh,hw])
    rw [he]
    have hs : S≤6 := by omega
    have hh := Nat.mul_le_mul_left u hs
    rw [Nat.mul_comm u 6] at hh
    rw [ht1,Nat.mul_one,Nat.mul_one,←Nat.mul_assoc]
    exact Nat.le_trans hh (by omega)
  · have hval : psum P (pairVal H L s Q) ≤ 4*(Q*S)+A := by
      have hl := psum_mono (P:=P) (pairVal H L s Q) (fun p=>4*Q+w p) (by
        intro p hp
        unfold pairVal
        cases nonisoBool H p.1 p.2 <;> simp [w,g] <;> omega)
      rw [psum_add,psum_const,Nat.mul_assoc] at hl
      exact hl
    have hmul := Nat.mul_le_mul_left d hval
    rw [Nat.mul_add,Nat.mul_left_comm d 4,←Nat.mul_assoc d Q] at hmul
    have hW := Weighted.local_ordered hd (show 2≤t by omega) HS hA hDA
      (fun h=>hzA (by omega))
    exact Nat.le_trans hmul hW

end Hypertree
