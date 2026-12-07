module

public import LinearBudget

@[expose] public section

namespace Hypertree
open GraphCount

noncomputable def sharpAccount (H C:List Triple) (L:List Nat) (s:Nat→Nat) : Nat :=
  psum (pairSupport L C) (fun p=>sharpPair L (fullCompl H) s p.1 p.2)

theorem psum_support_swap (L:List Nat) (C:List Triple) (w:Key→Nat) :
    psum (pairSupport L C) (fun p=>w (p.2,p.1))=psum (pairSupport L C) w := by
  unfold pairSupport
  rw [←psum_select,←psum_select,psum_domain,psum_domain,tally_swap]
  apply tally_ext
  intro a _
  apply tally_ext
  intro b _
  change (if shadowBool C b a then w (a,b) else 0)=(if shadowBool C a b then w (a,b) else 0)
  rw [shadowBool_symm C b a]

theorem codeg_symmetric (L:List Nat) (g:Nat→Nat→Bool) (a b:Nat) :
    codeg L g a b=codeg L g b a := by
  unfold codeg
  congr 2
  funext x
  exact Bool.and_comm ..

theorem local_linear_account {H:List Triple} {n Q:Nat} {z:Triple} {s:Nat→Nat}
    (hMax:SemicycleSaturated n H) (hz:z∈H)
    (hH : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g 5 a=true → s a*degree L g a=Q)
    (hL : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g 5 a=false → s a=0) :
    2*(Q*account H (comp H z) (List.range n) s Q) ≤
      40*((Q*Q)*(comp H z).length)+5*sharpAccount H (comp H z) (List.range n) s := by
  let L:=List.range n
  let g:=fullCompl H
  let P:=pairSupport L (comp H z)
  let t:=(comp H z).length
  let S:=P.length
  let w:=fun p:Key=>natWeight L g s p.1 p.2
  let A:=psum P w
  have HS : S≤4*t+2 := pairSupport_bound L (List.nodup_range (n := n)) hMax.1.1 hz
  have ht : 0<t := List.length_pos_of_mem (mem_comp.mpr (TightReach.refl _ hz))
  have hpoint (p:Key) (hp:p∈P) :
      w p≤Q ∧ 5*w p≤(t-2)*Q ∧ (t≤2→w p=0) ∧
        (t=1→nonisoBool H p.1 p.2=false) := by
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb,hs⟩ := mem_pairSupport.mp hp
    obtain ⟨c,hc⟩ := hs
    have hab:=hc.1.1
    have bw := codeg_of_component_bound hMax (List.mem_range.mp ha) (List.mem_range.mp hb) hab ⟨c,hc⟩
    have bsharp := codeg_of_component_four_excluded hMax (List.mem_range.mp ha) (List.mem_range.mp hb) hab ⟨c,hc⟩
    have he : w (a,b) = s a*codeg L g a b := by simp [w,natWeight,hab]
    constructor
    · rw [he]
      cases h:high L g 5 a
      · simp [hL a ha h]
      · rw [←hH a ha h]
        exact Nat.mul_le_mul_left _ (codeg_le_degree L g a b)
    constructor
    · rw [he]
      cases hh:high L g 5 a
      · simp [hL a ha hh]
      · have h1 : 5*s a≤Q := by
          have hdeg : 5≤degree L g a := of_decide_eq_true hh
          have hh' := Nat.mul_le_mul_left (s a) hdeg
          rw [hH a ha hh,Nat.mul_comm (s a) 5] at hh'
          exact hh'
        rw [←Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul h1 bsharp) (Nat.le_of_eq (Nat.mul_comm _ _))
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
  have hDA : 5*A≤(t-2)*(Q*S) := by
    unfold A
    rw [←psum_mul]
    have h := psum_mono (P:=P) (fun p=>5*w p) (fun _=>(t-2)*Q) (fun p hp=>(hpoint p hp).2.1)
    rw [psum_const,Nat.mul_assoc] at h
    exact h
  have hzA : t≤2→A=0 := by
    intro ht
    unfold A
    rw [psum_ext w (fun _=>0) (fun p hp=>(hpoint p hp).2.2.1 ht),psum_const,Nat.zero_mul]
  let f := fun p:Key=>sharpPair L g s p.1 p.2
  let B:=psum P f
  have he (p:Key) (hp:p∈P) :
      Q*(w p+w (p.2,p.1)) ≤ Q*Q+(t-2)*f p := by
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb,hs⟩ := mem_pairSupport.mp hp
    obtain ⟨c,hc⟩ := hs
    have hab:=hc.1.1
    have hq : (b,a)∈P := mem_pairSupport.mpr ⟨hb,ha,shadow_symm ⟨c,hc⟩⟩
    have h1 := (hpoint (a,b) hp).1
    have h2 := (hpoint (b,a) hq).1
    have hh:=Weighted.two_capped_product h1 h2
    have bound := codeg_of_component_four_excluded hMax (List.mem_range.mp ha) (List.mem_range.mp hb) hab ⟨c,hc⟩
    have hprod : w (a,b)*w (b,a)=codeg L g a b * f (a,b) := by
      simp only [w,natWeight,hab,Ne.symm hab,ite_false,Prod.fst,Prod.snd]
      simp only [f,sharpPair,hab,ite_false,codeg_symmetric L g b a,Prod.fst,Prod.snd]
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    rw [hprod] at hh
    exact Nat.le_trans hh (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)
  have hA2 : 2*(Q*A)≤(Q*Q)*S+(t-2)*B := by
    have hh := psum_mono (P:=P) (fun p=>Q*(w p+w (p.2,p.1)))
      (fun p=>Q*Q+(t-2)*f p) he
    rw [psum_mul,psum_add,psum_support_swap L (comp H z),psum_add,psum_const,psum_mul] at hh
    change Q*(A+A)≤(Q*Q)*S+(t-2)*B at hh
    rw [Nat.mul_add] at hh
    omega
  change 2*(Q*psum P (pairVal H L s Q))≤40*((Q*Q)*t)+5*B
  by_cases ht1:t=1
  · have heq : psum P (pairVal H L s Q)=Q*S := by
      rw [←psum_const P Q]
      apply psum_ext
      intro p hp
      unfold pairVal
      have hh := (hpoint p hp).2.2.2 ht1
      have hw := (hpoint p hp).2.2.1 (by omega)
      change (if nonisoBool H p.1 p.2 then 3*Q else 0)+Q+w p=Q
      simp [hh,hw]
    rw [heq,←Nat.mul_assoc Q Q S,ht1,Nat.mul_one]
    have hS6 : S≤6 := by omega
    have hh := Nat.mul_le_mul_left (Q*Q) hS6
    rw [Nat.mul_comm (Q*Q) 6] at hh
    omega
  · have hv : psum P (pairVal H L s Q)≤4*(Q*S)+A := by
      have hh := psum_mono (P:=P) (pairVal H L s Q) (fun p=>4*Q+w p) (by
        intro p hp
        unfold pairVal
        cases nonisoBool H p.1 p.2 <;> simp [w,g] <;> omega)
      rw [psum_add,psum_const,Nat.mul_assoc] at hh
      exact hh
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q hv))
      (Weighted.local_excess (show 2≤t by omega) HS hA hDA (fun h=>hzA (by omega)) hA2)

end Hypertree
