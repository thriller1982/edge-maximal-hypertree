module

public import ClippedEnergy
public import ClippedLocal
public import LinearMain

@[expose] public section

namespace Hypertree
open GraphCount

theorem total_clipped_account {H:List Triple} {n Q:Nat} {s:Nat→Nat}
    (hMax:SemicycleSaturated n H)
    (hD : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, s a*degree L g a≤Q)
    (hCap : let L:=List.range n; ∀ a∈L, 5*s a≤Q) :
    2*(Q*account H H (List.range n) s Q) ≤ 40*((Q*Q)*H.length)+5*sharpAccount H H (List.range n) s := by
  classical
  let L:=List.range n
  let const:=40*(Q*Q)
  have all (fuel:Nat) : ∀ U:List Triple,
      U.length≤fuel → U.Nodup → (∀ e∈U,e∈H) →
      (∀ e∈U, ∀ f, TightReach H e f → f∈U) →
      2*(Q*account H U L s Q)≤const*U.length+5*sharpAccount H U L s := by
    induction fuel with
    | zero =>
      intro U hf _ _ _
      have hu : U=[] := by cases U <;> simp_all
      subst U
      have hp : pairSupport L []=[] := by
        unfold pairSupport
        apply List.filter_eq_nil_iff.mpr
        intro p _ hh
        obtain ⟨k,hk⟩ := (shadowBool_iff [] p.1 p.2).1 hh
        cases hk.2
      simp [account,sharpAccount,hp,psum]
    | succ f ih =>
      intro U hf nd sub clo
      by_cases he:U=[]
      · exact ih U (by simp [he]) nd sub clo
      let zr:=U.head he
      have hzr : zr∈U := List.head_mem he
      have hzH := sub _ hzr
      let C:=comp H zr
      let g:=fun e=> decide (e∈C)
      let V:=U.filter (fun e=> !(g e))
      have hg : ∀ e, g e=true ↔ e∈C := by intro e; unfold g; exact decide_eq_true_iff
      have hn : ∀ e, g e=false ↔ e∉C := by intro e; rw [Bool.eq_false_iff]; exact not_congr (hg e)
      have csub : ∀ e∈C,e∈U := fun e he=>clo _ hzr e (mem_comp.mp he)
      have hv : ∀ e, e∈V ↔ e∈U ∧ e∉C := by simp [V,List.mem_filter,hn]
      have hsplit : ∀ e, e∈U ↔ e∈C∨e∈V := by
        intro e
        rw [hv]
        constructor
        · intro he
          by_cases h:e∈C
          · exact Or.inl h
          · exact Or.inr ⟨he,h⟩
        · rintro (h|⟨h,_⟩)
          · exact csub _ h
          · exact h
      have hclos : ∀ e∈V, ∀ w, TightReach H e w→w∈V := by
        intro a ha b hr
        obtain ⟨ha1,ha2⟩ := (hv a).1 ha
        exact (hv b).2 ⟨clo _ ha1 _ hr,fun hb=>ha2 (comp_closed hb (reach_symm hr))⟩
      have hr : U.length=C.length+V.length := by
        have hpl (K:List Triple) :
            K.length = (K.filter g).length+(K.filter fun e=> !(g e)).length := by
          induction K with
          | nil => rfl
          | cons a l ih =>
            cases h:g a <;> simp [List.filter_cons,h] at * <;> omega
        have heq : ∀ e, e∈U.filter g ↔ e∈C := by
          intro e
          rw [List.mem_filter,hg]
          exact ⟨And.right,fun he=>⟨csub _ he,he⟩⟩
        have h1 := length_le_mem (U.filter g) C (nd.filter _) (fun a ha=>(heq a).1 ha)
        have h2 := length_le_mem C (U.filter g) (hMax.1.1.filter _) (fun a ha=>(heq a).2 ha)
        have hpl' := hpl U
        change U.length=(U.filter g).length+V.length at hpl'
        omega
      have hCpos : 0<C.length := List.length_pos_of_mem (mem_comp.mpr (.refl _ hzH))
      have hV : V.length≤f := by omega
      have hndV : V.Nodup := nd.filter _
      have hsubV : ∀ a∈V,a∈H := fun a ha=>sub a ((hv a).1 ha).1
      have hi := ih V hV hndV hsubV hclos
      have hl := local_clipped_account hMax hzH hD hCap
      change 2*(Q*account H C L s Q)≤40*((Q*Q)*C.length)+5*sharpAccount H C L s at hl
      have hq : const*C.length=40*((Q*Q)*C.length) := by
        simp only [const,Nat.mul_assoc]
      rw [←hq] at hl
      have dis : ∀ a b, Shadow C a b → ¬ Shadow V a b := fun a b hc =>
        shad_comp_exclusive (z:=zr) hsubV (fun a ha=>((hv a).1 ha).2) hc
      have haa := account_partition (H:=H) L s Q hsplit dis
      have hab := sharp_partition (H:=H) L s hsplit dis
      rw [haa,hab,Nat.mul_add Q,Nat.mul_add 2,hr,Nat.mul_add]
      omega
  have h := all H.length H (by omega) hMax.1.1 (fun _ h=>h) (fun _ _ _ hr=>reach_end hr)
  simpa only [const,Nat.mul_assoc] using h

theorem saturated_shadow_tradeoff_9 {H:List Triple} {n:Nat} (h:SemicycleSaturated n H) :
    6*tally (List.range n) (degree (List.range n) (nonisoBool H))+2*(n*n)≤40*H.length+9*n := by
  classical
  let L:=List.range n
  let g:=fullCompl H
  let D:=degree L g
  let C:=fun a=>max 5 (D a)
  let f:=fun a=>D a*C a
  obtain ⟨Q,hQ,E⟩:=common_multiple L f
  let K:=Q*Q
  let w : Nat→Nat := fun a=>if h0:a∈L ∧ 0<D a then
    Classical.choose (E a h0.1 (Nat.mul_pos h0.2 (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 5 (D a)))))
    else 0
  let s:=fun a=>w a*D a
  let t:=fun a=>w a*C a
  have recipro (a:Nat) (ha:a∈L) (p:0<D a) : w a*(D a*C a)=Q := by
    dsimp [w]
    rw [dite_eq_left ⟨ha,p⟩]
    exact Classical.choose_spec (E a ha (Nat.mul_pos p (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 5 (D a)))))
  have hS : ∀ a∈L, 0<D a→s a*C a=Q := by
    intro a ha p
    simpa only [s,Nat.mul_assoc] using recipro a ha p
  have hT : ∀ a∈L, 0<D a→t a*D a=Q := by
    intro a ha p
    unfold t
    rw [Nat.mul_assoc,Nat.mul_comm (C a) (D a)]
    exact recipro a ha p
  have hD : ∀ a∈L, s a*D a≤Q := by
    intro a ha
    by_cases P:0<D a
    · have T:=Nat.mul_le_mul_left (s a) (Nat.le_max_right 5 (D a))
      exact (hS a ha P) ▸ T
    · have Z:D a=0 := by omega
      simp [Z]
  have hCap:∀ a∈L,5*s a≤Q := by
    intro a ha
    by_cases P:0<D a
    · have T:=Nat.mul_le_mul_left (s a) (Nat.le_max_left 5 (D a))
      rwa [hS a ha P,Nat.mul_comm (s a) 5] at T
    · have Z:D a=0 := by omega
      simp [s,Z]
  let G:=tally L D
  let S:=tally L (degree L (nonisoBool H))
  let T:=tally L (degree L (shadowBool H))
  let W:=tally L (fun a=>tally L (natWeight L g s a))
  let F:=tally L (fun a=>tally L (sharpPair L g s a))
  have hG : G+T+n=n*n := full_total_partition H n
  have hB := total_clipped_account h hD hCap
  rw [account_value h,sharp_account_value h] at hB
  change 2*(Q*(3*(Q*S)+Q*T+W))≤40*(K*H.length)+5*F at hB
  simp only [Nat.mul_add,Nat.mul_left_comm Q 3,←Nat.mul_assoc Q Q] at hB
  rw [←Nat.mul_assoc 2 3] at hB
  change 6*(K*S)+2*(K*T)+2*(Q*W)≤40*(K*H.length)+5*F at hB
  have hG' := congrArg (Nat.mul K) hG
  change K*(G+T+n)=K*(n*n) at hG'
  simp only [Nat.mul_add] at hG'
  have cost := clipped_graph_budget L g s t Q (fullCompl_symm H) (List.nodup_range (n := n)) hS hT
  have hh : 2*(K*G)+5*F≤2*(Q*W)+7*(K*n) := by simpa only [L,List.length_range] using cost
  have claim : 6*(K*S)+2*(K*(n*n))≤40*(K*H.length)+9*(K*n) := by omega
  have claim' : K*(6*S+2*(n*n))≤K*(40*H.length+9*n) := by
    simp only [Nat.mul_add,Nat.mul_left_comm K 6,Nat.mul_left_comm K 2,
      Nat.mul_left_comm K 40,Nat.mul_left_comm K 9]
    exact claim
  exact Nat.le_of_mul_le_mul_left claim' (Nat.mul_pos hQ hQ)

theorem saturated_lower_15 {H:List Triple} {n:Nat} (h:SemicycleSaturated n H) :
    5*(n*n)≤40*H.length+15*n := by
  by_cases hn:4≤n
  · have h0 := saturated_shadow_tradeoff_9 h
    have h1 := nonisolated_ordered_sharp h hn
    omega
  · have hh := Nat.mul_le_mul_left n (show n≤3 by omega)
    rw [Nat.mul_comm n 3] at hh
    omega

theorem edgeMaximal_lower_15 {H:List Triple} {n:Nat} (h:EdgeMaximal n H) :
    5*(n*n)≤40*H.length+15*n :=
  saturated_lower_15 h.saturated

end Hypertree
