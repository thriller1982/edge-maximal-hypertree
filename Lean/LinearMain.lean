module

public import LinearLocal
public import ExactGraph

@[expose] public section

namespace Hypertree
open GraphCount

theorem sharp_partition {H U C V:List Triple} (L:List Nat) (s:Nat→Nat)
    (he : ∀ e, e∈U ↔ e∈C∨e∈V)
    (hd : ∀ a b, Shadow C a b → ¬Shadow V a b) :
    sharpAccount H U L s=sharpAccount H C L s+sharpAccount H V L s := by
  unfold sharpAccount pairSupport
  rw [←psum_select,←psum_select,←psum_select,←psum_add]
  apply psum_ext
  intro p _
  obtain ⟨a,b⟩ := p
  have hs : Shadow U a b ↔ Shadow C a b ∨ Shadow V a b := by
    constructor
    · rintro ⟨c,hc⟩
      obtain h | h := (he _).1 hc.2
      · exact Or.inl ⟨c,hc.1,h⟩
      · exact Or.inr ⟨c,hc.1,h⟩
    · rintro (⟨c,hc⟩ | ⟨c,hc⟩)
      · exact ⟨c,hc.1,(he _).2 (Or.inl hc.2)⟩
      · exact ⟨c,hc.1,(he _).2 (Or.inr hc.2)⟩
  by_cases hc:Shadow C a b
  · have hn := hd a b hc
    have hbu := (shadowBool_iff U a b).2 (hs.2 (Or.inl hc))
    have hbc := (shadowBool_iff C a b).2 hc
    have hbv : shadowBool V a b=false := by
      cases hh:shadowBool V a b
      · rfl
      · exact False.elim (hn ((shadowBool_iff V a b).1 hh))
    simp [hbu,hbc,hbv]
  · have hbc : shadowBool C a b=false := by
      cases hh:shadowBool C a b
      · rfl
      · exact False.elim (hc ((shadowBool_iff C a b).1 hh))
    have heq : shadowBool U a b=shadowBool V a b := by
      cases hbu:shadowBool U a b <;> cases hbv:shadowBool V a b <;> try rfl
      · have h := (shadowBool_iff U a b).2 (hs.2 (Or.inr ((shadowBool_iff V a b).1 hbv)))
        rw [hbu] at h
        cases h
      · have h := (hs.1 ((shadowBool_iff U a b).1 hbu)).resolve_left hc
        have h' := (shadowBool_iff V a b).2 h
        rw [hbv] at h'
        cases h'
    simp [hbc,heq]

theorem total_linear_account {H:List Triple} {n Q:Nat} {s:Nat→Nat}
    (hMax:SemicycleSaturated n H)
    (hH : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g 5 a=true → s a*degree L g a=Q)
    (hL : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g 5 a=false → s a=0) :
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
      have hl := local_linear_account hMax hzH hH hL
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

theorem sharp_account_value {H:List Triple} {n:Nat} {s:Nat→Nat} (h:SemicycleSaturated n H) :
    let L:=List.range n
    sharpAccount H H L s=tally L (fun a=>tally L (sharpPair L (fullCompl H) s a)) := by
  intro L
  unfold sharpAccount pairSupport
  rw [←psum_select,←(psum_domain L (fun p:Key=>sharpPair L (fullCompl H) s p.1 p.2))]
  apply psum_ext
  intro p hp
  obtain ⟨a,b⟩ := p
  cases hh:shadowBool H a b
  · have he : sharpPair L (fullCompl H) s a b=0 := by
      by_cases hp' : 0<sharpPair L (fullCompl H) s a b
      · have hab:a≠b := by intro hh; simp [sharpPair,hh] at hp'
        have hc:0<codeg L (fullCompl H) a b := by
          by_cases hc:0<codeg L (fullCompl H) a b
          · exact hc
          · have hz : codeg L (fullCompl H) a b=0 := by omega
            simp [sharpPair,hab,hz] at hp'
        have hs:0<s a := by
          by_cases hs:0<s a
          · exact hs
          · have hz:s a=0 := by omega
            simp [sharpPair,hab,hz] at hp'
        have hw : 0<natWeight L (fullCompl H) s a b := by
          simp [natWeight,hab,Nat.mul_pos hs hc]
        obtain ⟨ha,hb⟩ := (mem_pairDomain L a b).1 hp
        have hh' := (shadowBool_iff H a b).2
          (weight_support h (List.mem_range.mp ha) (List.mem_range.mp hb) hw)
        rw [hh] at hh'
        cases hh'
      · omega
    simp [hh,he]
  · simp [hh]

/-- Tradeoff with the non-isolated shadow: the count is of ordered pairs. -/
theorem saturated_shadow_tradeoff {H:List Triple} {n:Nat} (h:SemicycleSaturated n H) :
    6*tally (List.range n) (degree (List.range n) (nonisoBool H))+2*(n*n)≤40*H.length+25*n := by
  classical
  let L:=List.range n
  let g:=fullCompl H
  let D:=degree L g
  obtain ⟨Q,hQ,hW⟩ := common_multiple L D
  let K:=Q*Q
  let s : Nat→Nat := fun a=>if hh : a∈L ∧ 0<D a then Classical.choose (hW a hh.1 hh.2) else 0
  let r : Nat→Nat := fun a=>if high L g 5 a then s a else 0
  have hH : ∀ a∈L, high L g 5 a=true→r a*D a=Q := by
    intro a ha hh
    have hp : 0<D a := Nat.lt_of_lt_of_le (by decide : 0<5) (of_decide_eq_true hh)
    unfold r s
    simp only [hh,ite_true,dite_eq_left (And.intro ha hp)]
    exact Classical.choose_spec (hW a ha hp)
  have hL : ∀ a∈L, high L g 5 a=false→r a=0 := by
    intro a _ hh
    simp [r,hh]
  let G:=tally L D
  let S:=tally L (degree L (nonisoBool H))
  let T:=tally L (degree L (shadowBool H))
  let W:=tally L (fun a=>tally L (natWeight L g r a))
  let F:=tally L (fun a=>tally L (sharpPair L g r a))
  let Γ:=tally L (fun a=>tally L (slack L g r 5 Q a))
  have hG : G+T+n=n*n := full_total_partition H n
  have hplus : 2*(Q*G)+Γ≤2*W+2*(Q*n)+4*(Q*(n*4)) := by
    have hp := wedges_graph_lower_plus L g r 5 Q (fullCompl_symm H) (List.nodup_range (n := n)) (by decide) hH hL
    simpa only [L,List.length_range] using hp
  have hF0 : 5*F≤5*(K*n)+Q*Γ := by
    have hF' := sharp_energy_bound L g r 5 Q (fullCompl_symm H) (by decide) hH hL
    simpa only [L,List.length_range] using hF'
  have hF : 5*F≤5*(K*n)+Q*Γ := by omega
  have hB := total_linear_account h hH hL
  rw [account_value h,sharp_account_value h] at hB
  change 2*(Q*(3*(Q*S)+Q*T+W))≤40*(K*H.length)+5*F at hB
  simp only [Nat.mul_add,Nat.mul_left_comm Q 3,←Nat.mul_assoc Q Q] at hB
  change 2*(3*(K*S))+2*(K*T)+2*(Q*W)≤40*(K*H.length)+5*F at hB
  have hG' := congrArg (Nat.mul K) hG
  change K*(G+T+n)=K*(n*n) at hG'
  simp only [Nat.mul_add] at hG'
  have hplus' := Nat.mul_le_mul_left Q hplus
  simp only [Nat.mul_add,Nat.mul_left_comm Q 2,Nat.mul_left_comm Q 4,
    ←Nat.mul_assoc Q Q,Nat.mul_comm n 5,Nat.mul_left_comm K 5] at hplus'
  change 2*(K*G)+Q*Γ≤2*(Q*W)+2*(K*n)+4*(K*(n*4)) at hplus'
  rw [Nat.mul_comm n 4,Nat.mul_left_comm K 4] at hplus'
  have claim : 6*(K*S)+2*(K*(n*n))≤40*(K*H.length)+25*(K*n) := by omega
  have claim' : K*(6*S+2*(n*n))≤K*(40*H.length+25*n) := by
    simp only [Nat.mul_add,Nat.mul_left_comm K 6,Nat.mul_left_comm K 2,
      Nat.mul_left_comm K 40,Nat.mul_left_comm K 25]
    exact claim
  exact Nat.le_of_mul_le_mul_left claim' (Nat.mul_pos hQ hQ)

/-- Linear-error bound with no connectivity assumption on the saturated,
    semicycle-free triple system. -/
theorem saturated_lower_linear {H:List Triple} {n:Nat} (h:SemicycleSaturated n H) :
    5*(n*n)≤40*H.length+31*n := by
  by_cases hn:4≤n
  · have h0 := saturated_shadow_tradeoff h
    have h1 := nonisolated_ordered_sharp h hn
    omega
  · have hh := Nat.mul_le_mul_left n (show n≤3 by omega)
    rw [Nat.mul_comm n 3] at hh
    omega

/-- The linear-error version for edge-maximal hypertrees in the original model. -/
theorem edgeMaximal_lower_linear {H:List Triple} {n:Nat} (h:EdgeMaximal n H) :
    5*(n*n)≤40*H.length+31*n :=
  saturated_lower_linear h.saturated

end Hypertree
