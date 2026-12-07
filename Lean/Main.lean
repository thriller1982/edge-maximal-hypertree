module

public import GlobalAccount

@[expose] public section

namespace Hypertree
open GraphCount

theorem full_diagonal (H:List Triple) (a:Nat) : shadowBool H a a=false := by
  cases hh:shadowBool H a a
  · rfl
  · obtain ⟨c,hc⟩ := (shadowBool_iff H a a).1 hh
    exact False.elim (hc.1.1 rfl)

theorem full_row_partition (H:List Triple) (L:List Nat) (nd:L.Nodup)
    (u:Nat) (hu:u∈L) :
    degree L (fullCompl H) u+degree L (shadowBool H) u+1=L.length := by
  have hleft := length_partition L (fun v=>u==v)
  have hright := length_partition (L.filter fun v=> !(u==v)) (shadowBool H u)
  rw [filter_eq_singleton L u nd hu] at hleft
  have h1 : ((L.filter fun v=> !(u==v)).filter (shadowBool H u))=L.filter (shadowBool H u) := by
    rw [List.filter_filter]
    congr 1
    funext v
    by_cases h:u=v
    · subst v
      simp [full_diagonal]
    · simp [h]
  have h2 : ((L.filter fun v => !(u==v)).filter (fun z=> !(shadowBool H u z))) =
      L.filter (fullCompl H u) := by
    rw [List.filter_filter]
    congr 1
    funext v
    simp [fullCompl,Bool.and_comm]
  rw [h1,h2] at hright
  change _=degree L (shadowBool H) u+degree L (fullCompl H) u at hright
  simp at hleft
  omega

theorem full_total_partition (H:List Triple) (n:Nat) :
    let L:=List.range n; tally L (degree L (fullCompl H)) + tally L (degree L (shadowBool H))+n=n*n := by
  intro L
  have hlen : L.length=n := List.length_range
  have hx := tally_ext L
    (fun u=>degree L (fullCompl H) u+degree L (shadowBool H) u+1) (fun _=>n) (by
      intro a ha
      simpa only [hlen] using full_row_partition H L (List.nodup_range (n := n)) a ha)
  rw [tally_add,tally_add,tally_const,tally_const] at hx
  simpa only [hlen,Nat.mul_one] using hx

theorem weight_support {H:List Triple} {n a b:Nat} {s:Nat→Nat}
    (hMax:SemicycleSaturated n H) (ha:a<n) (hb:b<n)
    (h : 0<natWeight (List.range n) (fullCompl H) s a b) : Shadow H a b := by
  have hab:a≠b := by intro he; simp [natWeight,he] at h
  have he : 0<codeg (List.range n) (fullCompl H) a b := by
    by_cases he:0<codeg (List.range n) (fullCompl H) a b
    · exact he
    · have hz : codeg (List.range n) (fullCompl H) a b=0 := by omega
      simp [natWeight,hab,hz] at h
  let P := (List.range n).filter (fun x=>fullCompl H a x && fullCompl H b x)
  have hn : P≠[] := by
    intro hp
    change 0<P.length at he
    simp [hp] at he
  let x:=P.head hn
  have hmem : x∈P := List.head_mem hn
  obtain ⟨hx,hpair⟩ := List.mem_filter.mp hmem
  have ⟨hx1,hx2⟩ := Bool.and_eq_true_iff.mp hpair
  have ⟨hne1,hn1⟩ := (fullCompl_iff H x a).1 (fullCompl_symm H a x ▸ hx1)
  have ⟨hne2,hn2⟩ := (fullCompl_iff H x b).1 (fullCompl_symm H b x ▸ hx2)
  obtain ⟨c,p,q,hh,hxend,hreach⟩ := wedge_of_edge_maximal hMax ⟨hne1,hne2,hab⟩ (List.mem_range.mp hx) ha hb hn1 hn2
  obtain hold | hold := hh
  · exact ⟨c,hold⟩
  · exact ⟨c,has_swap hold⟩

theorem account_value {H:List Triple} {n Q:Nat} {s:Nat→Nat} (hMax:SemicycleSaturated n H) :
    let L:=List.range n
    account H H L s Q = 3*(Q*tally L (degree L (nonisoBool H)))+
      Q*tally L (degree L (shadowBool H))+
      tally L (fun a=>tally L (natWeight L (fullCompl H) s a)) := by
  intro L
  unfold account pairSupport
  rw [←psum_select]
  have he : ∀ p∈pairDomain L,
      (if shadowBool H p.1 p.2 then pairVal H L s Q p else 0)=
      (if nonisoBool H p.1 p.2 then 3*Q else 0) +
      (if shadowBool H p.1 p.2 then Q else 0) + natWeight L (fullCompl H) s p.1 p.2 := by
    intro p hp
    obtain ⟨a,b⟩ := p
    cases hs:shadowBool H a b
    · have hsh : ¬Shadow H a b := fun h => by
        have hh := (shadowBool_iff H a b).2 h
        rw [hs] at hh
        cases hh
      have hn : nonisoBool H a b=false := by
        cases hh:nonisoBool H a b
        · rfl
        · obtain ⟨c,_,hc,_⟩ := (noniso_iff H a b).1 hh
          exact False.elim (hsh ⟨c,hc⟩)
      have hw : natWeight L (fullCompl H) s a b=0 := by
        by_cases h:0<natWeight L (fullCompl H) s a b
        · have hr := mem_pairDomain L a b |>.1 hp
          exact False.elim (hsh (weight_support hMax (List.mem_range.mp hr.1) (List.mem_range.mp hr.2) h))
        · omega
      simp [hs,hn,hw]
    · simp [hs,pairVal]
  rw [psum_ext _ _ he,psum_add,psum_add]
  have tally_flag (flag:Nat→Nat→Bool) (k:Nat) :
      psum (pairDomain L) (fun p=>if flag p.1 p.2 then k else 0)
        = k*tally L (degree L flag) := by
    rw [psum_domain,←tally_mul]
    apply tally_ext
    intro a _
    rw [tally_select,tally_const,Nat.mul_comm]
    rfl
  rw [tally_flag,tally_flag,psum_domain,Nat.mul_assoc]

/-- Finite quantitative improvement in the original hypergraph model.
    Taking d = max(24, ceil sqrt(n)) gives |E| ≥ n^2/8 - O(n^(3/2)).
    The statement holds for every d ≥ 24; no finite enumeration is used. -/
theorem saturated_lower_finite {H:List Triple} {n d:Nat}
    (hMax:SemicycleSaturated n H) (hd:24≤d) :
    5*(d*(n*n)) ≤ (40*d+80)*H.length+4*(d*(n*d))+16*(d*n) := by
  classical
  let L:=List.range n
  let g:=fullCompl H
  let D:=degree L g
  obtain ⟨Q,hQ,hW⟩ := common_multiple L D
  let s : Nat→Nat := fun a=>if hh : a∈L ∧ 0<D a then Classical.choose (hW a hh.1 hh.2) else 0
  let r : Nat→Nat := fun a=>if high L g d a then s a else 0
  have hH : ∀ a∈L, high L g d a=true→r a*D a=Q := by
    intro a ha hh
    have hpos : 0<D a := Nat.lt_of_lt_of_le (by omega : 0<d) (of_decide_eq_true hh)
    unfold r s
    simp only [hh,ite_true,dite_eq_left (And.intro ha hpos)]
    exact Classical.choose_spec (hW a ha hpos)
  have hL : ∀ a∈L, high L g d a=false→r a=0 := by
    intro a _ hh
    simp [r,hh]
  let G:=tally L D
  let S:=tally L (degree L (nonisoBool H))
  let T:=tally L (degree L (shadowBool H))
  let W:=tally L (fun a=>tally L (natWeight L g r a))
  have hG : G+T+n=n*n := full_total_partition H n
  have hS : n*n≤2*S+4*n := nonisolated_ordered_bound hMax
  have hG' : Q*G ≤ W+Q*n+2*(Q*(n*d)) := by
    have h := wedges_graph_lower L g r d Q (fullCompl_symm H) (List.nodup_range (n := n)) (by omega) hH hL
    simpa only [L,List.length_range] using h
  have hB := total_account hMax hd hH hL
  rw [account_value hMax] at hB
  change d*(3*(Q*S)+Q*T+W) ≤ 20*((d*Q)*H.length)+40*(Q*H.length) at hB
  have h1 := congrArg (Nat.mul Q) hG
  change Q*(G+T+n)=Q*(n*n) at h1
  have h2 := Nat.mul_le_mul_left Q hS
  simp only [Nat.mul_add,Nat.mul_left_comm Q 2,Nat.mul_left_comm Q 4] at h1 h2
  have h3 : 5*(Q*(n*n)) ≤ 2*(3*(Q*S)+Q*T+W)+4*(Q*(n*d))+16*(Q*n) := by omega
  let B:=3*(Q*S)+Q*T+W
  have h4' : 5*(d*(Q*(n*n)))≤2*(d*B)+4*(d*(Q*(n*d)))+16*(d*(Q*n)) := by
    have zz := Nat.mul_le_mul_left d h3
    change d*(5*(Q*(n*n))) ≤ d*(2*B+4*(Q*(n*d))+16*(Q*n)) at zz
    rw [Nat.mul_left_comm d 5,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm d 2,
      Nat.mul_left_comm d 4,Nat.mul_left_comm d 16] at zz
    exact zz
  have h5 : 5*(Q*(d*(n*n))) ≤
      40*(Q*(d*H.length))+80*(Q*H.length)+4*(Q*(d*(n*d)))+16*(Q*(d*n)) := by
    rw [Nat.mul_left_comm d Q (n*n),Nat.mul_left_comm d Q (n*d),Nat.mul_left_comm d Q n] at h4'
    have hEq : (d*Q)*H.length=Q*(d*H.length) := by rw [Nat.mul_comm d Q,Nat.mul_assoc]
    rw [hEq] at hB
    change d*B≤20*(Q*(d*H.length))+40*(Q*H.length) at hB
    omega
  have h6 : Q*(5*(d*(n*n))) ≤ Q*((40*d+80)*H.length+4*(d*(n*d))+16*(d*n)) := by
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm Q 5,
      Nat.mul_left_comm Q 40,Nat.mul_left_comm Q 80,Nat.mul_left_comm Q 4,Nat.mul_left_comm Q 16]
    exact h5
  exact Nat.le_of_mul_le_mul_left h6 hQ

theorem saturated_lower_error {H:List Triple} {n d:Nat}
    (h:SemicycleSaturated n H) (hd:24≤d) (hn:n≤d*d) :
    5*(n*n)≤40*H.length+14*(n*d)+16*n := by
  by_cases hM: n*n≤8*H.length
  · omega
  have hF := saturated_lower_finite h hd
  have h1 := Nat.mul_le_mul_left 10 (show 8*H.length≤n*n by omega)
  have h2 := Nat.mul_le_mul_left n hn
  have h3 := Nat.mul_le_mul_left 10 h2
  rw [Nat.add_mul,Nat.mul_assoc] at hF
  rw [←Nat.mul_assoc] at h1
  have hc : n*(d*d)=d*(n*d) := Nat.mul_left_comm n d d
  rw [hc] at h3
  have hh : 5*(d*(n*n))≤40*(d*H.length)+14*(d*(n*d))+16*(d*n) := by omega
  have hh' : d*(5*(n*n))≤d*(40*H.length+14*(n*d)+16*n) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm d 5,Nat.mul_left_comm d 40,
      Nat.mul_left_comm d 14,Nat.mul_left_comm d 16]
    exact hh
  exact Nat.le_of_mul_le_mul_left hh' (by omega)

theorem exists_ceil_square (n:Nat) :
    ∃ r, n≤r*r ∧ (r=0 ∨ (r-1)*(r-1)<n) := by
  induction n with
  | zero => exact ⟨0,by decide,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨r,hr,hmin⟩ := ih
    by_cases h : n+1≤r*r
    · exact ⟨r,h,hmin.imp id (fun h=>by omega)⟩
    · have he : n=r*r := by omega
      refine ⟨r+1,?_,Or.inr ?_⟩
      · simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
        omega
      · simpa only [Nat.add_sub_cancel] using (show r*r<n+1 by omega)

/-- The exact finite form of the asymptotic estimate, including a certified
    ceiling square root with no nonstandard library dependency. -/
theorem saturated_lower_ceil_sqrt {H:List Triple} {n:Nat} (h:SemicycleSaturated n H) :
    ∃ r, n≤r*r ∧ (r=0 ∨ (r-1)*(r-1)<n) ∧
      5*(n*n)≤40*H.length+14*(n*max 24 r)+16*n := by
  obtain ⟨r,hr,hmin⟩:=exists_ceil_square n
  have hR : r≤max 24 r := Nat.le_max_right _ _
  have hd : 24≤max 24 r := Nat.le_max_left _ _
  exact ⟨r,hr,hmin,saturated_lower_error h hd (Nat.le_trans hr (Nat.mul_le_mul hR hR))⟩

theorem edgeMaximal_lower_ceil_sqrt {H:List Triple} {n:Nat} (h:EdgeMaximal n H) :
    ∃ r, n≤r*r ∧ (r=0 ∨ (r-1)*(r-1)<n) ∧
      5*(n*n)≤40*H.length+14*(n*max 24 r)+16*n :=
  saturated_lower_ceil_sqrt h.saturated

end Hypertree
