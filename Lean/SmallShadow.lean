module

public import BadDegree

@[expose] public section

namespace Hypertree
open GraphCount

theorem weighted_support_sum {H:List Triple} {n:Nat} {s:Nat→Nat}
    (h:SemicycleSaturated n H) :
    let L:=List.range n
    psum (pairSupport L H) (fun (a,b)=>natWeight L (fullCompl H) s a b)=
      tally L (fun a=>tally L (natWeight L (fullCompl H) s a)) := by
  intro L
  unfold pairSupport
  rw [←psum_select,←(psum_domain L (fun q:Key=>natWeight L (fullCompl H) s q.1 q.2))]
  apply psum_ext
  rintro ⟨a,b⟩ hp
  obtain ⟨ha,hb⟩ := (mem_pairDomain L a b).mp hp
  cases hb0:shadowBool H a b
  · have Z : natWeight L (fullCompl H) s a b=0 := by
      by_cases q:0<natWeight L (fullCompl H) s a b
      · have V:Shadow H a b := weight_support h (List.mem_range.mp ha) (List.mem_range.mp hb) q
        have R:shadowBool H a b=true := (shadowBool_iff H a b).mpr V
        rw [hb0] at R
        contradiction
      · omega
    simp [hb0,Z]
  · simp [hb0]

theorem length_filter_balance {α:Type} (L:List α) (f:α→Bool) :
    L.length=(L.filter f).length+(L.filter fun x=>!(f x)).length := by
  induction L with
  | nil => rfl
  | cons a l ih => cases h:f a <;> simp [List.filter_cons,h] <;> omega

theorem poor_small_len {H:List Triple} {n:Nat} {p:Nat→Bool}
    (BA:n≤4*(partA (List.range n) p).length)
    (BB:n≤4*(partB (List.range n) p).length) :
    let L:=List.range n
    let G:=fullCompl H
    ((SmallSupport H H n).filter fun (a,_)=>poorDegree L G a).length≤8*bipartiteDistance L p G := by
  intro L G
  let B:=L.filter (poorDegree L G)
  let P:=(SmallSupport H H n).filter fun (a,_)=>poorDegree L G a
  have nd:P.Nodup := (((nodup_pairDomain L (List.nodup_range (n := n))).filter _).filter _).filter _
  have sub : ∀ q∈P,q∈B.flatMap (fun a=>L.map (fun b=>(a,b))) := by
    rintro ⟨a,b⟩ h
    obtain ⟨h0,h1⟩:=List.mem_filter.mp h
    obtain ⟨t,_⟩:=List.mem_filter.mp h0
    obtain ⟨ha,hb,_⟩:=mem_pairSupport.mp t
    exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨ha,h1⟩,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  have cnt:=length_le_mem P _ nd sub
  rw [pair_list_length,Nat.mul_comm] at cnt
  exact Nat.le_trans cnt (poor_degree_count (fullCompl_symm H) (by simpa [L] using BA) (by simpa [L] using BB))

theorem good_small_len {H:List Triple} {n:Nat} {p:Nat→Bool}
    (h:SemicycleSaturated n H) :
    let L:=List.range n
    let G:=fullCompl H
    ((SmallSupport H H n).filter fun (a,_)=>!(poorDegree L G a)).length≤
      2*(imbalance L p*imbalance L p)+4*bipartiteDistance L p G+22*n := by
  classical
  intro L G
  let Deg:=degree L G
  obtain ⟨Q,hQ,hW⟩:=common_multiple L Deg
  let s : Nat→Nat := fun a=>if h:a∈L ∧ 0<Deg a then Classical.choose (hW a h.1 h.2) else 0
  let r : Nat→Nat := fun a=>if high L G 5 a then s a else 0
  have HQ : ∀ a∈L, high L G 5 a=true→r a*Deg a=Q := by
    intro a A H
    have p:0<Deg a := Nat.lt_of_lt_of_le (by decide : 0<5) (of_decide_eq_true H)
    unfold r s
    simp only [H,ite_true,dite_eq_left (And.intro A p)]
    exact Classical.choose_spec (hW a A p)
  have LQ : ∀ a∈L, high L G 5 a=false→r a=0 := by
    intro a _ H
    simp [r,H]
  let P:=pairSupport L H
  let F:=fun (a,b)=>smallFlag H n a b && !(poorDegree L G a)
  let z:=fun (a,b)=>natWeight L G r a b
  let W:=psum P z
  let D:=bipartiteDistance L p G
  let I:=imbalance L p*imbalance L p
  have Qmax : ∀ a∈L,∀ b,z (a,b)≤Q := by
    intro a ha b
    change natWeight L G r a b≤Q
    unfold natWeight
    by_cases E:a=b
    · simp [E]
    · rw [ite_eq_right E]
      cases A:high L G 5 a
      · simp [LQ a ha A]
      · have V := Nat.mul_le_mul_left (r a) (codeg_le_degree L G a b)
        change _≤r a*Deg a at V
        rwa [HQ a ha A] at V
  have Qsmall : ∀ q∈P, F q=true → 2*z q≤Q := by
    rintro ⟨a,b⟩ hq fq
    obtain ⟨ha,hb,_⟩:=mem_pairSupport.mp hq
    obtain ⟨SM,gd⟩ := Bool.and_eq_true_iff.mp fq
    obtain ⟨c,hc,SC⟩ := smallFlag_spec.mp SM
    have neq:=hc.1.1
    have sz := codeg_of_component_four_excluded h (List.mem_range.mp ha) (List.mem_range.mp hb) neq
      ⟨c,hc.1,mem_comp.mpr (.refl _ hc.2)⟩
    have lo : n≤8*Deg a := by
      have gd0:poorDegree L G a=false := by simpa using gd
      have gd1 : ¬8*Deg a<L.length := by simpa [poorDegree,Deg] using gd0
      exact Nat.le_of_not_gt (by simpa [L] using gd1)
    change codeg L G a b≤(comp H (canonical a b c)).length-2 at sz
    have M : 2*codeg L G a b≤Deg a := by omega
    change 2*natWeight L G r a b≤Q
    unfold natWeight
    simp only [ite_eq_right neq]
    cases A:high L G 5 a
    · simp [LQ a ha A]
    · have T:=Nat.mul_le_mul_left (r a) M
      rw [HQ a ha A] at T
      exact (show 2*(r a*codeg L G a b)=r a*(2*codeg L G a b) by ac_rfl) ▸ T
  have Pwise : ∀ q∈P, (if F q then Q else 0)+2*z q≤2*Q := by
    rintro ⟨a,b⟩ hq
    by_cases f:F (a,b)=true
    · have H:=Qsmall (a,b) hq f
      simp [f]
      omega
    · have H:=Qmax a (mem_pairSupport.mp hq).1 b
      simp [f]
      omega
  have Count:=psum_mono (P:=P)
    (fun q=>(if F q then Q else 0)+2*z q) (fun _=>2*Q) Pwise
  rw [psum_add,psum_select,psum_const,psum_mul,psum_const] at Count
  change Q*(P.filter F).length+2*W≤(2*Q)*P.length at Count
  have WP : W=tally L (fun a=>tally L (natWeight L G r a)) := weighted_support_sum h
  have low := wedges_graph_lower L G r 5 Q (fullCompl_symm H) (List.nodup_range (n := n))
    (by decide) HQ LQ
  rw [←WP] at low
  change Q*orderedInside L G≤W+Q*L.length+2*(Q*(L.length*5)) at low
  have LN:L.length=n := List.length_range
  rw [LN] at low
  have Norm : 2*(Q*(n*5))=10*(Q*n) := by
    calc
      _=(2*5)*(Q*n) := by ac_rfl
      _=_ := rfl
  rw [Norm] at low
  have diff := weights_unweighted_deficit (p:=p) h
  change orderedInside L (shadowBool H)≤orderedInside L G+I+2*D at diff
  have Tlen : P.length=orderedInside L (shadowBool H) := orderedPairs_len L _
  rw [←Tlen] at diff
  have NE:=Nat.mul_le_mul_left Q diff
  simp only [Nat.mul_add] at NE
  have NE' : Q*P.length≤Q*orderedInside L G+Q*I+2*(Q*D) := by
    rwa [Nat.mul_left_comm Q 2] at NE
  rw [Nat.mul_assoc] at Count
  have E : Q*(P.filter F).length≤Q*(2*I+4*D+22*n) := by
    simp only [Nat.mul_add,Nat.mul_left_comm Q 2,Nat.mul_left_comm Q 4,Nat.mul_left_comm Q 22]
    omega
  have A:=Nat.le_of_mul_le_mul_left E hQ
  have KS : (SmallSupport H H n).filter (fun (a,_)=>!(poorDegree L G a))=P.filter F := by
    unfold SmallSupport
    rw [List.filter_filter]
    congr 1
    funext q
    cases q
    exact Bool.and_comm ..
  rw [KS]
  exact A

theorem small_support_bound {H:List Triple} {n:Nat} {p:Nat→Bool}
    (h:SemicycleSaturated n H)
    (BA:n≤4*(partA (List.range n) p).length) (BB:n≤4*(partB (List.range n) p).length) :
    (SmallSupport H H n).length≤
      2*(imbalance (List.range n) p*imbalance (List.range n) p)+
      12*bipartiteDistance (List.range n) p (fullCompl H)+22*n := by
  have A := poor_small_len (H:=H) BA BB
  have B := good_small_len (p:=p) h
  have Z:=length_filter_balance (SmallSupport H H n) (fun (a,_)=>poorDegree (List.range n) (fullCompl H) a)
  simp only [] at A B Z
  omega

end Hypertree
