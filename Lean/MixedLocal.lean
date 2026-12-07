import FullShadowStability
import FreePair

namespace Hypertree

def mixedFlag (p:Nat→Bool) (e:Triple) :=
    (p e.1 != p e.2.1) || (p e.1 != p e.2.2)

def mixedEdges (p:Nat→Bool) (H:List Triple) := H.filter (mixedFlag p)

noncomputable def sameSupport (L:List Nat) (p:Nat→Bool) (H:List Triple) :=
    (pairSupport L H).filter fun (a,b)=>p a==p b

theorem sameSupport_mem {L:List Nat} {p:Nat→Bool} {H:List Triple} {a b:Nat} :
    (a,b)∈sameSupport L p H ↔ a∈L ∧ b∈L ∧ Shadow H a b ∧ p a=p b := by
  simp [sameSupport,mem_pairSupport,and_assoc]

theorem sameSupport_nd {L:List Nat} (nd:L.Nodup) (p:Nat→Bool) (H:List Triple) :
    (sameSupport L p H).Nodup := ((nodup_pairDomain L nd).filter _).filter _

noncomputable def newSamePairs (U:List Triple) (p:Nat→Bool) (e:Triple) :=
  (boundaryPairs e).filter fun (a,b)=>(p a==p b) && !(shadowBool U a b)

theorem sameSupport_add {L:List Nat} (nd:L.Nodup) {U:List Triple} {p:Nat→Bool} {e:Triple} :
    (sameSupport L p (e::U)).length≤(sameSupport L p U).length+(newSamePairs U p e).length := by
  have sub : ∀ x∈sameSupport L p (e::U),x∈sameSupport L p U++newSamePairs U p e := by
    intro x hx
    obtain ⟨a,b⟩:=x
    obtain ⟨ha,hb,⟨c,hc⟩,hcol⟩:=sameSupport_mem.mp hx
    by_cases old:Shadow U a b
    · exact List.mem_append.mpr (Or.inl (sameSupport_mem.mpr ⟨ha,hb,old,hcol⟩))
    · have e0 : canonical a b c=e := (List.mem_cons.mp hc.2).resolve_right (fun h=>old ⟨c,hc.1,h⟩)
      have hbnd : (a,b)∈boundaryPairs e := e0 ▸ pair_to_boundary hc
      have sh : shadowBool U a b=false := by
        cases s:shadowBool U a b
        · rfl
        · exact False.elim (old ((shadowBool_iff U a b).mp s))
      exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hbnd,by simp [hcol,sh]⟩))
  have h := length_le_mem _ _ (sameSupport_nd nd p (e::U)) sub
  simpa only [List.length_append] using h

theorem boundary_nd {H:List Triple} {n:Nat} (W:WellFormed n H) {e:Triple} (he:e∈H) :
    (boundaryPairs e).Nodup := by
  obtain ⟨x,y,z⟩:=e
  obtain ⟨A,B,_⟩:=W.2 _ he
  change x<y at A
  change y<z at B
  have N0:x≠y := by omega
  have N1:x≠z := by omega
  have N2:y≠z := by omega
  simp [boundaryPairs,List.nodup_cons,N0,N1,N2,Ne.symm N0,Ne.symm N1,Ne.symm N2]

@[simp] theorem boundary_len (e:Triple) : (boundaryPairs e).length=6 := by
  obtain ⟨a,b,c⟩:=e
  rfl

theorem newSamePairs_mixed {U:List Triple} {p:Nat→Bool} {e:Triple} (M:mixedFlag p e=true) :
    (newSamePairs U p e).length≤2 := by
  obtain ⟨a,b,c⟩:=e
  have H : (((boundaryPairs (a,b,c)).filter fun (i,j)=>p i==p j).length≤2) := by
    revert M
    cases e0:p a <;> cases e1:p b <;> cases e2:p c <;>
      simp [mixedFlag,boundaryPairs,e0,e1,e2]
  have K : newSamePairs U p (a,b,c) =
    ((boundaryPairs (a,b,c)).filter fun (i,j)=>p i==p j).filter fun (i,j)=>!(shadowBool U i j) := by
    rw [newSamePairs,List.filter_filter]
    congr 1
    funext q
    cases q
    exact Bool.and_comm ..
  rw [K]
  exact Nat.le_trans (List.length_filter_le _ _) H

theorem newSamePairs_shared {H U:List Triple} {n:Nat} {p:Nat→Bool} {e f:Triple}
    (W:WellFormed n H) (he:e∈H) (hf:f∈U) (A:Adj H f e) :
    (newSamePairs U p e).length≤4 := by
  obtain ⟨_,a,b,c,d,V0,V1,E0,E1⟩:=A
  have K:Has U b c a := ⟨(has_rotate V0).1,(canon_rotate a b c).symm ▸ (E0.symm ▸ hf)⟩
  have J:(b,c)∈boundaryPairs e := E1 ▸ pair_to_boundary V1
  have K0:Shadow U b c := ⟨a,K⟩
  have K1:Shadow U c b := shadow_symm K0
  have J':(c,b)∈boundaryPairs e := (canon_swap c b d |>.trans E1) ▸ pair_to_boundary (has_swap V1)
  have ne:(c,b)≠(b,c) := fun v=>K.1.1 (congrArg Prod.snd v)
  let E:=((boundaryPairs e).erase (b,c)).erase (c,b)
  have lenE:E.length=4 := by
    have hv := (List.mem_erase_of_ne ne).mpr J'
    unfold E
    rw [List.length_erase_of_mem hv,List.length_erase_of_mem J,boundary_len]
  have hS : ∀ q∈newSamePairs U p e,q∈E := by
    intro q hh
    obtain ⟨h0,h1⟩:=List.mem_filter.mp hh
    have S0:q≠(b,c) := by
      intro Eq
      subst q
      have e := (shadowBool_iff U b c).mpr K0
      simp [e] at h1
    have S1:q≠(c,b) := by
      intro Eq
      subst q
      have e := (shadowBool_iff U c b).mpr K1
      simp [e] at h1
    exact (List.mem_erase_of_ne S1).mpr ((List.mem_erase_of_ne S0).mpr h0)
  have hn: (newSamePairs U p e).Nodup := (boundary_nd W he).filter _
  exact Nat.le_trans (length_le_mem _ _ hn hS) (by rw [lenE]; exact Nat.le_refl _)

theorem sameSupport_singleton {L:List Nat} (nd:L.Nodup) (p:Nat→Bool) (e:Triple) :
    2*(mixedEdges p [e]).length+(sameSupport L p [e]).length≤6 := by
  have M := sameSupport_add (U:=[]) (p:=p) (e:=e) nd
  have Empty : sameSupport L p []=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨a,b⟩:=a
    obtain ⟨_,_,⟨c,V⟩,_⟩:=sameSupport_mem.mp ha
    exact List.not_mem_nil _ V.2
  rw [Empty,List.length_nil,Nat.zero_add] at M
  cases T:mixedFlag p e
  · have B:=List.length_filter_le (fun (a,b)=>(p a==p b)&& !(shadowBool [] a b)) (boundaryPairs e)
    rw [boundary_len] at B
    change (newSamePairs [] p e).length≤6 at B
    simp [mixedEdges,T]
    omega
  · have B:=newSamePairs_mixed (U:=[]) T
    simp [mixedEdges,T]
    omega

theorem mixed_component_bound {H:List Triple} {n:Nat} {z:Triple} (W:WellFormed n H)
    (hz:z∈H) (p:Nat→Bool) :
    2*(mixedEdges p (comp H z)).length+(sameSupport (List.range n) p (comp H z)).length≤
      4*(comp H z).length+2 := by
  let L:=List.range n
  let Test:=fun U:List Triple=>
    2*(mixedEdges p U).length+(sameSupport L p U).length≤4*U.length+2
  have HB : Test [z] := sameSupport_singleton (List.nodup_range n) p z
  have HS : ∀ U,∀ a∈U,∀ b∈comp H z,b∉U→Adj H a b→Test U→Test (b::U) := by
    intro U a ha b hb _ A IH
    have H0:=sameSupport_add (p:=p) (U:=U) (e:=b) (List.nodup_range n)
    have bH:=reach_end (mem_comp.mp hb)
    change _≤_ at IH
    unfold Test
    rw [List.length_cons]
    cases e:mixedFlag p b
    · have H1:=newSamePairs_shared (p:=p) W bH ha A
      simp only [mixedEdges,List.filter_cons,e,Bool.false_eq_true,if_false,List.length_cons] at IH ⊢
      change (sameSupport L p (b::U)).length≤(sameSupport L p U).length+(newSamePairs U p b).length at H0
      omega
    · have H1:=newSamePairs_mixed (U:=U) e
      simp only [mixedEdges,List.filter_cons,e,if_true,List.length_cons] at IH ⊢
      change (sameSupport L p (b::U)).length≤(sameSupport L p U).length+(newSamePairs U p b).length at H0
      omega
  obtain ⟨U,Un,Um,UX⟩:=component_grow hz W.1 Test HB HS
  have Hlen : U.length=(comp H z).length := by
    have h1 := length_le_mem U (comp H z) Un (fun a h=>(Um a).mp h)
    have h2 := length_le_mem (comp H z) U (W.1.filter _) (fun a h=>(Um a).mpr h)
    omega
  have mEq:(mixedEdges p U).length=(mixedEdges p (comp H z)).length := by
    have X : ∀ a,a∈mixedEdges p U ↔ a∈mixedEdges p (comp H z) := by
      intro a
      simp only [mixedEdges,List.mem_filter,Um a]
    have h1:=length_le_mem (mixedEdges p U) _ (Un.filter _) (fun a h=>(X a).mp h)
    have h2:=length_le_mem (mixedEdges p (comp H z)) _ ((W.1.filter _).filter _) (fun a h=>(X a).mpr h)
    omega
  have sEq:(sameSupport L p U).length=(sameSupport L p (comp H z)).length := by
    have M : ∀ a,a∈sameSupport L p U ↔ a∈sameSupport L p (comp H z) := by
      rintro ⟨a,b⟩
      simp only [sameSupport_mem,Shadow,Has,Um]
    have h1:=length_le_mem (sameSupport L p U) _ (sameSupport_nd (List.nodup_range n) p _) (fun a h=>(M a).mp h)
    have h2:=length_le_mem (sameSupport L p (comp H z)) _ (sameSupport_nd (List.nodup_range n) p _) (fun a h=>(M a).mpr h)
    omega
  unfold Test at UX
  rwa [Hlen,mEq,sEq] at UX

end Hypertree
