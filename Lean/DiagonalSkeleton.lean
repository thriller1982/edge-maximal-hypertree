module

public import DiagonalDense

@[expose] public section

namespace Hypertree.Portal.Reuse

noncomputable def candidateCross (X:DiagWidth) (r e:Nat) : List Triple :=
  [false,true].flatMap fun s=>
    (List.range (3*(width X))).flatMap fun a=>
      (List.range (3*(width X))).map fun b=>
        (DeckLabel X r e 6,DeckLabel X r e (lab (zt s) a),DeckLabel X r e (lab (wt (!s)) b))

noncomputable def candidatePort (X:DiagWidth) (r e:Nat) : List Triple :=
  (diagPorts (width X)).flatMap fun a=>
    let p:=mapPort (DeckLabel X r e) a
    [(DeckLabel X r e 6,p.z,p.w),(p.z,p.w,p.q)]

noncomputable def candidateHub (X:DiagWidth) (r e:Nat) (B:r≤(width X)*(width X)) : List Triple :=
  (denseDeck X r e B).hubs.flatMap fun h=>
    [(iface h.p0,h.p0.q,h.a),(iface h.p1,h.p1.q,h.b),(h.p0.q,h.a,h.b)]

noncomputable def candidateFan (X:DiagWidth) (r e:Nat) : List Triple :=
  [false,true].flatMap fun s=>(fanIndices r).map fun (i,k,f)=>
    let h:=DeckHub X r e s i
    let t:=DeckHub X r e s k
    (h.a,h.b,t.x f)

noncomputable def candidates (X:DiagWidth) (r e:Nat) (B:r≤(width X)*(width X)) : List Triple :=
  candidateCross X r e++candidatePort X r e++candidateHub X r e B++candidateFan X r e

theorem template_in_candidates {X:DiagWidth} {r e k:Nat} (B:r≤(width X)*(width X)) {t:Triple}
    (H:Temp (denseDeck X r e B) k t) : t∈candidates X r e B := by
  unfold candidates
  simp only [List.mem_append]
  cases H with
  | backbone s t hc hz hw =>
    obtain ⟨a,b,hab,rfl,rfl⟩:= (denseDeck_cell_mem B).mp hc
    obtain ⟨s0,t0,i,l,st,hi,hl,rfl,rfl⟩|⟨p,hp,rfl,rfl⟩:=hab
    · have Q:t0=(!s0) := by cases t0 <;> cases s0 <;> simp_all
      subst t0
      exact Or.inl (Or.inl (Or.inl (List.mem_flatMap.mpr ⟨s0,by cases s0 <;> decide,
        List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr
          ⟨l,List.mem_range.mpr (by omega),rfl⟩⟩⟩)))
    · exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩)))
  | port p hp =>
    obtain ⟨u,hu,rfl⟩:=(denseDeck_port_mem B).mp hp
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨u,hu,
      List.mem_cons_of_mem _ (List.mem_cons_self)⟩)))
  | entrance h f hh =>
    apply Or.inl
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨h,hh,?_⟩
    cases f
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_self)
  | center h hh =>
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨h,hh,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))⟩))
  | leaf h k f hh hk same LT =>
    obtain ⟨s,i,hi,rfl⟩:=(denseDeck_hub_mem B).mp hh
    obtain ⟨t,jj,hj,rfl⟩:=(denseDeck_hub_mem B).mp hk
    have _:s=t := same
    subst t
    have H : hubIndex s i<hubIndex s jj := LT
    have L:i<jj := by unfold hubIndex at H; omega
    exact Or.inr (List.mem_flatMap.mpr ⟨s,by cases s <;> decide,
      List.mem_map.mpr ⟨(i,jj,f),fan_index_mem L hj,rfl⟩⟩)

def IsTemplate (G:Geometry) (c:Triple) : Prop :=
  ∃ k t, Temp G k t ∧ c=tripleCanon t

noncomputable def skeleton (X:DiagWidth) (r e:Nat) (B:r≤(width X)*(width X)) : List Triple := by
  classical
  exact uniqueList (((candidates X r e B).map tripleCanon).filter
    (fun c=>decide (IsTemplate (denseDeck X r e B) c)))

theorem skeleton_mem {X:DiagWidth} {r e:Nat} {c:Triple} (B:r≤(width X)*(width X)) :
    c∈skeleton X r e B ↔ IsTemplate (denseDeck X r e B) c := by
  classical
  simp only [skeleton,uniqueList_mem,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  · rintro ⟨k,t,h,rfl⟩
    exact ⟨List.mem_map.mpr ⟨t,template_in_candidates B h,rfl⟩,k,t,h,rfl⟩

theorem skeleton_contains {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    Contains (denseDeck X r e B) (skeleton X r e B) :=
  fun k t ht=>(skeleton_mem B).mpr ⟨k,t,ht,rfl⟩

theorem skeleton_realizes {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    Realizes (denseDeck X r e B) (skeleton X r e B) :=
  fun _ h=>(skeleton_mem B).mp h

theorem skeleton_cycleFree {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    CycleFree (skeleton X r e B) := network_cycleFree (skeleton_realizes B)

theorem skeleton_wf {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    WellFormed (4*r+PortalCount X e) (skeleton X r e B) := by
  constructor
  · exact uniqueList_nodup _
  · intro c hc
    obtain ⟨k,t,ht,rfl⟩:=(skeleton_mem B).mp hc
    obtain ⟨b1,b2,b3⟩:=denseDeck_template_bounds B ht
    obtain ⟨a,b,c,T,h1,h2,h3⟩:=canon_gives_sorted (template_distinct ht) b1 b2 b3
    simp only [tripleCanon,T]
    exact ⟨h1,h2,h3⟩

theorem skeleton_old_sealed {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    OldSealed (4*r) (skeleton X r e B) := by
  intro a b c A B0 C M
  obtain ⟨h,hh,f,rfl⟩:=denseDeck_old_covers (e:=e) B (by omega : a<4*r)
  obtain ⟨k,hk,g,rfl⟩:=denseDeck_old_covers (e:=e) B (by omega : b<4*r)
  obtain ⟨l,hl,u,rfl⟩:=denseDeck_old_covers (e:=e) B C
  have E:=canon_sorted A B0
  exact old_triples_close (skeleton_contains B) (denseDeck_full B) (denseDeck_own B)
    hh hk hl f g u ⟨by omega,by omega,by omega⟩ (E.symm ▸ M)

theorem candidateCross_length (X:DiagWidth) (r e:Nat) :
    (candidateCross X r e).length=2*((3*(width X))*(3*(width X))) := by
  unfold candidateCross
  rw [flatmap_const_length (k:=(3*(width X))*(3*(width X))) _ _ _]
  · rfl
  · intro s _
    rw [flatmap_const_length (k:=3*(width X)) _ _ _]
    · simp
    · intros; simp

theorem deck_ports_length (X:DiagWidth) : (diagPorts (width X)).length=2*((width X)*(2*(width X))) := by
  unfold diagPorts
  rw [flatmap_const_length (k:=(width X)*(2*(width X))) _ _ _]
  · rfl
  · intro s _
    rw [flatmap_const_length (k:=2*(width X)) _ _ _]
    · simp
    · intros; simp

theorem candidatePort_length (X:DiagWidth) (r e:Nat) :
    (candidatePort X r e).length=(diagPorts (width X)).length*2 := by
  unfold candidatePort
  exact flatmap_const_length _ _ _ (fun _ _=>rfl)

theorem candidateHub_length {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    (candidateHub X r e B).length=2*r*3 := by
  unfold candidateHub
  have T:=flatmap_const_length (denseDeck X r e B).hubs
    (fun h=>[(iface h.p0,h.p0.q,h.a),(iface h.p1,h.p1.q,h.b),(h.p0.q,h.a,h.b)]) 3 (fun _ _=>rfl)
  rw [T]
  congr 1
  change ((diagHubs (width X) r).map _).length=2*r
  rw [List.length_map]
  unfold diagHubs
  rw [flatmap_const_length (k:=r) _ _ _]
  · rfl
  · intros; simp

theorem candidateFan_length (X:DiagWidth) (r e:Nat) : (candidateFan X r e).length≤2*r*r := by
  unfold candidateFan
  rw [flatmap_const_length (k:=(fanIndices r).length) _ _ (by intros; simp)]
  change 2*(fanIndices r).length≤2*r*r
  rw [Nat.mul_assoc]
  have hh:=fan_index_length r
  omega

theorem skeleton_size {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    (skeleton X r e B).length≤
      2*r*r+2*((3*(width X))*(3*(width X)))+(diagPorts (width X)).length*2+2*r*3 := by
  classical
  unfold skeleton
  apply Nat.le_trans (uniqueList_length _)
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_map]
  unfold candidates
  simp only [List.length_append,candidateCross_length,candidatePort_length,candidateHub_length]
  have L:=candidateFan_length X r e
  omega


end Hypertree.Portal.Reuse
