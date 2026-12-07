module

public import DenseDeck

@[expose] public section

namespace Hypertree.Portal

def fanIndices : Nat→List (Nat×Nat×Bool)
  | 0=>[]
  | r+1=>fanIndices r++(List.range r).flatMap (fun i=>[(i,r,false),(i,r,true)])

theorem fan_index_mem {r i k:Nat} {f:Bool} (H:i<k) (K:k<r) :
    (i,k,f)∈fanIndices r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases E:k=r
    · subst k
      apply List.mem_append.mpr
      exact Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr H,by cases f <;> simp⟩)
    · exact List.mem_append.mpr (Or.inl (ih (by omega)))

theorem flatmap_const_length {α β:Type} (l:List α) (F:α→List β) (k:Nat)
    (h:∀ a∈l,(F a).length=k) : (l.flatMap F).length=l.length*k := by
  induction l with
  | nil => simp
  | cons a L ih =>
    have ha:=h a (List.mem_cons_self)
    have hs:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    rw [List.flatMap_cons,List.length_append,List.length_cons,ha,hs,Nat.succ_mul,Nat.add_comm]

theorem fan_index_length (r:Nat) : (fanIndices r).length+r=r*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change ((fanIndices r)++(List.range r).flatMap (fun i=>[(i,r,false),(i,r,true)])).length+r+1=(r+1)*(r+1)
    have T:=flatmap_const_length (List.range r) (fun i=>[(i,r,false),(i,r,true)]) 2 (fun _ _=>rfl)
    rw [List.length_append,T,List.length_range]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

noncomputable def candidateCross (j r e:Nat) : List Triple :=
  [false,true].flatMap fun s=>
    (List.range (3*deckWidth j)).flatMap fun a=>
      (List.range (3*deckWidth j)).map fun b=>
        (DeckLabel j r e 6,DeckLabel j r e (lab (zt s) a),DeckLabel j r e (lab (wt (!s)) b))

noncomputable def candidatePort (j r e:Nat) : List Triple :=
  (deckPorts (j+1)).flatMap fun a=>
    let p:=mapPort (DeckLabel j r e) a
    [(DeckLabel j r e 6,p.z,p.w),(p.z,p.w,p.q)]

noncomputable def candidateHub (j r e:Nat) (B:r≤deckWidth j*deckSize j) : List Triple :=
  (denseDeck j r e B).hubs.flatMap fun h=>
    [(iface h.p0,h.p0.q,h.a),(iface h.p1,h.p1.q,h.b),(h.p0.q,h.a,h.b)]

noncomputable def candidateFan (j r e:Nat) : List Triple :=
  [false,true].flatMap fun s=>(fanIndices r).map fun (i,k,f)=>
    let h:=DeckHub j r e s i
    let t:=DeckHub j r e s k
    (h.a,h.b,t.x f)

noncomputable def candidates (j r e:Nat) (B:r≤deckWidth j*deckSize j) : List Triple :=
  candidateCross j r e++candidatePort j r e++candidateHub j r e B++candidateFan j r e

theorem template_in_candidates {j r e k:Nat} (B:r≤deckWidth j*deckSize j) {t:Triple}
    (H:Temp (denseDeck j r e B) k t) : t∈candidates j r e B := by
  unfold candidates
  simp only [List.mem_append]
  cases H with
  | backbone s t hc hz hw =>
    obtain ⟨a,b,hab,rfl,rfl⟩:= (denseDeck_cell_mem B).mp hc
    obtain ⟨s0,t0,i,l,st,hi,hl,rfl,rfl⟩|⟨p,hp,rfl,rfl⟩:=hab
    · have Q:t0=(!s0) := by cases t0 <;> cases s0 <;> simp_all
      subst t0
      exact Or.inl (Or.inl (Or.inl (List.mem_flatMap.mpr ⟨s0,by cases s0 <;> decide,
        List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
          ⟨l,List.mem_range.mpr hl,rfl⟩⟩⟩)))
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

noncomputable def skeleton (j r e:Nat) (B:r≤deckWidth j*deckSize j) : List Triple := by
  classical
  exact uniqueList (((candidates j r e B).map tripleCanon).filter
    (fun c=>decide (IsTemplate (denseDeck j r e B) c)))

theorem skeleton_mem {j r e:Nat} {c:Triple} (B:r≤deckWidth j*deckSize j) :
    c∈skeleton j r e B ↔ IsTemplate (denseDeck j r e B) c := by
  classical
  simp only [skeleton,uniqueList_mem,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  · rintro ⟨k,t,h,rfl⟩
    exact ⟨List.mem_map.mpr ⟨t,template_in_candidates B h,rfl⟩,k,t,h,rfl⟩

theorem skeleton_contains {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    Contains (denseDeck j r e B) (skeleton j r e B) :=
  fun k t ht=>(skeleton_mem B).mpr ⟨k,t,ht,rfl⟩

theorem skeleton_realizes {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    Realizes (denseDeck j r e B) (skeleton j r e B) :=
  fun _ h=>(skeleton_mem B).mp h

theorem skeleton_cycleFree {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    CycleFree (skeleton j r e B) := network_cycleFree (skeleton_realizes B)

theorem skeleton_wf {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    WellFormed (4*r+PortalCount j e) (skeleton j r e B) := by
  constructor
  · exact uniqueList_nodup _
  · intro c hc
    obtain ⟨k,t,ht,rfl⟩:=(skeleton_mem B).mp hc
    obtain ⟨b1,b2,b3⟩:=denseDeck_template_bounds B ht
    obtain ⟨a,b,c,T,h1,h2,h3⟩:=canon_gives_sorted (template_distinct ht) b1 b2 b3
    simp only [tripleCanon,T]
    exact ⟨h1,h2,h3⟩

theorem skeleton_old_sealed {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    OldSealed (4*r) (skeleton j r e B) := by
  intro a b c A B0 C M
  obtain ⟨h,hh,f,rfl⟩:=denseDeck_old_covers (e:=e) B (by omega : a<4*r)
  obtain ⟨k,hk,g,rfl⟩:=denseDeck_old_covers (e:=e) B (by omega : b<4*r)
  obtain ⟨l,hl,u,rfl⟩:=denseDeck_old_covers (e:=e) B C
  have E:=canon_sorted A B0
  exact old_triples_close (skeleton_contains B) (denseDeck_full B) (denseDeck_own B)
    hh hk hl f g u ⟨by omega,by omega,by omega⟩ (E.symm ▸ M)

theorem candidateCross_length (j r e:Nat) :
    (candidateCross j r e).length=2*((3*deckWidth j)*(3*deckWidth j)) := by
  unfold candidateCross
  rw [flatmap_const_length (k:=(3*deckWidth j)*(3*deckWidth j)) _ _ _]
  · rfl
  · intro s _
    rw [flatmap_const_length (k:=3*deckWidth j) _ _ _]
    · simp
    · intros; simp

theorem deck_ports_length (j:Nat) : (deckPorts j).length=2*(3^j*(ternaryDigits j).length) := by
  unfold deckPorts
  rw [flatmap_const_length (k:=3^j*(ternaryDigits j).length) _ _ _]
  · rfl
  · intro s _
    rw [flatmap_const_length (k:=(ternaryDigits j).length) _ _ _]
    · simp
    · intros; simp

theorem candidatePort_length (j r e:Nat) :
    (candidatePort j r e).length=(deckPorts (j+1)).length*2 := by
  unfold candidatePort
  exact flatmap_const_length _ _ _ (fun _ _=>rfl)

theorem candidateHub_length {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    (candidateHub j r e B).length=2*r*3 := by
  unfold candidateHub
  have T:=flatmap_const_length (denseDeck j r e B).hubs
    (fun h=>[(iface h.p0,h.p0.q,h.a),(iface h.p1,h.p1.q,h.b),(h.p0.q,h.a,h.b)]) 3 (fun _ _=>rfl)
  rw [T]
  congr 1
  change ((deckHubs j r).map _).length=2*r
  rw [List.length_map]
  unfold deckHubs
  rw [flatmap_const_length (k:=r) _ _ _]
  · rfl
  · intros; simp

theorem candidateFan_length (j r e:Nat) : (candidateFan j r e).length≤2*r*r := by
  unfold candidateFan
  rw [flatmap_const_length (k:=(fanIndices r).length) _ _ (by intros; simp)]
  change 2*(fanIndices r).length≤2*r*r
  rw [Nat.mul_assoc]
  have hh:=fan_index_length r
  omega

theorem skeleton_size {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    (skeleton j r e B).length≤
      2*r*r+2*((3*deckWidth j)*(3*deckWidth j))+(deckPorts (j+1)).length*2+2*r*3 := by
  classical
  unfold skeleton
  apply Nat.le_trans (uniqueList_length _)
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_map]
  unfold candidates
  simp only [List.length_append,candidateCross_length,candidatePort_length,candidateHub_length]
  have L:=candidateFan_length j r e
  omega

end Hypertree.Portal
