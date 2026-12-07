module

public import ReuseRelabel
public import PortHubs

@[expose] public section

namespace Hypertree.Portal.Reuse

def diagPort (s:Bool) (q i:Nat) : PInfo :=
    ⟨s,lab (zt s) i,lab (wt s) i,lab (qt s) q⟩

def diagPorts (K:Nat) : List PInfo :=
  [false,true].flatMap fun s=>(List.range K).flatMap fun a=>
    (List.range (2*K)).map fun i=>diagPort s (K+a) i

theorem mem_diag {K:Nat} {p:PInfo} : p∈diagPorts K ↔
    ∃ s q i,K≤q ∧ q<2*K ∧ i<2*K ∧ p=diagPort s q i := by
  constructor
  · intro h
    simp only [diagPorts,List.mem_flatMap,List.mem_map] at h
    obtain ⟨s,_,a,ha,i,hi,rfl⟩:=h
    have A:=List.mem_range.mp ha
    exact ⟨s,K+a,i,by omega,by omega,List.mem_range.mp hi,rfl⟩
  · rintro ⟨s,q,i,Q0,Q1,I,rfl⟩
    simp only [diagPorts,List.mem_flatMap,List.mem_map,List.mem_range]
    refine ⟨s,by cases s <;> decide,q-K,by omega,i,I,?_⟩
    rw [show K+(q-K)=q by omega]

def diagCell (K z w:Nat) : Prop :=
  (∃ s t i j,s≠t ∧ i<2*K ∧ j<2*K ∧ z=lab (zt s) i ∧ w=lab (wt t) j) ∨
  (∃ p∈diagPorts K,p.z=z ∧ p.w=w)

theorem diag_tags {K:Nat} {p:PInfo} (P:p∈diagPorts K) :
    labTag p.z=zt p.s ∧ labTag p.w=wt p.s ∧ labTag p.q=qt p.s := by
  obtain ⟨s,q,i,_,_,_,rfl⟩:=mem_diag.mp P
  exact ⟨lab_tag (zt_lt _),lab_tag (wt_lt _),lab_tag (qt_lt _)⟩

theorem diag_cell_tags {K z w:Nat} (C:diagCell K z w) :
    (∃ s,labTag z=zt s) ∧ (∃ s,labTag w=wt s) := by
  obtain ⟨s,t,i,j,_,_,_,rfl,rfl⟩|⟨p,P,rfl,rfl⟩:=C
  · exact ⟨⟨_,lab_tag (zt_lt _)⟩,⟨_,lab_tag (wt_lt _)⟩⟩
  · have T:=diag_tags P
    exact ⟨⟨_,T.1⟩,⟨_,T.2.1⟩⟩

theorem diag_port_match {K:Nat} {p u:PInfo} (P:p∈diagPorts K) (U:u∈diagPorts K)
    (Q:p.q=u.q) (E:p.z=u.z ∨ p.w=u.w) : p=u := by
  obtain ⟨s,q,i,_,_,_,rfl⟩:=mem_diag.mp P
  obtain ⟨t,r,j,_,_,_,rfl⟩:=mem_diag.mp U
  obtain ⟨rfl,rfl⟩:=qcoord Q
  have h:i=j := E.elim (fun h=>(zcoord h).2) (fun h=>(wcoord h).2)
  rw [h]

theorem diag_induced {K:Nat} {p u:PInfo} (P:p∈diagPorts K) (U:u∈diagPorts K)
    (Q:p.q=u.q) (N:p≠u) : ¬diagCell K p.z u.w := by
  obtain ⟨s,q,i,_,_,_,rfl⟩:=mem_diag.mp P
  obtain ⟨t,r,j,_,_,_,rfl⟩:=mem_diag.mp U
  obtain ⟨rfl,rfl⟩:=qcoord Q
  intro C
  obtain ⟨a,b,i',j',S,_,_,X,Y⟩|⟨d,D,X,Y⟩:=C
  · exact S ((zcoord X).1.symm.trans (wcoord Y).1)
  · obtain ⟨t,b,l,_,_,_,rfl⟩:=mem_diag.mp D
    have e:i=j := (zcoord X).2.symm.trans (wcoord Y).2
    exact N (by rw [e])

def diagHubPort (K:Nat) (s:Bool) (i:Nat) (f:Bool) :=
  diagPort s (K+i/K) (2*(i%K)+bit f)

def diagHub (K:Nat) (s:Bool) (i:Nat) : HInfo :=
  ⟨s,hubIndex s i,lab (ot s false) (hubIndex s i),lab (ot s true) (hubIndex s i),
    diagHubPort K s i false,diagHubPort K s i true⟩

def diagHubs (K r:Nat) : List HInfo :=
  [false,true].flatMap fun s=>(List.range r).map fun i=>diagHub K s i

theorem diag_hub_mem {K r:Nat} {h:HInfo} : h∈diagHubs K r ↔
    ∃ s i,i<r ∧ h=diagHub K s i := by
  constructor
  · intro hm
    simp only [diagHubs,List.mem_flatMap,List.mem_map] at hm
    obtain ⟨s,_,i,hi,rfl⟩:=hm
    exact ⟨s,i,List.mem_range.mp hi,rfl⟩
  · rintro ⟨s,i,hi,rfl⟩
    exact List.mem_flatMap.mpr ⟨s,by cases s <;> decide,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

theorem diag_port_mem {K i:Nat} {s f:Bool} (K0:0<K) (hi:i<K*K) :
    diagHubPort K s i f∈diagPorts K := by
  have h : i/K<K := (Nat.div_lt_iff_lt_mul K0).mpr hi
  have z:=Nat.mod_lt i K0
  have bf:=bit_lt f
  exact mem_diag.mpr ⟨s,K+i/K,2*(i%K)+bit f,Nat.le_add_right _ _,by omega,by omega,rfl⟩

theorem diag_port_unique {K i j:Nat} {s t f g:Bool}
    (H:diagHubPort K s i f=diagHubPort K t j g) : s=t ∧ i=j ∧ f=g := by
  have Q:lab (qt s) (K+i/K)=lab (qt t) (K+j/K) := congrArg PInfo.q H
  have W:lab (wt s) (2*(i%K)+bit f)=lab (wt t) (2*(j%K)+bit g) := congrArg PInfo.w H
  obtain ⟨rfl,Q⟩:=qcoord Q
  have W0:2*(i%K)+bit f=2*(j%K)+bit g := (wcoord W).2
  have E : i%K=j%K ∧ f=g := by
    cases f <;> cases g <;> simp [bit] at W0 ⊢ <;> omega
  have Q0:i/K=j/K := by omega
  have eqN : i=j := by
    rw [←Nat.div_add_mod i K,←Nat.div_add_mod j K,Q0,E.1]
  exact ⟨rfl,eqN,E.2⟩

def diagGeom (K r:Nat) (K0:0<K) (B:r≤K*K) : Geometry where
  tag:=labTag
  owner:=labID
  apex:=6
  apex_tag:=by decide
  cell:=diagCell K
  ports:=diagPorts K
  hubs:=diagHubs K r
  cell_tag:=fun _ _ H=>diag_cell_tags H
  port_tag:=fun _ hp=>diag_tags hp
  hub_tag:=by
    intro h hh
    obtain ⟨s,i,_,rfl⟩:=diag_hub_mem.mp hh
    exact ⟨lab_tag (ot_lt _ _),lab_tag (ot_lt _ _)⟩
  matchZ:=fun _ hp _ hu hz hq=>diag_port_match hp hu hq (Or.inl hz)
  matchW:=fun _ hp _ hu hw hq=>diag_port_match hp hu hq (Or.inr hw)
  induced:=fun _ hp _ hu _ hq hn=>diag_induced hp hu hq hn
  hub_port:=by
    intro h hh f
    obtain ⟨s,i,hi,rfl⟩:=diag_hub_mem.mp hh
    cases f <;> exact ⟨diag_port_mem K0 (Nat.lt_of_lt_of_le hi B),rfl,rfl⟩
  hubOwner:=by
    intro h hh f
    obtain ⟨s,i,_,rfl⟩:=diag_hub_mem.mp hh
    cases f <;> exact lab_id (ot_lt _ _)
  id_unique:=by
    intro h hh h' hh' E
    obtain ⟨s,i,_,rfl⟩:=diag_hub_mem.mp hh
    obtain ⟨t,k,_,rfl⟩:=diag_hub_mem.mp hh'
    obtain ⟨rfl,rfl⟩:=hub_index_eq E
    rfl
  port_unique:=by
    intro h hh h' hh' f g E
    obtain ⟨s,i,_,rfl⟩:=diag_hub_mem.mp hh
    obtain ⟨t,k,_,rfl⟩:=diag_hub_mem.mp hh'
    have a:(diagHub K s i).p f=diagHubPort K s i f := by cases f <;> rfl
    have b:(diagHub K t k).p g=diagHubPort K t k g := by cases g <;> rfl
    rw [a,b] at E
    obtain ⟨rfl,rfl,rfl⟩:=diag_port_unique E
    exact ⟨rfl,rfl⟩
  both_z:=by
    intro h hh E
    obtain ⟨s,i,hi,rfl⟩:=diag_hub_mem.mp hh
    have X : 2*(i%K)+bit false=2*(i%K)+bit true := (zcoord E).2
    simp [bit] at X
  both_w:=by
    intro h hh E
    obtain ⟨s,i,hi,rfl⟩:=diag_hub_mem.mp hh
    have X : 2*(i%K)+bit false=2*(i%K)+bit true := (wcoord E).2
    simp [bit] at X

theorem diagGeom_full {K r:Nat} (K0:0<K) (B:r≤K*K) : FullCross (diagGeom K r K0 B) := by
  intro p hp q hq h
  obtain ⟨s,a,i,_,_,hi,rfl⟩:=mem_diag.mp hp
  obtain ⟨t,b,j,_,_,hj,rfl⟩:=mem_diag.mp hq
  exact Or.inl ⟨s,t,i,j,h,hi,hj,rfl,rfl⟩

theorem diagGeom_own {K r:Nat} (K0:0<K) (B:r≤K*K) : IncludesOwn (diagGeom K r K0 B) :=
  fun p P=>Or.inr ⟨p,P,rfl,rfl⟩

end Hypertree.Portal.Reuse
