module

public import PortReach

@[expose] public section

namespace Hypertree.Portal

noncomputable def rank (V:List Nat) (x:Nat) : Nat := by
  classical
  exact if h : ∃ i, V[i]?=some x then Classical.choose h else V.length+x

def unrank (V:List Nat) (x:Nat) := if x<V.length then V[x]?.getD 0 else x-V.length

theorem rank_present {V:List Nat} {x:Nat} (h:x∈V) :
    V[rank V x]?=some x := by
  classical
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem h
  have e:∃ i,V[i]?=some x := ⟨i,List.getElem?_eq_some_iff.mpr ⟨hi,he⟩⟩
  unfold rank
  rw [dite_eq_left e]
  exact Classical.choose_spec e

theorem rank_bound {V:List Nat} {x:Nat} (h:x∈V) :
    rank V x<V.length := by
  obtain ⟨v,_⟩:=List.getElem?_eq_some_iff.mp (rank_present h)
  exact v

theorem unrank_rank (V:List Nat) (x:Nat) : unrank V (rank V x)=x := by
  classical
  by_cases h:x∈V
  · rw [unrank, ite_eq_left (rank_bound h), rank_present h]
    rfl
  · have no : ¬∃ i:Nat,V[i]?=some x := by
      rintro ⟨i,hi⟩
      obtain ⟨hl,he⟩:=List.getElem?_eq_some_iff.mp hi
      exact h (he ▸ List.getElem_mem hl)
    simp [rank,no,unrank,show ¬ V.length+x<V.length by omega]
    
theorem rank_injective (V:List Nat) {x y:Nat} (H:rank V x=rank V y) : x=y :=
  (unrank_rank V x).symm.trans ((congrArg (unrank V) H).trans (unrank_rank V y))

theorem rank_eq_of_get {V:List Nat} (nd:V.Nodup) {i x:Nat} (hi:i<V.length) (hx:V[i]=x) :
    rank V x=i := by
  have H:x∈V := hx ▸ List.getElem_mem hi
  obtain ⟨ht,he⟩:=List.getElem?_eq_some_iff.mp (rank_present H)
  exact list_index_unique nd ht hi (he.trans hx.symm)


def mapPort (f:Nat→Nat) (p:PInfo) : PInfo := ⟨p.s,f p.z,f p.w,f p.q⟩
def mapHub (f:Nat→Nat) (h:HInfo) : HInfo :=
  ⟨h.s,h.id,f h.a,f h.b,mapPort f h.p0,mapPort f h.p1⟩

theorem map_port_cast (F:Nat→Nat) (h:HInfo) (b:Bool) :
    (mapHub F h).p b=mapPort F (h.p b) := by cases b <;> rfl

theorem map_hub_cast (F:Nat→Nat) (h:HInfo) (b:Bool) :
    (mapHub F h).x b=F (h.x b) := by cases b <;> rfl

theorem unmap_port {F U:Nat→Nat} (I:∀ x,U (F x)=x) (p:PInfo) :
    mapPort U (mapPort F p)=p := by cases p; simp [mapPort,I]

theorem unmap_hub {F U:Nat→Nat} (I:∀ x,U (F x)=x) (h:HInfo) :
    mapHub U (mapHub F h)=h := by cases h; simp [mapHub,I,unmap_port I]

theorem map_port_inj {F U:Nat→Nat} (I:∀ x,U (F x)=x) {p q:PInfo}
    (H:mapPort F p=mapPort F q) : p=q := by
  simpa only [unmap_port I] using congrArg (mapPort U) H

noncomputable def mapGeometry (G:Geometry) (F U:Nat→Nat) (I:∀ x,U (F x)=x) : Geometry where
  tag:=G.tag∘U
  owner:=G.owner∘U
  apex:=F G.apex
  apex_tag:=by simp [I,G.apex_tag]
  cell:=fun z w=>∃ a b,G.cell a b ∧ F a=z ∧ F b=w
  ports:=G.ports.map (mapPort F)
  hubs:=G.hubs.map (mapHub F)
  cell_tag:=by
    rintro _ _ ⟨a,b,h,rfl,rfl⟩
    simpa [I] using G.cell_tag a b h
  port_tag:=by
    intro p hp
    obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
    simpa [mapPort,I] using G.port_tag p hp0
  hub_tag:=by
    intro h hh
    obtain ⟨h,hh0,rfl⟩ := List.mem_map.mp hh
    simpa [mapHub,I] using G.hub_tag h hh0
  match0:=by
    intro p hp q hq a b
    obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq0,rfl⟩ := List.mem_map.mp hq
    have x := congrArg U a
    have y := congrArg U b
    simp [mapPort,I] at x y
    exact congrArg (mapPort F) (G.match0 p hp0 q hq0 x y)
  matchZ:=by
    intro p hp q hq a b
    obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq0,rfl⟩ := List.mem_map.mp hq
    have x := congrArg U a
    have y := congrArg U b
    simp [mapPort,I] at x y
    exact congrArg (mapPort F) (G.matchZ p hp0 q hq0 x y)
  matchW:=by
    intro p hp q hq a b
    obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq0,rfl⟩ := List.mem_map.mp hq
    have x := congrArg U a
    have y := congrArg U b
    simp [mapPort,I] at x y
    exact congrArg (mapPort F) (G.matchW p hp0 q hq0 x y)
  induced:=by
    intro p hp q hq S Q N
    obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq0,rfl⟩ := List.mem_map.mp hq
    have pq := congrArg U Q
    simp [mapPort,I] at pq
    rintro ⟨a,b,H,Z,W⟩
    have hZ := congrArg U Z
    have hW := congrArg U W
    simp [mapPort,I] at hZ hW
    subst a
    subst b
    exact G.induced p hp0 q hq0 S pq (fun e=>N (congrArg (mapPort F) e)) H
  hub_port:=by
    intro h hh b
    obtain ⟨h,hh0,rfl⟩ := List.mem_map.mp hh
    obtain ⟨e,s,q⟩ := G.hub_port h hh0 b
    rw [map_port_cast]
    exact ⟨List.mem_map.mpr ⟨_,e,rfl⟩,s,congrArg F q⟩
  hubOwner:=by
    intro h hh b
    obtain ⟨h,hh0,rfl⟩ := List.mem_map.mp hh
    rw [map_hub_cast]
    change G.owner (U (F (h.x b)))=h.id
    rw [I]
    exact G.hubOwner h hh0 b
  id_unique:=by
    intro h hh k hk B
    obtain ⟨h,hh0,rfl⟩ := List.mem_map.mp hh
    obtain ⟨k,hk0,rfl⟩ := List.mem_map.mp hk
    exact congrArg (mapHub F) (G.id_unique h hh0 k hk0 B)
  port_unique:=by
    intro h hh k hk a b E
    obtain ⟨h,hh0,rfl⟩ := List.mem_map.mp hh
    obtain ⟨k,hk0,rfl⟩ := List.mem_map.mp hk
    rw [map_port_cast,map_port_cast] at E
    obtain ⟨E1,E2⟩:=G.port_unique h hh0 k hk0 a b (map_port_inj I E)
    exact ⟨congrArg (mapHub F) E1,E2⟩
  both_z:=by
    intro h hh E
    obtain ⟨h,hh0,rfl⟩ := List.mem_map.mp hh
    have H:=congrArg U E
    exact G.both_z h hh0 (by simpa [mapHub,mapPort,I] using H)
  both_w:=by
    intro h hh E
    obtain ⟨h,hh0,rfl⟩ := List.mem_map.mp hh
    have H:=congrArg U E
    exact G.both_w h hh0 (by simpa [mapHub,mapPort,I] using H)

theorem cross_map {G:Geometry} {F U:Nat→Nat} (I:∀ x,U (F x)=x) (H:FullCross G) :
    FullCross (mapGeometry G F U I) := by
  intro p hp q hq S
  obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,hq0,rfl⟩ := List.mem_map.mp hq
  exact ⟨p.z,q.w,H p hp0 q hq0 S,rfl,rfl⟩

theorem own_map {G:Geometry} {F U:Nat→Nat} (I:∀ x,U (F x)=x) (H:IncludesOwn G) :
    IncludesOwn (mapGeometry G F U I) := by
  intro p hp
  obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
  exact ⟨p.z,p.w,H p hp0,rfl,rfl⟩

end Hypertree.Portal
