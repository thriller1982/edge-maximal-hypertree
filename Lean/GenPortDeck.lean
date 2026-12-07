module

public import GenDigits

@[expose] public section

namespace Hypertree.Portal.APSupply

def deckPorts (X:APSet) : List PInfo :=
  [false,true].flatMap fun s=>(List.range (deckWidth X)).flatMap fun q=>
    (expandedDigits X).map fun d=>deckPort s (deckWidth X+q) d

theorem mem_deck {X:APSet} {p:PInfo} : p∈deckPorts X ↔
    ∃ s q d, deckWidth X≤q ∧ q<2*deckWidth X ∧ d∈expandedDigits X ∧ p=deckPort s q d := by
  constructor
  · intro hm
    simp only [deckPorts,List.mem_flatMap,List.mem_map] at hm
    obtain ⟨s,_,t,ht,d,hd,rfl⟩:=hm
    have ht':t<deckWidth X := List.mem_range.mp ht
    exact ⟨s,deckWidth X+t,d,by omega,by omega,hd,rfl⟩
  · rintro ⟨s,q,d,hq,hq',hd,rfl⟩
    simp only [deckPorts,List.mem_flatMap,List.mem_map]
    refine ⟨s,by cases s <;> decide,q-deckWidth X,List.mem_range.mpr (by omega),d,hd,?_⟩
    have he : deckWidth X+(q-deckWidth X)=q := by omega
    rw [he]

def deckCell (X:APSet) (z w:Nat) : Prop :=
  (∃ s t a b, s≠t ∧ a<3*deckWidth X ∧ b<3*deckWidth X ∧ z=lab (zt s) a ∧ w=lab (wt t) b) ∨
  (∃ p∈deckPorts X,p.z=z ∧ p.w=w)

theorem deck_port_tag {X:APSet} {p:PInfo} (hp:p∈deckPorts X) :
    labTag p.z=zt p.s ∧ labTag p.w=wt p.s ∧ labTag p.q=qt p.s := by
  obtain ⟨s,q,d,_,_,_,rfl⟩:=mem_deck.mp hp
  exact ⟨lab_tag (zt_lt _),lab_tag (wt_lt _),lab_tag (qt_lt _)⟩

theorem deck_cell_tag {X:APSet} {z w:Nat} (h:deckCell X z w) :
    (∃ s, labTag z=zt s) ∧ (∃ s, labTag w=wt s) := by
  obtain ⟨s,t,a,b,_,_,_,rfl,rfl⟩|⟨p,hp,rfl,rfl⟩:=h
  · exact ⟨⟨s,lab_tag (zt_lt _)⟩,⟨t,lab_tag (wt_lt _)⟩⟩
  · have h:=deck_port_tag hp
    exact ⟨⟨_,h.1⟩,⟨_,h.2.1⟩⟩

theorem zcoord {s t:Bool} {a b:Nat} (h:lab (zt s) a=lab (zt t) b) : s=t ∧ a=b := by
  have t1 := congrArg labTag h
  have t2 := congrArg labID h
  rw [lab_tag (zt_lt _),lab_tag (zt_lt _)] at t1
  rw [lab_id (zt_lt _),lab_id (zt_lt _)] at t2
  exact ⟨zt_eq t1,t2⟩

theorem wcoord {s t:Bool} {a b:Nat} (h:lab (wt s) a=lab (wt t) b) : s=t ∧ a=b := by
  have t1 := congrArg labTag h
  have t2 := congrArg labID h
  rw [lab_tag (wt_lt _),lab_tag (wt_lt _)] at t1
  rw [lab_id (wt_lt _),lab_id (wt_lt _)] at t2
  exact ⟨wt_eq t1,t2⟩

theorem qcoord {s t:Bool} {a b:Nat} (h:lab (qt s) a=lab (qt t) b) : s=t ∧ a=b := by
  have t1 := congrArg labTag h
  have t2 := congrArg labID h
  rw [lab_tag (qt_lt _),lab_tag (qt_lt _)] at t1
  rw [lab_id (qt_lt _),lab_id (qt_lt _)] at t2
  exact ⟨qt_eq t1,t2⟩

theorem deck_match {X:APSet} {p u:PInfo} (hp:p∈deckPorts X) (hu:u∈deckPorts X)
    (h:(p.z=u.z ∧ p.w=u.w) ∨ (p.z=u.z ∧ p.q=u.q) ∨ (p.w=u.w ∧ p.q=u.q)) :
    p=u := by
  obtain ⟨s,q,d,hq,_,hd,rfl⟩:=mem_deck.mp hp
  obtain ⟨t,r,e,hr,_,he,rfl⟩:=mem_deck.mp hu
  have hd' := digit_lt hd
  have he' := digit_lt he
  obtain ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩:=h
  · obtain ⟨rfl,e1⟩:=zcoord a
    have e2: q+d=r+e := (wcoord b).2
    have eqQ:q=r := by omega
    have eqD:d=e := by omega
    rw [eqQ,eqD]
  · obtain ⟨rfl,rfl⟩:=qcoord b
    have e1:q-d=q-e := (zcoord a).2
    have h:d=e := by omega
    rw [h]
  · obtain ⟨rfl,rfl⟩:=qcoord b
    have e1:q+d=q+e := (wcoord a).2
    have h:d=e := by omega
    rw [h]

theorem deck_induced {X:APSet} {p u:PInfo} (hp:p∈deckPorts X) (hu:u∈deckPorts X)
    (hq:p.q=u.q) (hne:p≠u) : ¬deckCell X p.z u.w := by
  obtain ⟨s,q,d,hq1,_,hd,rfl⟩:=mem_deck.mp hp
  obtain ⟨t,r,e,_,_,he,rfl⟩:=mem_deck.mp hu
  obtain ⟨rfl,rfl⟩:=qcoord hq
  have hd': d≤q := by have ht:=digit_lt hd; omega
  intro bad
  obtain ⟨s',t',a,b,H,_,_,hz,hw⟩|⟨f,hf,hz,hw⟩:=bad
  · have h1 : s=s' := (zcoord hz).1
    have h2 : s=t' := (wcoord hw).1
    exact H (h1.symm.trans h2)
  · obtain ⟨s',r,f,hr,_,hf',rfl⟩:=mem_deck.mp hf
    have hf'' : f≤r := by have ht:=digit_lt hf'; omega
    have ne:d≠e := by intro h; exact hne (h ▸ rfl)
    exact ap_cell_no_cross hd he hf' ne hd' hf'' (zcoord hz).2.symm (wcoord hw).2.symm


end Hypertree.Portal.APSupply
