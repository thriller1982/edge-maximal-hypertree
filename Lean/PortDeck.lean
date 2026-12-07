module

public import CantorPorts

@[expose] public section

namespace Hypertree.Portal

-- This sparse labelling is for verification of geometry, not an order estimate.
def lab (t x:Nat) := 11*x+t
def labTag (x:Nat) := x%11
def labID (x:Nat) := x/11
theorem lab_tag {t x:Nat} (ht:t<11) : labTag (lab t x)=t := by
  unfold lab labTag
  omega
theorem lab_id {t x:Nat} (ht:t<11) : labID (lab t x)=x := by
  unfold lab labID
  omega
theorem qt_lt (s:Bool) : qt s<11 := by cases s <;> decide
theorem zt_lt (s:Bool) : zt s<11 := by cases s <;> decide
theorem wt_lt (s:Bool) : wt s<11 := by cases s <;> decide
theorem ot_lt (s f:Bool) : ot s f<11 := by cases s <;> cases f <;> decide
theorem zt_eq {s t:Bool} : zt s=zt t → s=t := by cases s <;> cases t <;> decide
theorem wt_eq {s t:Bool} : wt s=wt t → s=t := by cases s <;> cases t <;> decide
theorem qt_eq {s t:Bool} : qt s=qt t → s=t := by cases s <;> cases t <;> decide

def deckPort (s:Bool) (q d:Nat) : PInfo :=
  ⟨s,lab (zt s) (q-d),lab (wt s) (q+d),lab (qt s) q⟩

def deckPorts (j:Nat) : List PInfo :=
  [false,true].flatMap fun s=>(List.range (3^j)).flatMap fun q=>
    (ternaryDigits j).map fun d=>deckPort s (3^j+q) d

theorem mem_deck {j:Nat} {p:PInfo} : p∈deckPorts j ↔
    ∃ s q d, 3^j≤q ∧ q<2*3^j ∧ d∈ternaryDigits j ∧ p=deckPort s q d := by
  constructor
  · intro hm
    simp only [deckPorts,List.mem_flatMap,List.mem_map] at hm
    obtain ⟨s,_,t,ht,d,hd,rfl⟩:=hm
    have ht':t<3^j := List.mem_range.mp ht
    exact ⟨s,3^j+t,d,by omega,by omega,hd,rfl⟩
  · rintro ⟨s,q,d,hq,hq',hd,rfl⟩
    simp only [deckPorts,List.mem_flatMap,List.mem_map]
    refine ⟨s,by cases s <;> decide,q-3^j,List.mem_range.mpr (by omega),d,hd,?_⟩
    have he : 3^j+(q-3^j)=q := by omega
    rw [he]

def deckCell (j:Nat) (z w:Nat) : Prop :=
  (∃ s t a b, s≠t ∧ a<3*3^j ∧ b<3*3^j ∧ z=lab (zt s) a ∧ w=lab (wt t) b) ∨
  (∃ p∈deckPorts j,p.z=z ∧ p.w=w)

theorem deck_port_tag {j:Nat} {p:PInfo} (hp:p∈deckPorts j) :
    labTag p.z=zt p.s ∧ labTag p.w=wt p.s ∧ labTag p.q=qt p.s := by
  obtain ⟨s,q,d,_,_,_,rfl⟩:=mem_deck.mp hp
  exact ⟨lab_tag (zt_lt _),lab_tag (wt_lt _),lab_tag (qt_lt _)⟩

theorem deck_cell_tag {j z w:Nat} (h:deckCell j z w) :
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

theorem deck_match {j:Nat} {p u:PInfo} (hp:p∈deckPorts j) (hu:u∈deckPorts j)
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

theorem deck_induced {j:Nat} {p u:PInfo} (hp:p∈deckPorts j) (hu:u∈deckPorts j)
    (hq:p.q=u.q) (hne:p≠u) : ¬deckCell j p.z u.w := by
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
    exact cantored_cell_no_cross hd he hf' ne hd' hf'' (zcoord hz).2.symm (wcoord hw).2.symm

end Hypertree.Portal
