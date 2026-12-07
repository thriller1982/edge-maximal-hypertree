module

public import GenPortDeck

@[expose] public section

namespace Hypertree.Portal.APSupply

def hubQ (X:APSet) (i:Nat) := deckWidth X+i/deckSize X
def hubD (X:APSet) (i:Nat) := ((X.digits)[i%deckSize X]?).getD 0
def hubDigit (X:APSet) (i:Nat) (f:Bool) := 3*hubD X i + bit f
def hubPort (X:APSet) (s:Bool) (i:Nat) (f:Bool) := deckPort s (hubQ X i) (hubDigit X i f)
def hubIndex (s:Bool) (i:Nat) := 2*i+bit s

def indexedHub (X:APSet) (s:Bool) (i:Nat) : HInfo :=
  ⟨s,hubIndex s i,lab (ot s false) (hubIndex s i),lab (ot s true) (hubIndex s i),
    hubPort X s i false,hubPort X s i true⟩

def deckHubs (X:APSet) (r:Nat) : List HInfo :=
  [false,true].flatMap fun s=>(List.range r).map fun i=>indexedHub X s i

theorem deck_hub_mem {X:APSet} {r:Nat} {h:HInfo} : h∈deckHubs X r ↔
    ∃ s i, i<r ∧ h=indexedHub X s i := by
  constructor
  · intro hm
    simp only [deckHubs,List.mem_flatMap,List.mem_map] at hm
    obtain ⟨s,_,i,hi,rfl⟩:=hm
    exact ⟨s,i,List.mem_range.mp hi,rfl⟩
  · rintro ⟨s,i,hi,rfl⟩
    exact List.mem_flatMap.mpr ⟨s,by cases s <;> decide,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

theorem deck_size_pos (X:APSet) : 0<deckSize X := by
  exact X.pos

theorem hub_digits_mem (X:APSet) (i:Nat) (f:Bool) : hubDigit X i f∈expandedDigits X := by
  apply expanded_mem.mpr
  refine ⟨hubD X i,?_,?_⟩
  · have h := Nat.mod_lt i (deck_size_pos X)
    have h' : i%deckSize X<(X.digits).length := h
    unfold hubD
    rw [List.getElem?_eq_getElem h']
    exact List.getElem_mem h'
  · cases f <;> simp [hubDigit,bit]

theorem hub_port_mem {X:APSet} {i:Nat} {s f:Bool} (hi:i<deckWidth X*deckSize X) :
    hubPort X s i f∈deckPorts X := by
  have h := (Nat.div_lt_iff_lt_mul (deck_size_pos X)).mpr hi
  exact mem_deck.mpr ⟨s,hubQ X i,hubDigit X i f,by unfold hubQ; exact Nat.le_add_right _ _,
    by unfold hubQ; omega,hub_digits_mem X i f,rfl⟩

theorem hub_index_eq {s t:Bool} {i k:Nat} (h:hubIndex s i=hubIndex t k) :
    s=t ∧ i=k := by
  cases s <;> cases t <;> simp [hubIndex,bit] at h ⊢ <;> omega

theorem hub_d_unique {X:APSet} {i k:Nat} (H:hubD X i=hubD X k) : i%deckSize X=k%deckSize X := by
  have hi : i%deckSize X<(X.digits).length := Nat.mod_lt i (deck_size_pos X)
  have hk : k%deckSize X<(X.digits).length := Nat.mod_lt k (deck_size_pos X)
  unfold hubD at H
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk] at H
  exact list_index_unique (X.nodup) hi hk (Option.some.inj (congrArg some H))

theorem hub_port_unique {X:APSet} {i k:Nat} {s t f g:Bool}
    (_hi:i<deckWidth X*deckSize X) (_hk:k<deckWidth X*deckSize X)
    (H:hubPort X s i f=hubPort X t k g) : s=t ∧ i=k ∧ f=g := by
  have A : lab (qt s) (hubQ X i)=lab (qt t) (hubQ X k) := congrArg PInfo.q H
  have B : lab (wt s) (hubQ X i+hubDigit X i f)=lab (wt t) (hubQ X k+hubDigit X k g) :=
    congrArg PInfo.w H
  obtain ⟨rfl,Q⟩:=qcoord A
  have B' := (wcoord B).2
  have E : hubDigit X i f=hubDigit X k g := by omega
  have E' : hubD X i=hubD X k ∧ f=g := by
    cases f <;> cases g <;> simp [hubDigit,bit] at E ⊢ <;> omega
  have R := hub_d_unique E'.1
  have Q' : i/deckSize X=k/deckSize X := by unfold hubQ at Q; omega
  have eqN : i=k := by
    rw [←Nat.div_add_mod i (deckSize X),←Nat.div_add_mod k (deckSize X),Q',R]
  exact ⟨rfl,eqN,E'.2⟩

def deckGeometry (X:APSet) (r:Nat) (B:r≤deckWidth X*deckSize X) : Geometry where
  tag:=labTag
  owner:=labID
  apex:=6
  apex_tag:=by decide
  cell:=deckCell X
  ports:=deckPorts X
  hubs:=deckHubs X r
  cell_tag:=fun _ _ h=>deck_cell_tag h
  port_tag:=fun _ hp=>deck_port_tag hp
  hub_tag:=by
    intro h hh
    obtain ⟨s,i,_,rfl⟩:=deck_hub_mem.mp hh
    exact ⟨lab_tag (ot_lt _ _),lab_tag (ot_lt _ _)⟩
  match0:=fun _ hp _ hu hz hw=>deck_match hp hu (Or.inl ⟨hz,hw⟩)
  matchZ:=fun _ hp _ hu hz hq=>deck_match hp hu (Or.inr (Or.inl ⟨hz,hq⟩))
  matchW:=fun _ hp _ hu hw hq=>deck_match hp hu (Or.inr (Or.inr ⟨hw,hq⟩))
  induced:=fun _ hp _ hu _ hq hn=>deck_induced hp hu hq hn
  hub_port:=by
    intro h hh f
    obtain ⟨s,i,hi,rfl⟩:=deck_hub_mem.mp hh
    cases f
    · exact ⟨hub_port_mem (Nat.lt_of_lt_of_le hi B),rfl,rfl⟩
    · exact ⟨hub_port_mem (Nat.lt_of_lt_of_le hi B),rfl,rfl⟩
  hubOwner:=by
    intro h hh f
    obtain ⟨s,i,_,rfl⟩:=deck_hub_mem.mp hh
    cases f <;> exact lab_id (ot_lt _ _)
  id_unique:=by
    intro h hh h' hh' he
    obtain ⟨s,i,_,rfl⟩:=deck_hub_mem.mp hh
    obtain ⟨t,k,_,rfl⟩:=deck_hub_mem.mp hh'
    obtain ⟨rfl,rfl⟩:=hub_index_eq he
    rfl
  port_unique:=by
    intro h hh h' hh' f g E
    obtain ⟨s,i,hi,rfl⟩:=deck_hub_mem.mp hh
    obtain ⟨t,k,hk,rfl⟩:=deck_hub_mem.mp hh'
    have ha : (indexedHub X s i).p f=hubPort X s i f := by cases f <;> rfl
    have hb : (indexedHub X t k).p g=hubPort X t k g := by cases g <;> rfl
    rw [ha,hb] at E
    obtain ⟨rfl,rfl,rfl⟩:=hub_port_unique (Nat.lt_of_lt_of_le hi B) (Nat.lt_of_lt_of_le hk B) E
    exact ⟨rfl,rfl⟩
  both_z:=by
    intro h hh E
    obtain ⟨s,i,hi,rfl⟩:=deck_hub_mem.mp hh
    change (hubPort X s i false).z=(hubPort X s i true).z at E
    have mem0:=hub_port_mem (s:=s) (f:=false) (Nat.lt_of_lt_of_le hi B)
    have mem1:=hub_port_mem (s:=s) (f:=true) (Nat.lt_of_lt_of_le hi B)
    have H:=deck_match mem0 mem1 (Or.inr (Or.inl ⟨E,rfl⟩))
    have absurd: false=true :=
      (hub_port_unique (Nat.lt_of_lt_of_le hi B) (Nat.lt_of_lt_of_le hi B) H).2.2
    contradiction
  both_w:=by
    intro h hh E
    obtain ⟨s,i,hi,rfl⟩:=deck_hub_mem.mp hh
    change (hubPort X s i false).w=(hubPort X s i true).w at E
    have mem0:=hub_port_mem (s:=s) (f:=false) (Nat.lt_of_lt_of_le hi B)
    have mem1:=hub_port_mem (s:=s) (f:=true) (Nat.lt_of_lt_of_le hi B)
    have H:=deck_match mem0 mem1 (Or.inr (Or.inr ⟨E,rfl⟩))
    have absurd: false=true :=
      (hub_port_unique (Nat.lt_of_lt_of_le hi B) (Nat.lt_of_lt_of_le hi B) H).2.2
    contradiction


end Hypertree.Portal.APSupply
