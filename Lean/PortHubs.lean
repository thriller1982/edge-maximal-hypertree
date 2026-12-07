module

public import PortDeck

@[expose] public section

namespace Hypertree.Portal

theorem list_index_unique {L:List Nat} (hn:L.Nodup)
    {i k:Nat} (hi:i<L.length) (hk:k<L.length) (He:L[i]=L[k]) : i=k := by
  induction L generalizing i k with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨hm,nd⟩:=List.nodup_cons.mp hn
    cases i with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        have h : k<l.length := by simp at hk; omega
        have he : a=l[k] := He
        exact False.elim (hm (he.symm ▸ List.getElem_mem h))
    | succ i =>
      cases k with
      | zero =>
        have h : i<l.length := by simp at hi; omega
        have he : l[i]=a := He
        exact False.elim (hm (he ▸ List.getElem_mem h))
      | succ k =>
        have hi' : i<l.length := by simp at hi; omega
        have hk' : k<l.length := by simp at hk; omega
        have h := ih nd hi' hk' He
        exact congrArg Nat.succ h

def deckWidth (j:Nat) := 3^(j+1)
def deckSize (j:Nat) := (ternaryDigits j).length
def hubQ (j i:Nat) := deckWidth j+i/deckSize j
def hubD (j i:Nat) := ((ternaryDigits j)[i%deckSize j]?).getD 0
def hubDigit (j i:Nat) (f:Bool) := 3*hubD j i + bit f
def hubPort (j:Nat) (s:Bool) (i:Nat) (f:Bool) := deckPort s (hubQ j i) (hubDigit j i f)
def hubIndex (s:Bool) (i:Nat) := 2*i+bit s

def indexedHub (j:Nat) (s:Bool) (i:Nat) : HInfo :=
  ⟨s,hubIndex s i,lab (ot s false) (hubIndex s i),lab (ot s true) (hubIndex s i),
    hubPort j s i false,hubPort j s i true⟩

def deckHubs (j r:Nat) : List HInfo :=
  [false,true].flatMap fun s=>(List.range r).map fun i=>indexedHub j s i

theorem deck_hub_mem {j r:Nat} {h:HInfo} : h∈deckHubs j r ↔
    ∃ s i, i<r ∧ h=indexedHub j s i := by
  constructor
  · intro hm
    simp only [deckHubs,List.mem_flatMap,List.mem_map] at hm
    obtain ⟨s,_,i,hi,rfl⟩:=hm
    exact ⟨s,i,List.mem_range.mp hi,rfl⟩
  · rintro ⟨s,i,hi,rfl⟩
    exact List.mem_flatMap.mpr ⟨s,by cases s <;> decide,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

theorem deck_size_pos (j:Nat) : 0<deckSize j := by
  unfold deckSize
  rw [digit_card]
  exact Nat.pow_pos (by decide)

theorem hub_digits_mem (j i:Nat) (f:Bool) : hubDigit j i f∈ternaryDigits (j+1) := by
  apply mem_digits_step.mpr
  refine ⟨hubD j i,?_,?_⟩
  · have h := Nat.mod_lt i (deck_size_pos j)
    have h' : i%deckSize j<(ternaryDigits j).length := h
    unfold hubD
    rw [List.getElem?_eq_getElem h']
    exact List.getElem_mem h'
  · cases f <;> simp [hubDigit,bit]

theorem hub_port_mem {j i:Nat} {s f:Bool} (hi:i<deckWidth j*deckSize j) :
    hubPort j s i f∈deckPorts (j+1) := by
  have h := (Nat.div_lt_iff_lt_mul (deck_size_pos j)).mpr hi
  exact mem_deck.mpr ⟨s,hubQ j i,hubDigit j i f,by unfold hubQ; exact Nat.le_add_right _ _,
    by unfold hubQ; unfold deckWidth at h ⊢; omega,hub_digits_mem j i f,rfl⟩

theorem hub_index_eq {s t:Bool} {i k:Nat} (h:hubIndex s i=hubIndex t k) :
    s=t ∧ i=k := by
  cases s <;> cases t <;> simp [hubIndex,bit] at h ⊢ <;> omega

theorem hub_d_unique {j i k:Nat} (H:hubD j i=hubD j k) : i%deckSize j=k%deckSize j := by
  have hi : i%deckSize j<(ternaryDigits j).length := Nat.mod_lt i (deck_size_pos j)
  have hk : k%deckSize j<(ternaryDigits j).length := Nat.mod_lt k (deck_size_pos j)
  unfold hubD at H
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk] at H
  exact list_index_unique (digit_nodup j) hi hk (Option.some.inj (congrArg some H))

theorem hub_port_unique {j i k:Nat} {s t f g:Bool}
    (_hi:i<deckWidth j*deckSize j) (_hk:k<deckWidth j*deckSize j)
    (H:hubPort j s i f=hubPort j t k g) : s=t ∧ i=k ∧ f=g := by
  have A : lab (qt s) (hubQ j i)=lab (qt t) (hubQ j k) := congrArg PInfo.q H
  have B : lab (wt s) (hubQ j i+hubDigit j i f)=lab (wt t) (hubQ j k+hubDigit j k g) :=
    congrArg PInfo.w H
  obtain ⟨rfl,Q⟩:=qcoord A
  have B' := (wcoord B).2
  have E : hubDigit j i f=hubDigit j k g := by omega
  have E' : hubD j i=hubD j k ∧ f=g := by
    cases f <;> cases g <;> simp [hubDigit,bit] at E ⊢ <;> omega
  have R := hub_d_unique E'.1
  have Q' : i/deckSize j=k/deckSize j := by unfold hubQ at Q; omega
  have eqN : i=k := by
    rw [←Nat.div_add_mod i (deckSize j),←Nat.div_add_mod k (deckSize j),Q',R]
  exact ⟨rfl,eqN,E'.2⟩

def deckGeometry (j r:Nat) (B:r≤deckWidth j*deckSize j) : Geometry where
  tag:=labTag
  owner:=labID
  apex:=6
  apex_tag:=by decide
  cell:=deckCell (j+1)
  ports:=deckPorts (j+1)
  hubs:=deckHubs j r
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
    have ha : (indexedHub j s i).p f=hubPort j s i f := by cases f <;> rfl
    have hb : (indexedHub j t k).p g=hubPort j t k g := by cases g <;> rfl
    rw [ha,hb] at E
    obtain ⟨rfl,rfl,rfl⟩:=hub_port_unique (Nat.lt_of_lt_of_le hi B) (Nat.lt_of_lt_of_le hk B) E
    exact ⟨rfl,rfl⟩
  both_z:=by
    intro h hh E
    obtain ⟨s,i,hi,rfl⟩:=deck_hub_mem.mp hh
    change (hubPort j s i false).z=(hubPort j s i true).z at E
    have mem0:=hub_port_mem (s:=s) (f:=false) (Nat.lt_of_lt_of_le hi B)
    have mem1:=hub_port_mem (s:=s) (f:=true) (Nat.lt_of_lt_of_le hi B)
    have H:=deck_match mem0 mem1 (Or.inr (Or.inl ⟨E,rfl⟩))
    have absurd: false=true :=
      (hub_port_unique (Nat.lt_of_lt_of_le hi B) (Nat.lt_of_lt_of_le hi B) H).2.2
    contradiction
  both_w:=by
    intro h hh E
    obtain ⟨s,i,hi,rfl⟩:=deck_hub_mem.mp hh
    change (hubPort j s i false).w=(hubPort j s i true).w at E
    have mem0:=hub_port_mem (s:=s) (f:=false) (Nat.lt_of_lt_of_le hi B)
    have mem1:=hub_port_mem (s:=s) (f:=true) (Nat.lt_of_lt_of_le hi B)
    have H:=deck_match mem0 mem1 (Or.inr (Or.inr ⟨E,rfl⟩))
    have absurd: false=true :=
      (hub_port_unique (Nat.lt_of_lt_of_le hi B) (Nat.lt_of_lt_of_le hi B) H).2.2
    contradiction

end Hypertree.Portal
