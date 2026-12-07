module

public import PortRelabel
public import SparseUpper

@[expose] public section

namespace Hypertree.Portal

def oldCode (t:Nat) := lab (t%4) (2*(t/4)+(t%4)/2)
def oldLabels (r:Nat) := (List.range (4*r)).map oldCode

theorem old_code_tag (t:Nat) : labTag (oldCode t)=t%4 := by
  apply lab_tag; omega

theorem old_code_inj {t u:Nat} (H:oldCode t=oldCode u) : t=u := by
  have E:=congrArg labTag H
  rw [old_code_tag,old_code_tag] at E
  have Q:=congrArg labID H
  have T:t%4<11 := by omega
  have U:u%4<11 := by omega
  unfold oldCode at Q
  rw [lab_id T,lab_id U,E] at Q
  omega

@[simp] theorem old_labels_len (r:Nat) : (oldLabels r).length=4*r := by simp [oldLabels]

theorem old_labels_nodup (r:Nat) : (oldLabels r).Nodup := by
  unfold oldLabels List.Nodup
  rw [List.pairwise_map]
  exact (List.nodup_range (n := _)).imp (fun g h=>g (old_code_inj h))

theorem old_label_tag {r x:Nat} (h:x∈oldLabels r) : labTag x<4 := by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
  rw [old_code_tag]
  omega

theorem old_label_iff {j r:Nat} {x:Nat} : x∈oldLabels r ↔
    ∃ h∈deckHubs j r, ∃ f, x=h.x f := by
  have eq (s f:Bool) (i:Nat) : oldCode (4*i+ot s f)=(indexedHub j s i).x f := by
    cases s <;> cases f <;> simp only [oldCode,ot,bit,indexedHub,HInfo.x,hubIndex,
      ite_true,ite_false,Bool.false_eq_true] <;> congr 1 <;> omega
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have bh:=List.mem_range.mp ht
    let i:=t/4
    have bi:i<r := by unfold i; omega
    have split : t%4=0∨t%4=1∨t%4=2∨t%4=3 := by omega
    have H : ∃ s f, t%4=ot s f := by
      obtain G|G|G|G:=split
      · exact ⟨false,false,G⟩
      · exact ⟨false,true,G⟩
      · exact ⟨true,false,G⟩
      · exact ⟨true,true,G⟩
    obtain ⟨s,f,H⟩:=H
    have HH:t=4*i+ot s f := by unfold i; omega
    rw [HH,eq]
    exact ⟨_,deck_hub_mem.mpr ⟨s,i,bi,rfl⟩,f,rfl⟩
  · rintro ⟨h,hh,f,rfl⟩
    obtain ⟨s,i,B,rfl⟩:=deck_hub_mem.mp hh
    rw [←eq]
    have T:ot s f<4 := by cases s <;> cases f <;> decide
    exact List.mem_map.mpr ⟨4*i+ot s f,List.mem_range.mpr (by omega),rfl⟩

def zLabels (K:Nat) (s:Bool) := (List.range (3*K)).map (lab (zt s))
def wLabels (K:Nat) (s:Bool) := (List.range (3*K)).map (lab (wt s))
def qLabels (K:Nat) (s:Bool) := (List.range K).map (fun i=>lab (qt s) (K+i))
def portalLabels (K e:Nat) :=
  [6]++zLabels K false++zLabels K true++wLabels K false++wLabels K true++
    qLabels K false++qLabels K true++(List.range e).map (fun i=>lab 6 (i+1))

@[simp] theorem portal_labels_len (K e:Nat) : (portalLabels K e).length=14*K+1+e := by
  simp [portalLabels,zLabels,wLabels,qLabels]
  omega

theorem zlabels_in {s:Bool} {K e i:Nat} (H:i<3*K) : lab (zt s) i∈portalLabels K e := by
  have Z : lab (zt s) i∈zLabels K s := List.mem_map.mpr ⟨i,List.mem_range.mpr H,rfl⟩
  cases s <;> simp [portalLabels,List.mem_append,Z]

theorem wlabels_in {s:Bool} {K e i:Nat} (H:i<3*K) : lab (wt s) i∈portalLabels K e := by
  have W : lab (wt s) i∈wLabels K s := List.mem_map.mpr ⟨i,List.mem_range.mpr H,rfl⟩
  cases s <;> simp [portalLabels,List.mem_append,W]

theorem qlabels_in {s:Bool} {K e i:Nat} (H:K≤i) (H':i<2*K) :
    lab (qt s) i∈portalLabels K e := by
  have Q : lab (qt s) i∈qLabels K s := by
    refine List.mem_map.mpr ⟨i-K,List.mem_range.mpr (by omega),?_⟩
    rw [show K+(i-K)=i by omega]
  cases s <;> simp [portalLabels,List.mem_append,Q]

theorem deck_port_labels {j e:Nat} {p:PInfo} (hp:p∈deckPorts j) :
    p.z∈portalLabels (3^j) e ∧ p.w∈portalLabels (3^j) e ∧ p.q∈portalLabels (3^j) e := by
  obtain ⟨s,q,d,hq,hq',hd,rfl⟩:=mem_deck.mp hp
  have H:=digit_lt hd
  exact ⟨zlabels_in (by omega),wlabels_in (by omega),qlabels_in hq hq'⟩

theorem deck_cell_labels {j e z w:Nat} (H:deckCell j z w) :
    z∈portalLabels (3^j) e ∧ w∈portalLabels (3^j) e := by
  obtain ⟨s,t,a,b,_,A,B,rfl,rfl⟩|⟨p,hp,rfl,rfl⟩:=H
  · exact ⟨zlabels_in A,wlabels_in B⟩
  · have h := deck_port_labels (e:=e) hp
    exact ⟨h.1,h.2.1⟩

noncomputable def denseLabel (O P:List Nat) (x:Nat) : Nat := by
  classical
  exact if x∈O then rank O x else O.length+rank P x

def sparseLabel (O P:List Nat) (x:Nat) :=
  if x<O.length then unrank O x else unrank P (x-O.length)

theorem dense_old {O P:List Nat} {x:Nat} (H:x∈O) : denseLabel O P x<O.length := by
  classical
  simp [denseLabel,H,rank_bound H]

theorem dense_nonold {O P:List Nat} {x:Nat} (H:x∉O) : O.length≤denseLabel O P x := by
  classical
  simp [denseLabel,H,Nat.le_add_right]

theorem dense_bound {O P:List Nat} {x:Nat} (H:x∈O ∨ x∈P) :
    denseLabel O P x<O.length+P.length := by
  classical
  by_cases h:x∈O
  · have z:=dense_old (P:=P) h
    omega
  · have hP:=H.resolve_left h
    have ht:=rank_bound hP
    simp [denseLabel,h,ht]

theorem sparse_dense (O P:List Nat) (x:Nat) : sparseLabel O P (denseLabel O P x)=x := by
  classical
  by_cases h:x∈O
  · simp [sparseLabel,denseLabel,h,rank_bound h,unrank_rank]
  · simp [sparseLabel,denseLabel,h,show ¬ O.length+rank P x<O.length by omega]
    exact unrank_rank P x

theorem dense_covers_old {O P:List Nat} (nd:O.Nodup) {x:Nat} (h:x<O.length) :
    ∃ a∈O, denseLabel O P a=x := by
  classical
  let a:=O[x]
  have hA : a∈O := List.getElem_mem h
  exact ⟨a,hA,by simp [denseLabel,hA,rank_eq_of_get nd h (show O[x]=a from rfl)]⟩

noncomputable def denseDeck (j r e:Nat) (B:r≤deckWidth j*deckSize j) : Geometry :=
  mapGeometry (deckGeometry j r B) (denseLabel (oldLabels r) (portalLabels (deckWidth j) e))
    (sparseLabel (oldLabels r) (portalLabels (deckWidth j) e)) (sparse_dense _ _)

theorem denseDeck_full {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    FullCross (denseDeck j r e B) := cross_map _ (deck_full_cross B)

theorem denseDeck_own {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    IncludesOwn (denseDeck j r e B) := own_map _ (deck_includes_own B)

theorem denseDeck_old_covers {j r e x:Nat} (B:r≤deckWidth j*deckSize j) (H:x<4*r) :
    ∃ h∈(denseDeck j r e B).hubs, ∃ f, x=h.x f := by
  obtain ⟨a,ha,he⟩:=dense_covers_old (P:=portalLabels (deckWidth j) e)
    (old_labels_nodup r) (old_labels_len r ▸ H)
  obtain ⟨h,hh,f,rfl⟩:=old_label_iff.mp ha
  let mapH := mapHub (denseLabel (oldLabels r) (portalLabels (deckWidth j) e))
  refine ⟨mapH h,List.mem_map.mpr ⟨h,hh,rfl⟩,f,?_⟩
  exact he.symm.trans (map_hub_cast _ _ _).symm


noncomputable abbrev DeckLabel (j r e:Nat) := denseLabel (oldLabels r) (portalLabels (deckWidth j) e)
noncomputable abbrev DeckHub (j r e:Nat) (s:Bool) (i:Nat) := mapHub (DeckLabel j r e) (indexedHub j s i)
abbrev PortalCount (j e:Nat) := 14*deckWidth j+1+e

theorem denseDeck_hub_mem {j r e:Nat} (B:r≤deckWidth j*deckSize j) {h:HInfo} :
    h∈(denseDeck j r e B).hubs ↔ ∃ s i, i<r ∧ h=DeckHub j r e s i := by
  constructor
  · intro H
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp H
    obtain ⟨s,i,hi,rfl⟩:=deck_hub_mem.mp hq
    exact ⟨s,i,hi,rfl⟩
  · rintro ⟨s,i,hi,rfl⟩
    exact List.mem_map.mpr ⟨_,deck_hub_mem.mpr ⟨s,i,hi,rfl⟩,rfl⟩

theorem denseDeck_old_index {j r e:Nat} (B:r≤deckWidth j*deckSize j) {h:HInfo}
    (hh:h∈(denseDeck j r e B).hubs) (f:Bool) : h.x f<4*r := by
  obtain ⟨s,i,hi,rfl⟩:= (denseDeck_hub_mem B).mp hh
  rw [map_hub_cast,←old_labels_len r]
  exact dense_old (old_label_iff.mpr ⟨indexedHub j s i,deck_hub_mem.mpr ⟨s,i,hi,rfl⟩,f,rfl⟩)

theorem denseDeck_port_mem {j r e:Nat} (B:r≤deckWidth j*deckSize j) {p:PInfo} :
    p∈(denseDeck j r e B).ports ↔ ∃ u∈deckPorts (j+1), p=mapPort (DeckLabel j r e) u := by
  constructor
  · intro hp
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact List.mem_map.mpr ⟨u,hu,rfl⟩

theorem denseDeck_cell_mem {j r e:Nat} (B:r≤deckWidth j*deckSize j) {z w:Nat} :
    (denseDeck j r e B).cell z w ↔
      ∃ a b,deckCell (j+1) a b ∧ DeckLabel j r e a=z ∧ DeckLabel j r e b=w := Iff.rfl

theorem portal_code_high_tag {j r e x:Nat}
    (M:x∈portalLabels (deckWidth j) e) : x∉oldLabels r := by
  intro H
  have A:=old_label_tag H
  simp only [portalLabels,List.mem_append] at M
  rcases M with ((((((M|M)|M)|M)|M)|M)|M)|M
  · simp at M
    subst x
    change 6<4 at A
    omega
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (zt_lt false)] at A
    simp [zt,bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (zt_lt true)] at A
    simp [zt,bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (wt_lt false)] at A
    simp [wt,bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (wt_lt true)] at A
    simp [wt,bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (qt_lt false)] at A
    simp [qt,bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (qt_lt true)] at A
    simp [qt,bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (by decide : 6<11)] at A
    omega

theorem dense_port_limits {j r e x:Nat} (H:x∈portalLabels (deckWidth j) e) :
    4*r≤DeckLabel j r e x ∧ DeckLabel j r e x<4*r+PortalCount j e := by
  have hN := dense_nonold (P:=portalLabels (deckWidth j) e) (portal_code_high_tag (r:=r) H)
  have hB := dense_bound (O:=oldLabels r) (P:=portalLabels (deckWidth j) e) (Or.inr H)
  simpa only [old_labels_len,portal_labels_len] using And.intro hN hB

theorem denseDeck_port_limits {j r e:Nat} (B:r≤deckWidth j*deckSize j) {p:PInfo}
    (H:p∈(denseDeck j r e B).ports) :
    (4*r≤p.z ∧ p.z<4*r+PortalCount j e) ∧
    (4*r≤p.w ∧ p.w<4*r+PortalCount j e) ∧
    (4*r≤p.q ∧ p.q<4*r+PortalCount j e) := by
  obtain ⟨u,hu,rfl⟩:=(denseDeck_port_mem B).mp H
  obtain ⟨hz,hw,hq⟩:=deck_port_labels (e:=e) hu
  exact ⟨dense_port_limits hz,dense_port_limits hw,dense_port_limits hq⟩

theorem denseDeck_hub_port_limits {j r e:Nat} (B:r≤deckWidth j*deckSize j) {h:HInfo}
    (H:h∈(denseDeck j r e B).hubs) (f:Bool) :
    (4*r≤iface (h.p f) ∧ iface (h.p f)<4*r+PortalCount j e) ∧
    (4*r≤(h.p f).q ∧ (h.p f).q<4*r+PortalCount j e) := by
  have hP := ((denseDeck j r e B).hub_port h H f).1
  have L:=denseDeck_port_limits (e:=e) B hP
  unfold iface
  cases (h.p f).s
  · exact ⟨L.2.1,L.2.2⟩
  · exact ⟨L.1,L.2.2⟩

theorem denseDeck_apex_limits {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    4*r≤(denseDeck j r e B).apex ∧ (denseDeck j r e B).apex<4*r+PortalCount j e :=
  dense_port_limits (x:=6) (by simp [portalLabels])

theorem denseDeck_template_bounds {j r e k:Nat} (B:r≤deckWidth j*deckSize j) {t:Triple}
    (H:Temp (denseDeck j r e B) k t) :
    t.1<4*r+PortalCount j e ∧ t.2.1<4*r+PortalCount j e ∧ t.2.2<4*r+PortalCount j e := by
  cases H with
  | backbone s u H _ _ =>
    obtain ⟨a,b,hab,rfl,rfl⟩:= (denseDeck_cell_mem B).mp H
    obtain ⟨ha,hb⟩:=deck_cell_labels (e:=e) hab
    exact ⟨(denseDeck_apex_limits B).2,(dense_port_limits ha).2,(dense_port_limits hb).2⟩
  | port p hp =>
    obtain ⟨h1,h2,h3⟩:=denseDeck_port_limits B hp
    exact ⟨h1.2,h2.2,h3.2⟩
  | entrance h f hh =>
    have ⟨x,y⟩ := denseDeck_hub_port_limits B hh f
    have z := denseDeck_old_index B hh f
    exact ⟨x.2,y.2,Nat.lt_of_lt_of_le z (Nat.le_add_right _ _)⟩
  | center h hh =>
    have ⟨_,x⟩ := denseDeck_hub_port_limits B hh false
    have h1:=denseDeck_old_index B hh false
    have h2:=denseDeck_old_index B hh true
    exact ⟨x.2,by exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _),
      by exact Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)⟩
  | leaf h l f hh hl _ _ =>
    have h1:=denseDeck_old_index B hh false
    have h2:=denseDeck_old_index B hh true
    have h3:=denseDeck_old_index B hl f
    exact ⟨Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _),
      Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _),
      Nat.lt_of_lt_of_le h3 (Nat.le_add_right _ _)⟩

end Hypertree.Portal
