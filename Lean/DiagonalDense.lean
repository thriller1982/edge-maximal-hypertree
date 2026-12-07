module

public import DiagonalDeck
public import DenseDeck
public import PortSkeleton

@[expose] public section

namespace Hypertree.Portal.Reuse

structure DiagWidth where
  k : Nat
  positive : 0<k

def width (X:DiagWidth) := X.k

theorem old_label_iff {X:DiagWidth} {r:Nat} {x:Nat} : x∈oldLabels r ↔
    ∃ h∈diagHubs (width X) r, ∃ f, x=h.x f := by
  have eq (s f:Bool) (i:Nat) : oldCode (4*i+ot s f)=(diagHub (width X) s i).x f := by
    cases s <;> cases f <;> simp only [oldCode,ot,bit,diagHub,HInfo.x,hubIndex,Hypertree.Portal.ot,Hypertree.Portal.bit,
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
    exact ⟨_,diag_hub_mem.mpr ⟨s,i,bi,rfl⟩,f,rfl⟩
  · rintro ⟨h,hh,f,rfl⟩
    obtain ⟨s,i,B,rfl⟩:=diag_hub_mem.mp hh
    rw [←eq]
    have T:ot s f<4 := by cases s <;> cases f <;> decide
    exact List.mem_map.mpr ⟨4*i+ot s f,List.mem_range.mpr (by omega),rfl⟩

theorem deck_port_labels {X:DiagWidth} {e:Nat} {p:PInfo} (hp:p∈diagPorts (width X)) :
    p.z∈portalLabels (width X) e ∧ p.w∈portalLabels (width X) e ∧ p.q∈portalLabels (width X) e := by
  obtain ⟨s,q,i,hq,hq',hi,rfl⟩:=mem_diag.mp hp
  exact ⟨zlabels_in (by omega),wlabels_in (by omega),qlabels_in hq hq'⟩

theorem deck_cell_labels {X:DiagWidth} {e z w:Nat} (H:diagCell (width X) z w) :
    z∈portalLabels (((width X))) e ∧ w∈portalLabels (((width X))) e := by
  obtain ⟨s,t,a,b,_,A,B,rfl,rfl⟩|⟨p,hp,rfl,rfl⟩:=H
  · exact ⟨zlabels_in (by omega),wlabels_in (by omega)⟩
  · have h := deck_port_labels (e:=e) hp
    exact ⟨h.1,h.2.1⟩

noncomputable def denseDeck (X:DiagWidth) (r e:Nat) (B:r≤(width X)*(width X)) : Geometry :=
  mapGeometry ((diagGeom (width X) r X.positive B)) (denseLabel (oldLabels r) (portalLabels ((width X)) e))
    (sparseLabel (oldLabels r) (portalLabels ((width X)) e)) (sparse_dense _ _)

theorem denseDeck_full {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    FullCross (denseDeck X r e B) := cross_map _ (diagGeom_full X.positive B)

theorem denseDeck_own {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    IncludesOwn (denseDeck X r e B) := own_map _ (diagGeom_own X.positive B)

theorem denseDeck_old_covers {X:DiagWidth} {r e x:Nat} (B:r≤(width X)*(width X)) (H:x<4*r) :
    ∃ h∈(denseDeck X r e B).hubs, ∃ f, x=h.x f := by
  obtain ⟨a,ha,he⟩:=dense_covers_old (P:=portalLabels ((width X)) e)
    (old_labels_nodup r) (old_labels_len r ▸ H)
  obtain ⟨h,hh,f,rfl⟩:=old_label_iff.mp ha
  let mapH := mapHub (denseLabel (oldLabels r) (portalLabels ((width X)) e))
  refine ⟨mapH h,List.mem_map.mpr ⟨h,hh,rfl⟩,f,?_⟩
  exact he.symm.trans (map_hub_cast _ _ _).symm


noncomputable abbrev DeckLabel (X:DiagWidth) (r e:Nat) := denseLabel (oldLabels r) (portalLabels ((width X)) e)
noncomputable abbrev DeckHub (X:DiagWidth) (r e:Nat) (s:Bool) (i:Nat) := mapHub (DeckLabel X r e) (diagHub (width X) s i)
abbrev PortalCount (X:DiagWidth) (e:Nat) := 14*(width X)+1+e

theorem denseDeck_hub_mem {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) {h:HInfo} :
    h∈(denseDeck X r e B).hubs ↔ ∃ s i, i<r ∧ h=DeckHub X r e s i := by
  constructor
  · intro H
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp H
    obtain ⟨s,i,hi,rfl⟩:=diag_hub_mem.mp hq
    exact ⟨s,i,hi,rfl⟩
  · rintro ⟨s,i,hi,rfl⟩
    exact List.mem_map.mpr ⟨_,diag_hub_mem.mpr ⟨s,i,hi,rfl⟩,rfl⟩

theorem denseDeck_old_index {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) {h:HInfo}
    (hh:h∈(denseDeck X r e B).hubs) (f:Bool) : h.x f<4*r := by
  obtain ⟨s,i,hi,rfl⟩:= (denseDeck_hub_mem B).mp hh
  rw [map_hub_cast,←old_labels_len r]
  exact dense_old (old_label_iff.mpr ⟨diagHub (width X) s i,diag_hub_mem.mpr ⟨s,i,hi,rfl⟩,f,rfl⟩)

theorem denseDeck_port_mem {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) {p:PInfo} :
    p∈(denseDeck X r e B).ports ↔ ∃ u∈diagPorts (width X), p=mapPort (DeckLabel X r e) u := by
  constructor
  · intro hp
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact List.mem_map.mpr ⟨u,hu,rfl⟩

theorem denseDeck_cell_mem {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) {z w:Nat} :
    (denseDeck X r e B).cell z w ↔
      ∃ a b,diagCell (width X) a b ∧ DeckLabel X r e a=z ∧ DeckLabel X r e b=w := Iff.rfl

theorem portal_code_high_tag {X:DiagWidth} {r e x:Nat}
    (M:x∈portalLabels ((width X)) e) : x∉oldLabels r := by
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
    simp [zt,bit,Hypertree.Portal.zt,Hypertree.Portal.bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (zt_lt true)] at A
    simp [zt,bit,Hypertree.Portal.zt,Hypertree.Portal.bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (wt_lt false)] at A
    simp [wt,bit,Hypertree.Portal.wt,Hypertree.Portal.bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (wt_lt true)] at A
    simp [wt,bit,Hypertree.Portal.wt,Hypertree.Portal.bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (qt_lt false)] at A
    simp [qt,bit,Hypertree.Portal.qt,Hypertree.Portal.bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (qt_lt true)] at A
    simp [qt,bit,Hypertree.Portal.qt,Hypertree.Portal.bit] at A
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp M
    rw [lab_tag (by decide : 6<11)] at A
    omega

theorem dense_port_limits {X:DiagWidth} {r e x:Nat} (H:x∈portalLabels ((width X)) e) :
    4*r≤DeckLabel X r e x ∧ DeckLabel X r e x<4*r+PortalCount X e := by
  have hN := dense_nonold (P:=portalLabels ((width X)) e) (portal_code_high_tag (r:=r) H)
  have hB := dense_bound (O:=oldLabels r) (P:=portalLabels ((width X)) e) (Or.inr H)
  simpa only [old_labels_len,portal_labels_len] using And.intro hN hB

theorem denseDeck_port_limits {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) {p:PInfo}
    (H:p∈(denseDeck X r e B).ports) :
    (4*r≤p.z ∧ p.z<4*r+PortalCount X e) ∧
    (4*r≤p.w ∧ p.w<4*r+PortalCount X e) ∧
    (4*r≤p.q ∧ p.q<4*r+PortalCount X e) := by
  obtain ⟨u,hu,rfl⟩:=(denseDeck_port_mem B).mp H
  obtain ⟨hz,hw,hq⟩:=deck_port_labels (e:=e) hu
  exact ⟨dense_port_limits hz,dense_port_limits hw,dense_port_limits hq⟩

theorem denseDeck_hub_port_limits {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) {h:HInfo}
    (H:h∈(denseDeck X r e B).hubs) (f:Bool) :
    (4*r≤iface (h.p f) ∧ iface (h.p f)<4*r+PortalCount X e) ∧
    (4*r≤(h.p f).q ∧ (h.p f).q<4*r+PortalCount X e) := by
  have hP := ((denseDeck X r e B).hub_port h H f).1
  have L:=denseDeck_port_limits (e:=e) B hP
  unfold iface
  cases (h.p f).s
  · exact ⟨L.2.1,L.2.2⟩
  · exact ⟨L.1,L.2.2⟩

theorem denseDeck_apex_limits {X:DiagWidth} {r e:Nat} (B:r≤(width X)*(width X)) :
    4*r≤(denseDeck X r e B).apex ∧ (denseDeck X r e B).apex<4*r+PortalCount X e :=
  dense_port_limits (x:=6) (by simp [portalLabels])

theorem denseDeck_template_bounds {X:DiagWidth} {r e k:Nat} (B:r≤(width X)*(width X)) {t:Triple}
    (H:Temp (denseDeck X r e B) k t) :
    t.1<4*r+PortalCount X e ∧ t.2.1<4*r+PortalCount X e ∧ t.2.2<4*r+PortalCount X e := by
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


end Hypertree.Portal.Reuse
