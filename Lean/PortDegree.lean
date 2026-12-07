module

public import PortSkeleton

@[expose] public section

namespace Hypertree.Portal

def AtPort (p:PInfo) (c:Nat) := c=p.z ∨ c=p.w ∨ c=p.q

theorem no_old_gadget_port {j r e:Nat} {B:r≤deckWidth j*deckSize j} {p:PInfo}
    (H:p∈(denseDeck j r e B).ports) {a:Nat} (A:a<4*r) :
    a≠p.z ∧ a≠p.w ∧ a≠p.q := by
  have ⟨h1,h2,h3⟩:=denseDeck_port_limits B H
  exact ⟨by have T:=h1.1; omega,by have T:=h2.1; omega,by have T:=h3.1; omega⟩

theorem denseDeck_port_of_oldNeighbor {j r e a c:Nat} (B:r≤deckWidth j*deckSize j)
    (A:a<4*r) (C:4*r≤c) (H:Shadow (skeleton j r e B) c a) :
    ∃ h∈(denseDeck j r e B).hubs, ∃ f, a=h.x f ∧ AtPort (h.p f) c := by
  obtain ⟨y,he⟩:=H
  obtain ⟨k,t,ht,eq⟩:=(skeleton_mem B).mp he.2
  have as:=vertex_exhausts (template_distinct ht) rfl (vertex_of_canon_mid eq)
  have cs:=vertex_exhausts (template_distinct ht) rfl (vertex_of_canon_left eq)
  cases ht with
  | backbone s u hc hs hu =>
    have v0:4*r≤(denseDeck j r e B).apex := (denseDeck_apex_limits B).1
    obtain ⟨z,w,zw,rfl,rfl⟩:=(denseDeck_cell_mem B).mp hc
    obtain ⟨hz,hw⟩:=deck_cell_labels (e:=e) zw
    have v1:4*r≤DeckLabel j r e z := (dense_port_limits hz).1
    have v2:4*r≤DeckLabel j r e w := (dense_port_limits hw).1
    rcases as with E|E|E <;> simp only [] at E <;> omega
  | port p hp =>
    obtain ⟨nz,nw,nq⟩:=no_old_gadget_port hp A
    exact False.elim (as.elim nz (fun z=>z.elim nw nq))
  | entrance h f hh =>
    have L:=denseDeck_hub_port_limits B hh f
    have D:=denseDeck_old_index B hh f
    have aeq : a=h.x f := by
      rcases as with eq|eq|eq
      · have H:=L.1.1
        change a=iface (h.p f) at eq; omega
      · have H:=L.2.1
        change a=(h.p f).q at eq; omega
      · exact eq
    refine ⟨h,hh,f,aeq,?_⟩
    rcases cs with E|E|E
    · change c=iface (h.p f) at E
      unfold iface at E
      cases S:(h.p f).s <;> simp [S] at E
      · exact Or.inr (Or.inl E)
      · exact Or.inl E
    · exact Or.inr (Or.inr E)
    · change c=h.x f at E
      omega
  | center h hh =>
    have L:=denseDeck_hub_port_limits B hh false
    have La:=denseDeck_old_index B hh false
    have Lb:=denseDeck_old_index B hh true
    have Cq:c=h.p0.q := by
      rcases cs with eq|eq|eq
      · exact eq
      · change c=h.x false at eq; omega
      · change c=h.x true at eq; omega
    rcases as with eq|eq|eq
    · have N:=L.2.1
      change a=(h.p false).q at eq
      omega
    · exact ⟨h,hh,false,eq,Or.inr (Or.inr Cq)⟩
    · exact ⟨h,hh,true,eq,Or.inr (Or.inr
        (Cq.trans (((denseDeck j r e B).hub_port h hh true).2.2).symm))⟩
  | leaf h k f hh hk _ _ =>
    have L0:=denseDeck_old_index B hh false
    have L1:=denseDeck_old_index B hh true
    have L2:=denseDeck_old_index B hk f
    rcases cs with eq|eq|eq
    · change c=h.x false at eq; omega
    · change c=h.x true at eq; omega
    · change c=k.x f at eq; omega

theorem sparse_port_values {j:Nat} {p:PInfo} (H:p∈deckPorts (j+1)) :
    p.z<33*deckWidth j ∧ p.w<33*deckWidth j ∧ p.q<33*deckWidth j := by
  obtain ⟨s,q,d,hq,hq',hd,rfl⟩:=mem_deck.mp H
  have HD:=digit_lt hd
  have Z:=zt_lt s
  have W:=wt_lt s
  have Q:=qt_lt s
  change _ ∧ _ ∧ _
  unfold deckWidth
  simp only [deckPort,lab]
  omega

inductive PortalRole where
  | Z | W | Q
  deriving DecidableEq

def RoleWitness (b:PortalRole) (p:PInfo) (c:Nat) : Prop :=
  match b with
  | .Z=>c=p.z
  | .W=>c=p.w
  | .Q=>c=p.q

def roleNumber (b:PortalRole) : Nat :=
  match b with
  | .Z=>0
  | .W=>1
  | .Q=>2

def otherCoord (b:PortalRole) (p:PInfo) : Nat :=
  match b with
  | .Z|.W=>p.q
  | .Q=>p.z

theorem oldNeighbor_role {j r e a c:Nat} (B:r≤deckWidth j*deckSize j)
    (A:a<4*r) (C:4*r≤c) (H:Shadow (skeleton j r e B) c a) :
    ∃ h∈(denseDeck j r e B).hubs, ∃ f b, a=h.x f ∧ RoleWitness b (h.p f) c := by
  obtain ⟨h,hh,f,ha,hc⟩:=denseDeck_port_of_oldNeighbor B A C H
  rcases hc with e|e|e
  · exact ⟨h,hh,f,.Z,ha,e⟩
  · exact ⟨h,hh,f,.W,ha,e⟩
  · exact ⟨h,hh,f,.Q,ha,e⟩

theorem geometry_role_inj {G:Geometry} {p q:PInfo} (P:p∈G.ports) (Q:q∈G.ports)
    {c:Nat} {b:PortalRole} (hp:RoleWitness b p c) (hq:RoleWitness b q c)
    (B:otherCoord b p=otherCoord b q) : p=q := by
  cases b
  · exact G.matchZ p P q Q (hp.symm.trans hq) B
  · exact G.matchW p P q Q (hp.symm.trans hq) B
  · exact G.matchZ p P q Q B (hp.symm.trans hq)

structure DegreeWitness (G:Geometry) (a c:Nat) where
  h : HInfo
  h_mem : h∈G.hubs
  f : Bool
  b : PortalRole
  old : a=h.x f
  portal : RoleWitness b (h.p f) c

theorem exists_degree_witness {j r e a c:Nat} (B:r≤deckWidth j*deckSize j)
    (A:a<4*r) (C:4*r≤c) (H:Shadow (skeleton j r e B) c a) :
    Nonempty (DegreeWitness (denseDeck j r e B) a c) := by
  obtain ⟨h,hh,f,b,E,H⟩:=oldNeighbor_role B A C H
  exact ⟨⟨h,hh,f,b,E,H⟩⟩

def degreeCode {G:Geometry} {a c:Nat}
    (S:Nat→Nat) (W:DegreeWitness G a c) :=
  3*S (otherCoord W.b (W.h.p W.f))+roleNumber W.b

theorem degreeCode_inj {G:Geometry} {a b c:Nat} {S:Nat→Nat}
    (W:DegreeWitness G a c) (Z:DegreeWitness G b c)
    (Pinj:∀ p∈G.ports,∀ q∈G.ports,∀ f,
      S (otherCoord f p)=S (otherCoord f q)→otherCoord f p=otherCoord f q)
    (E:degreeCode S W=degreeCode S Z) : a=b := by
  have tag : W.b=Z.b := by
    have A:roleNumber W.b<3 := by cases W.b <;> decide
    have B:roleNumber Z.b<3 := by cases Z.b <;> decide
    unfold degreeCode at E
    have R:roleNumber W.b=roleNumber Z.b := by omega
    cases hw:W.b <;> cases hz:Z.b <;> simp [hw,hz,roleNumber] at R ⊢
  have P := (G.hub_port W.h W.h_mem W.f).1
  have Q := (G.hub_port Z.h Z.h_mem Z.f).1
  have m1 : RoleWitness W.b (Z.h.p Z.f) c := by rw [tag]; exact Z.portal
  have ee : S (otherCoord W.b (W.h.p W.f))=S (otherCoord W.b (Z.h.p Z.f)) := by
    unfold degreeCode at E
    rw [←tag] at E
    omega
  have EQ := geometry_role_inj P Q W.portal m1 (Pinj _ P _ Q _ ee)
  obtain ⟨h,f⟩:=G.port_unique W.h W.h_mem Z.h Z.h_mem W.f Z.f EQ
  rw [W.old,Z.old,h,f]

theorem denseDegree {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    OldDegreeBound (4*r) (PortalCount j e) (99*deckWidth j) (skeleton j r e B) := by
  classical
  intro c C BC
  let L:=oldNeighbors (4*r) (skeleton j r e B) c
  let O:=oldLabels r
  let P:=portalLabels (deckWidth j) e
  let W (a:Nat) (m:a∈L) : DegreeWitness (denseDeck j r e B) a c :=
    Classical.choice (exists_degree_witness B (mem_oldNeighbors.mp m).1 C (mem_oldNeighbors.mp m).2)
  let S:=sparseLabel O P
  let F (a:Nat) : Nat := if h:a∈L then degreeCode S (W a h) else 0
  have bound : ∀ a∈L,F a<99*deckWidth j := by
    intro a ha
    unfold F
    rw [dite_eq_left ha]
    let w := W a ha
    have hp:=((denseDeck j r e B).hub_port w.h w.h_mem w.f).1
    obtain ⟨p,hp,E⟩:=(denseDeck_port_mem B).mp hp
    obtain ⟨Pz,Pw,Pq⟩:=sparse_port_values hp
    change degreeCode S w<99*deckWidth j
    unfold degreeCode
    rw [E]
    have R : roleNumber w.b<3 := by cases w.b <;> decide
    have L : S (otherCoord w.b (mapPort (DeckLabel j r e) p))<33*deckWidth j := by
      cases w.b <;> simp only [otherCoord,mapPort] <;>
        unfold S O P <;> rw [sparse_dense] <;> assumption
    omega
  have injection : ∀ a∈L,∀ b∈L,F a=F b→a=b := by
    intro a ha b hb eq
    unfold F at eq
    rw [dite_eq_left ha,dite_eq_left hb] at eq
    apply degreeCode_inj (W a ha) (W b hb) _ eq
    intro p hp q hq f en
    obtain ⟨u,hu,rfl⟩:=(denseDeck_port_mem B).mp hp
    obtain ⟨v,hv,rfl⟩:=(denseDeck_port_mem B).mp hq
    cases f <;> simp only [otherCoord,mapPort] at en ⊢ <;>
      unfold S O P at en <;> rw [sparse_dense,sparse_dense] at en <;> rw [en]
  have nd : L.Nodup := (List.nodup_range (n := _)).filter _
  have ndF : (L.map F).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun a b hne e=>hne (injection _ a _ b e)))
  have len := length_le_mem (L.map F) (List.range (99*deckWidth j)) ndF (by
    intro k hk
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hk
    exact List.mem_range.mpr (bound a ha))
  simpa [L] using len


def portDigit (p:PInfo) : Nat := labID p.w-labID p.q

theorem portDigit_value (s:Bool) (q d:Nat) :
    portDigit (deckPort s q d)=d := by
  unfold portDigit
  change labID (lab (wt s) (q+d))-labID (lab (qt s) q)=d
  rw [lab_id (wt_lt _),lab_id (qt_lt _)]
  omega

theorem portDigit_mem {j:Nat} {p:PInfo} (H:p∈deckPorts j) : portDigit p∈ternaryDigits j := by
  obtain ⟨s,q,d,_,_,hd,rfl⟩:=mem_deck.mp H
  rwa [portDigit_value]

theorem arbitrary_port_shares {j:Nat} {p q:PInfo} {c:Nat}
    (P:p∈deckPorts j) (Q:q∈deckPorts j) (hp:AtPort p c) (hq:AtPort q c)
    (E:portDigit p=portDigit q) : p=q := by
  obtain ⟨s,a,d,A,_,hd,rfl⟩:=mem_deck.mp P
  obtain ⟨t,b,f,B,_,hf,rfl⟩:=mem_deck.mp Q
  rw [portDigit_value,portDigit_value] at E
  subst f
  have Bound:=digit_lt hd
  have tags1 : labTag (deckPort s a d).z=zt s ∧ labTag (deckPort s a d).w=wt s
      ∧ labTag (deckPort s a d).q=qt s :=
    ⟨lab_tag (zt_lt _),lab_tag (wt_lt _),lab_tag (qt_lt _)⟩
  have tags2 : labTag (deckPort t b d).z=zt t ∧ labTag (deckPort t b d).w=wt t
      ∧ labTag (deckPort t b d).q=qt t :=
    ⟨lab_tag (zt_lt _),lab_tag (wt_lt _),lab_tag (qt_lt _)⟩
  have negZW : ∀ g h, zt g≠wt h := by intro g h; cases g <;> cases h <;> decide
  have negZQ : ∀ g h, zt g≠qt h := by intro g h; cases g <;> cases h <;> decide
  have negWQ : ∀ g h, wt g≠qt h := by intro g h; cases g <;> cases h <;> decide
  rcases hp with H1|H1|H1 <;> rcases hq with H2|H2|H2
  · obtain ⟨rfl,Z⟩ := zcoord (H1.symm.trans H2)
    have eq:a=b := by omega
    rw [eq]
  · exact False.elim (negZW s t (tags1.1.symm.trans ((congrArg labTag (H1.symm.trans H2)).trans tags2.2.1)))
  · exact False.elim (negZQ s t (tags1.1.symm.trans ((congrArg labTag (H1.symm.trans H2)).trans tags2.2.2)))
  · exact False.elim (negZW t s (tags2.1.symm.trans ((congrArg labTag (H2.symm.trans H1)).trans tags1.2.1)))
  · obtain ⟨rfl,Z⟩ := wcoord (H1.symm.trans H2)
    have eq:a=b := by omega
    rw [eq]
  · exact False.elim (negWQ s t (tags1.2.1.symm.trans ((congrArg labTag (H1.symm.trans H2)).trans tags2.2.2)))
  · exact False.elim (negZQ t s (tags2.1.symm.trans ((congrArg labTag (H2.symm.trans H1)).trans tags1.2.2)))
  · exact False.elim (negWQ t s (tags2.2.1.symm.trans ((congrArg labTag (H2.symm.trans H1)).trans tags1.2.2)))
  · obtain ⟨rfl,rfl⟩ := qcoord (H1.symm.trans H2)
    rfl

theorem atPort_of_role {b:PortalRole} {p:PInfo} {c:Nat} (H:RoleWitness b p c) : AtPort p c := by
  cases b
  · exact Or.inl H
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr H)

theorem atPort_unmap {F U:Nat→Nat} (I:∀ x,U (F x)=x) {p:PInfo} {c:Nat}
    (H:AtPort (mapPort F p) c) : AtPort p (U c) := by
  obtain E|E|E:=H
  · exact Or.inl ((congrArg U E).trans (I p.z))
  · exact Or.inr (Or.inl ((congrArg U E).trans (I p.w)))
  · exact Or.inr (Or.inr ((congrArg U E).trans (I p.q)))

theorem denseDegree_exact {j r e:Nat} (B:r≤deckWidth j*deckSize j) :
    OldDegreeBound (4*r) (PortalCount j e) (2^(j+1)) (skeleton j r e B) := by
  classical
  intro c C BC
  let L:=oldNeighbors (4*r) (skeleton j r e B) c
  let O:=oldLabels r
  let P:=portalLabels (deckWidth j) e
  let W (a:Nat) (m:a∈L) : DegreeWitness (denseDeck j r e B) a c :=
    Classical.choice (exists_degree_witness B (mem_oldNeighbors.mp m).1 C (mem_oldNeighbors.mp m).2)
  let S:=sparseLabel O P
  let F (a:Nat) : Nat := if h:a∈L then portDigit (mapPort S ((W a h).h.p (W a h).f)) else 0
  have recover : ∀ a (ha:a∈L), ∃ p∈deckPorts (j+1),
      (W a ha).h.p (W a ha).f=mapPort (DeckLabel j r e) p ∧
      F a=portDigit p ∧ AtPort p (S c) := by
    intro a ha
    have hP:=((denseDeck j r e B).hub_port (W a ha).h (W a ha).h_mem (W a ha).f).1
    obtain ⟨p,hp,eq⟩:=(denseDeck_port_mem B).mp hP
    have T:=atPort_of_role (W a ha).portal
    rw [eq] at T
    refine ⟨p,hp,eq,?_,atPort_unmap (sparse_dense O P) T⟩
    unfold F
    rw [dite_eq_left ha,eq,unmap_port (sparse_dense O P)]
  have good : ∀ a∈L,F a∈ternaryDigits (j+1) := by
    intro a ha
    obtain ⟨p,hp,_,eq,_⟩:=recover a ha
    rw [eq]
    exact portDigit_mem hp
  have injection : ∀ a∈L,∀ b∈L,F a=F b→a=b := by
    intro a ha b hb E
    obtain ⟨p,hp,e1,e2,e3⟩:=recover a ha
    obtain ⟨q,hq,f1,f2,f3⟩:=recover b hb
    have X:=arbitrary_port_shares hp hq e3 f3 (e2.symm.trans (E.trans f2))
    have EQ : (W a ha).h.p (W a ha).f=(W b hb).h.p (W b hb).f :=
      e1.trans ((congrArg _ X).trans f1.symm)
    obtain ⟨hs,fs⟩:=((denseDeck j r e B).port_unique _ (W a ha).h_mem _ (W b hb).h_mem _ _ EQ)
    rw [(W a ha).old,(W b hb).old,hs,fs]
  have nd : L.Nodup := (List.nodup_range (n := _)).filter _
  have ndF : (L.map F).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun a b hne e=>hne (injection _ a _ b e)))
  have len := length_le_mem (L.map F) (ternaryDigits (j+1)) ndF (by
    intro k hk
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hk
    exact good a ha)
  simpa [L,digit_card] using len

end Hypertree.Portal
